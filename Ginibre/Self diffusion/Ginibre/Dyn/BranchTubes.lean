import Ginibre.Dyn.IncidenceBranches
import Ginibre.Dyn.PolarPathEvent

/-! Countable Borel certificates for finite right endpoints of atom branches. -/

noncomputable section

namespace Ginibre.Dyn.BranchTubes

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal NNRat ENNReal Topology
open Ginibre.ConfSpace
open Ginibre.ConfSpace.Campbell (mult_cast)
open Ginibre.Dyn.AtomBranches (Path «continue?» continue_eq_some_iff_segment)
open Ginibre.Dyn.IncidenceBranches
open Ginibre.Dirichlet.DiffusionUniqueness (ev shift)

abbrev RationalTube := (ℚ × ℚ) × ℚ × ℚ

def center (D : RationalTube) : ℂ := ⟨(D.1.1 : ℝ), (D.1.2 : ℝ)⟩
def inside (D : RationalTube) : Set ℂ := Metric.closedBall (center D) (D.2.1 : ℝ)
def outside (D : RationalTube) : Set ℂ := Metric.ball (center D) (D.2.2 : ℝ)

def tubeOK (w : Path) (D : RationalTube) (a b : ℚ≥0) : Prop :=
  0 < D.2.1 ∧ D.2.1 < D.2.2 ∧
  ∀ q : ℚ≥0, a ≤ q → q ≤ b →
    1 ≤ (ev (q : ℝ≥0) w).toMeasure (inside D) ∧
    (ev (q : ℝ≥0) w).toMeasure (outside D) ≤ 1

def joins (w : Path) (a : ℚ≥0) (C D : RationalTube) : Prop :=
  1 ≤ (ev (a : ℝ≥0) w).toMeasure (inside C ∩ inside D)

def reaches (w : Path) (n T : ℕ) :
    List (ℚ≥0 × RationalTube) → ℚ≥0 → RationalTube → Prop
  | [], a, C => a ≤ (T : ℚ≥0) ∧ inside C ⊆ {z : ℂ | (n : ℝ) < ‖z‖}
  | (b, D) :: rest, a, C =>
    a < b ∧ tubeOK w D a b ∧ joins w a C D ∧ reaches w n T rest b D

def badAt (q : ℚ≥0) : Set Path :=
  {w | ∃ T : ℕ, ∃ C : RationalTube, tubeOK w C q q ∧
    ∀ n : ℕ, ∃ tr : List (ℚ≥0 × RationalTube), reaches w n T tr q C}

abbrev badInit : Set Path := badAt 0

def badRight : Set Path := ⋃ q : ℚ≥0, badAt q

private theorem measurable_count_eval (t : ℝ≥0) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun w : Path => (ev t w).toMeasure B) :=
  (measurable_count hB).comp (ContinuousMap.measurable_eval t)

private theorem measurableSet_tubeOK (D : RationalTube) (a b : ℚ≥0) :
    MeasurableSet {w : Path | tubeOK w D a b} := by
  by_cases hr : 0 < D.2.1 ∧ D.2.1 < D.2.2
  · have he : {w : Path | tubeOK w D a b} =
        ⋂ (q : ℚ≥0) (_ : a ≤ q) (_ : q ≤ b),
        {w | 1 ≤ (ev (q : ℝ≥0) w).toMeasure (inside D) ∧
          (ev (q : ℝ≥0) w).toMeasure (outside D) ≤ 1} := by
      ext w
      simp [tubeOK, hr.1, hr.2]
    rw [he]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_le measurable_const
      (measurable_count_eval _ Metric.isClosed_closedBall.measurableSet)).inter
      (measurableSet_le (measurable_count_eval _ Metric.isOpen_ball.measurableSet) measurable_const)
  · have he : {w : Path | tubeOK w D a b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hr ⟨hw.1, hw.2.1⟩
    rw [he]
    exact MeasurableSet.empty

private theorem measurableSet_joins (a : ℚ≥0) (C D : RationalTube) :
    MeasurableSet {w : Path | joins w a C D} :=
  measurableSet_le measurable_const (measurable_count_eval _
    (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).measurableSet)

private theorem measurableSet_reaches (n T : ℕ) (tr : List (ℚ≥0 × RationalTube))
    (a : ℚ≥0) (C : RationalTube) : MeasurableSet {w : Path | reaches w n T tr a C} := by
  induction tr generalizing a C with
  | nil => exact MeasurableSet.const _
  | cons step tail ih =>
    rcases step with ⟨b, D⟩
    by_cases h : a < b
    · simpa only [reaches, h, true_and, ofPred_and] using
        (measurableSet_tubeOK D a b).inter ((measurableSet_joins a C D).inter (ih b D))
    · simp [reaches, h]

theorem measurableSet_badAt (q : ℚ≥0) : MeasurableSet (badAt q) := by
  have he : badAt q = ⋃ (T : ℕ) (C : RationalTube), {w : Path | tubeOK w C q q} ∩
      ⋂ (n : ℕ), ⋃ tr : List (ℚ≥0 × RationalTube), {w : Path | reaches w n T tr q C} := by
    ext w
    simp [badAt]
  rw [he]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun C =>
    (measurableSet_tubeOK C q q).inter (MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun tr => measurableSet_reaches n T tr q C)

theorem measurableSet_badInit : MeasurableSet badInit := measurableSet_badAt 0

theorem measurableSet_badRight : MeasurableSet badRight :=
  MeasurableSet.iUnion measurableSet_badAt

private theorem nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨r, hr, h₁, h₂⟩ := (NNReal.lt_iff_exists_rat_btwn a b).mp h
  let q : ℚ≥0 := ⟨r,hr⟩
  have he : (q : ℝ≥0) = Real.toNNReal (r : ℝ) := by
    apply NNReal.eq
    change (r : ℝ) = _
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr)]
  exact ⟨q, he ▸ h₁, he ▸ h₂⟩

private theorem closed_Icc_of_nnrat {S : Set ℝ≥0} (hS : IsClosed S) (a b : ℚ≥0)
    (h : ∀ q : ℚ≥0, a ≤ q → q ≤ b → (q : ℝ≥0) ∈ S) :
    Icc (a : ℝ≥0) (b : ℝ≥0) ⊆ S := by
  intro t ht
  by_cases he : t = (b : ℝ≥0)
  · rw [he]
    exact h b (by exact_mod_cast (he ▸ ht.1 : (a : ℝ≥0) ≤ (b : ℝ≥0))) le_rfl
  by_contra hn
  obtain ⟨ε,hε,hclose⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds hn)
  let δ := Real.toNNReal ε
  have hδ : 0 < δ := Real.toNNReal_pos.mpr hε
  obtain ⟨q,hqt,hqb⟩ := nnrat_between
    (lt_min (lt_of_le_of_ne ht.2 he) (lt_add_of_pos_right t hδ))
  have hqm : (q : ℝ≥0) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqt.le))]
    have hqδ : (q : ℝ≥0) < t + δ := hqb.trans_le (min_le_right _ _)
    have hqd := NNReal.coe_lt_coe.mpr hqδ
    rw [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at hqd
    linarith
  exact hclose hqm (h q (by exact_mod_cast (ht.1.trans hqt.le))
    (by exact_mod_cast (hqb.trans_le (min_le_left _ _)).le))

private theorem exists_atom_in_of_one_le (ξ : Conf) {B : Set ℂ}
    (hB : 1 ≤ ξ.toMeasure B) : ∃ z ∈ B, 1 ≤ ξ.toMeasure {z} := by
  obtain ⟨z,hz,hs⟩ := Measure.nonempty_inter_support_of_pos (zero_lt_one.trans_le hB)
  exact ⟨z,hz,CompactCaps.one_le_singleton_of_mem_support ξ hs⟩

private theorem isClosed_compact_count_ge_one {K : Set ℂ} (hK : IsCompact K) :
    IsClosed {ξ : Conf | 1 ≤ ξ.toMeasure K} := by
  let S : Set (Conf × K) := {p | 1 ≤ p.1.toMeasure {p.2.val}}
  have hS : IsClosed S := by
    have h := (AtomBranches.isClosed_singleton_ge 1).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
        Continuous (fun p : Conf × K => (p.1,p.2.val)))
    simpa [S] using h
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : Prod.fst '' S = {ξ : Conf | 1 ≤ ξ.toMeasure K} := by
    ext ξ
    constructor
    · rintro ⟨⟨η,z⟩,hz,rfl⟩
      exact (show 1 ≤ η.toMeasure {z.val} from hz).trans
        (measure_mono (singleton_subset_iff.mpr z.property))
    · intro h
      obtain ⟨z,hz,hm⟩ := exists_atom_in_of_one_le ξ h
      exact ⟨(ξ,⟨z,hz⟩),hm,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hS

private def tubeAt (w : Path) (D : RationalTube) (t : ℝ≥0) : Prop :=
  1 ≤ (w t).toMeasure (inside D) ∧ (w t).toMeasure (outside D) ≤ 1

private theorem tubeOK_real {w : Path} {D : RationalTube} {a b : ℚ≥0}
    (h : tubeOK w D a b) : ∀ t ∈ Icc (a : ℝ≥0) (b : ℝ≥0), tubeAt w D t := by
  have hS : IsClosed {t : ℝ≥0 | tubeAt w D t} := by
    exact ((isClosed_compact_count_ge_one (isCompact_closedBall (center D) (D.2.1 : ℝ))).inter
      ((lowerSemicontinuous_count_open
        (U := outside D) Metric.isOpen_ball).isClosed_preimage 1)).preimage w.continuous
  exact closed_Icc_of_nnrat hS a b h.2.2

private theorem inside_subset_outside {D : RationalTube} (h : D.2.1 < D.2.2) :
    inside D ⊆ outside D :=
  Metric.closedBall_subset_ball (by exact_mod_cast h)

private theorem unique_tube_atom {w : Path} {D : RationalTube} {t : ℝ≥0}
    (hr : D.2.1 < D.2.2) (ht : tubeAt w D t) :
    ∃! z : ℂ, z ∈ inside D ∧ 1 ≤ (w t).toMeasure {z} := by
  obtain ⟨z,hz,hm⟩ := exists_atom_in_of_one_le _ ht.1
  refine ⟨z, ⟨hz,hm⟩, fun y hy => ?_⟩
  by_contra hne
  have hD : Disjoint ({y} : Set ℂ) {z} := disjoint_singleton.mpr hne
  have hcount := measure_mono (μ := (w t).toMeasure)
    (union_subset (singleton_subset_iff.mpr (inside_subset_outside hr hy.1))
      (singleton_subset_iff.mpr (inside_subset_outside hr hz)))
  rw [measure_union hD (measurableSet_singleton _)] at hcount
  have htwo := (add_le_add hy.2 hm).trans (hcount.trans ht.2)
  norm_num at htwo

private theorem tube_trace {w : Path} (hs : AllSimple w) {D : RationalTube}
    {a b : ℚ≥0} (hab : a ≤ b) (h : tubeOK w D a b) :
    ∃ c : C(↥(uIcc (a : ℝ≥0) (b : ℝ≥0)), ℂ),
      ∀ t, c t ∈ inside D ∧ (w t.val).toMeasure {c t} = 1 := by
  let J := uIcc (a : ℝ≥0) (b : ℝ≥0)
  have ht (t : J) : tubeAt w D t.val := tubeOK_real h _ (by
    simpa only [J, uIcc_of_le (show (a : ℝ≥0) ≤ (b : ℝ≥0) by exact_mod_cast hab)] using t.property)
  have hEx (t : J) := (unique_tube_atom h.2.1 (ht t)).exists
  choose c hc using hEx
  let f (t : J) : inside D := ⟨c t,(hc t).1⟩
  let : CompactSpace (inside D) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcont : Continuous f := by
    apply continuous_of_isClosed_graph
    have he : f.graph = (fun p : J × inside D => (p.1.val,p.2.val)) ⁻¹'
        {p : ℝ≥0 × ℂ | 1 ≤ (w p.1).toMeasure {p.2}} := by
      ext ⟨t,y⟩
      change f t = y ↔ 1 ≤ (w t.val).toMeasure {y.val}
      constructor
      · rintro rfl
        exact (hc t).2
      · intro hm
        obtain ⟨x,_,hx⟩ := unique_tube_atom h.2.1 (ht t)
        exact Subtype.ext ((hx _ (hc t)).trans (hx _ ⟨y.property,hm⟩).symm)
    rw [he]
    exact (isClosed_incidence w).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨⟨c,continuous_subtype_val.comp hcont⟩, fun t => ⟨(hc t).1, ?_⟩⟩
  apply le_antisymm _ (hc t).2
  rw [← mult_cast]
  exact_mod_cast hs t.val (c t)

/-- A chain starting from a fixed occupied tube reaches a large atom
on the same continuation, within the certified horizon. -/
private theorem reaches_sound {w : Path} (hs : AllSimple w) (n T : ℕ)
    (tr : List (ℚ≥0 × RationalTube)) {a : ℚ≥0} {C : RationalTube} {x : ℂ}
    (hC : C.2.1 < C.2.2) (hAt : tubeAt w C a)
    (hx : x ∈ inside C) (hm : 1 ≤ (w (a : ℝ≥0)).toMeasure {x})
    (h : reaches w n T tr a C) :
    ∃ b : ℚ≥0, a ≤ b ∧ b ≤ (T : ℚ≥0) ∧
      ∃ y, «continue?» w a b x = some y ∧ (n : ℝ) < ‖y‖ := by
  induction tr generalizing a C x with
  | nil =>
    have hmass : (w (a : ℝ≥0)).toMeasure {x} = 1 := by
      apply le_antisymm _ hm
      rw [← mult_cast]
      exact_mod_cast hs (a : ℝ≥0) x
    exact ⟨a,le_rfl,h.1,x,AtomBranches.continue_self_eq_some_iff.mpr ⟨hmass,rfl⟩,h.2 hx⟩
  | cons step tail ih =>
    rcases step with ⟨b,D⟩
    obtain ⟨hab,hD,hjoin,hrest⟩ := h
    obtain ⟨c,hc⟩ := tube_trace hs hab.le hD
    obtain ⟨z,hz,hmz⟩ := exists_atom_in_of_one_le _ hjoin
    obtain ⟨u,_,hu⟩ := unique_tube_atom hC hAt
    have hzx : z = x := (hu _ ⟨hz.1,hmz⟩).trans (hu _ ⟨hx,hm⟩).symm
    let s : ↥(uIcc (a : ℝ≥0) (b : ℝ≥0)) := ⟨a,left_mem_uIcc⟩
    let t : ↥(uIcc (a : ℝ≥0) (b : ℝ≥0)) := ⟨b,right_mem_uIcc⟩
    have hDa := hD.2.2 a le_rfl hab.le
    have hDb := hD.2.2 b hab.le le_rfl
    obtain ⟨v,_,hv⟩ := unique_tube_atom hD.2.1 hDa
    have hcax : c s = x := (hv _ ⟨(hc s).1,(hc s).2.ge⟩).trans
      ((hv _ ⟨hz.2,hmz⟩).symm.trans hzx)
    have hstep : «continue?» w a b x = some (c t) :=
      continue_eq_some_iff_segment.mpr ⟨c,hcax,rfl,fun r => (hc r).2⟩
    obtain ⟨e,hbe,heT,y,hy,hyn⟩ :=
      ih hD.2.1 hDb (hc t).1 (hc t).2.ge hrest
    exact ⟨e,hab.le.trans hbe,heT,y,continue_trans hstep hy,hyn⟩

private theorem not_mem_of_isLUB {w : Path} (a : Branch w) {b : ℝ≥0}
    (hb : IsLUB a.I b) : b ∉ a.I := by
  intro hm
  obtain ⟨u,hbu,hu⟩ : ∃ u, b < u ∧ u ∈ a.I :=
    Eventually.exists_gt (a.isOpen.mem_nhds hm)
  exact (not_lt_of_ge (hb.1 hu)) hbu

private theorem before_rightEndpoint {w : Path} {a : Branch w} {b t : ℝ≥0}
    (hb : a.RightEndpoint b) (ht : t ∈ a.I) : t < b :=
  lt_of_le_of_ne (hb.1.1 ht) (fun h => hb.2 (h ▸ ht))

private theorem finite_endpoint_of_mem_badAt {w : Path} (hs : AllSimple w) {q : ℚ≥0}
    (hw : w ∈ badAt q) :
    ∃ a : Branch w, a.Maximal ∧ (q : ℝ≥0) ∈ a.I ∧ ∃ b, a.RightEndpoint b := by
  obtain ⟨T,C,hC,hreach⟩ := hw
  have hCq := hC.2.2 q le_rfl le_rfl
  obtain ⟨z,hz,hm⟩ := exists_atom_in_of_one_le _ hCq.1
  let a := maximalBranch w hs q z hm
  have hMax := maximalBranch_maximal w hs q z hm
  obtain ⟨hq,_⟩ := maximalBranch_through w hs q z hm
  refine ⟨a,hMax,hq,?_⟩
  suffices hB : BddAbove a.I by
    have hb := isLUB_csSup a.nonempty hB
    exact ⟨sSup a.I,hb,not_mem_of_isLUB a hb⟩
  by_contra hB
  let Q : ℝ≥0 := q
  let H : ℝ≥0 := T
  obtain ⟨s,hsI,hsH⟩ := not_bddAbove_iff.mp hB H
  have hsub (t : Icc Q H) : t.val ∈ a.I :=
    a.ordConnected.out hq hsI ⟨t.property.1,t.property.2.trans hsH.le⟩
  let f (t : Icc Q H) := ‖a.pos ⟨t.val,hsub t⟩‖
  have hf : Continuous f := (a.continuous_pos.comp
      (continuous_subtype_val.subtype_mk hsub)).norm
  let : CompactSpace ↥(Icc Q H) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M,hM⟩ := (isCompact_range hf).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨tr,htr⟩ := hreach n
  obtain ⟨r,hqr,hrT,y,hy,hyn⟩ :=
    reaches_sound hs n T tr hC.2.1 hCq hz hm htr
  have hr : (r : ℝ≥0) ∈ Icc Q H := ⟨by dsimp [Q]; exact_mod_cast hqr,
    by dsimp [H]; exact_mod_cast hrT⟩
  have he : a.pos ⟨(r : ℝ≥0),hsub ⟨r,hr⟩⟩ = y :=
    Option.some.inj ((maximalBranch_continue_eq w hs q z hm ⟨r,hsub ⟨r,hr⟩⟩).symm.trans hy)
  have hbound : ‖y‖ ≤ M := by
    have h' : f ⟨(r : ℝ≥0),hr⟩ ≤ M := hM ⟨_,rfl⟩
    simpa only [f, he] using h'
  linarith

private theorem isOpen_compact_count_lt_two {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {ξ : Conf | ξ.toMeasure K < 2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro ξ hξ
  obtain ⟨U,hKU,hU,hUm⟩ := K.exists_isOpen_lt_of_lt (μ := ξ.toMeasure) _ hξ
  obtain ⟨f,hf1,hf0,hfI⟩ := exists_cc_between hK hU hKU
  have hξ' : ξ.stat f < 2 :=
    (stat_le_measure ξ hU.measurableSet hfI hf0 (hUm.trans_le le_top).ne).trans_lt
      (by simpa using ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hUm)
  filter_upwards [(isOpen_Iio.preimage (continuous_stat f)).mem_nhds hξ'] with η hη
  by_contra! hn
  have hc := measure_le_stat η hK hfI hf1
  have ht : (2 : ℝ) ≤ (η.toMeasure K).toReal := by
    simpa using ENNReal.toReal_mono hK.measure_lt_top.ne hn
  exact (not_lt_of_ge (ht.trans hc)) hη

private theorem rational_tube_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : RationalTube, 0 < D.2.1 ∧ D.2.1 < D.2.2 ∧
      z ∈ Metric.ball (center D) (D.2.1 : ℝ) ∧
      Metric.closedBall (center D) (D.2.2 : ℝ) ⊆ Metric.closedBall z ε := by
  obtain ⟨x,hx₁,hx₂⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨y,hy₁,hy₂⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨s,hs₁,hs₂⟩ := exists_rat_btwn (show ε/2 < 3*ε/4 by linarith)
  let D : RationalTube := ((x,y),r,s)
  have hshift : dist (center D) z < ε/4 := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    change |(x : ℝ) - z.re| + |(y : ℝ) - z.im| < ε/4
    have hx : |(x : ℝ) - z.re| < ε/8 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hy : |(y : ℝ) - z.im| < ε/8 := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · change 0 < r
    exact_mod_cast (show (0 : ℝ) < (r : ℝ) by linarith)
  · change r < s
    exact_mod_cast hr₂.trans hs₁
  · rw [Metric.mem_ball,dist_comm]
    exact hshift.trans hr₁
  · intro v hv
    change dist v (center D) ≤ (s : ℝ) at hv
    change dist v z ≤ ε
    linarith [dist_triangle v (center D) z]

private theorem branch_has_tube {w : Path} (hs : AllSimple w) (a : Branch w)
    (t : a.I) {V : Set ℂ} (hV : IsOpen V) (htV : a.pos t ∈ V) :
    ∃ D : RationalTube, ∃ U : Set ℝ≥0, 0 < D.2.1 ∧ D.2.1 < D.2.2 ∧
      IsOpen U ∧ t.val ∈ U ∧ inside D ⊆ V ∧
      ∀ s ∈ U, ∃ hsI : s ∈ a.I, a.pos ⟨s,hsI⟩ ∈ inside D ∧ tubeAt w D s := by
  let z := a.pos t
  have h₁ : (w t.val).toMeasure {z} = 1 := by
    apply le_antisymm _ (a.present t)
    rw [← mult_cast]
    exact_mod_cast hs t.val z
  obtain ⟨r,hr,hcount⟩ := exists_outer (w t.val) z 0
  rw [Metric.closedBall_zero,h₁] at hcount
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds htV)
  let ε := min r (δ/2)
  have hε : 0 < ε := lt_min hr (by linarith)
  obtain ⟨D,hD₁,hD₂,hz,henclose⟩ := rational_tube_near z hε
  have hOuterR : Metric.closedBall (center D) (D.2.2 : ℝ) ⊆ Metric.closedBall z r :=
    henclose.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hDV : inside D ⊆ V :=
    (inside_subset_outside hD₂).trans (Metric.ball_subset_closedBall.trans
      (henclose.trans ((Metric.closedBall_subset_ball
        ((min_le_right r (δ/2)).trans_lt (by linarith))).trans hδV)))
  let A : Set a.I := a.pos ⁻¹' Metric.ball (center D) (D.2.1 : ℝ)
  let B : Set ℝ≥0 := w ⁻¹' {ξ : Conf | ξ.toMeasure (Metric.closedBall z r) < 2}
  let U := ((Subtype.val : a.I → ℝ≥0) '' A) ∩ B
  have hU : IsOpen U :=
    (a.isOpen.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage a.continuous_pos)).inter
      ((isOpen_compact_count_lt_two (isCompact_closedBall z r)).preimage w.continuous)
  refine ⟨D,U,hD₁,hD₂,hU,⟨⟨t,hz,rfl⟩,hcount.trans_lt (by norm_num)⟩,hDV,?_⟩
  rintro s ⟨⟨u,hu,rfl⟩,hB⟩
  have hin : a.pos u ∈ inside D := Metric.ball_subset_closedBall hu
  have hlt : (w u.val).toMeasure (Metric.closedBall z r) < 2 := hB
  obtain ⟨k,hk⟩ := count_closedBall (w u.val) z r
  rw [hk] at hlt
  have hklt : k < 2 := by exact_mod_cast hlt
  have hK : (w u.val).toMeasure (Metric.closedBall z r) ≤ 1 := by
    rw [hk]
    exact_mod_cast (show k ≤ 1 by omega)
  exact ⟨u.property,hin,(a.present u).trans (measure_mono (singleton_subset_iff.mpr hin)),
    (measure_mono (Metric.ball_subset_closedBall.trans hOuterR)).trans hK⟩

private theorem rational_mesh {q r : ℚ≥0} (hqr : q ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ : ℕ → ℚ≥0) (N : ℕ), τ 0 = q ∧ τ N = r ∧ Monotone τ ∧
      (∀ i, τ i ≤ r) ∧ ∀ i, ((τ (i+1) : ℝ≥0) : ℝ) - (τ i : ℝ≥0) < δ := by
  obtain ⟨d,hd,hdδ⟩ := nnrat_between (Real.toNNReal_pos.mpr hδ)
  have hd' : (0 : ℚ≥0) < d := by exact_mod_cast hd
  have he : ((d : ℝ≥0) : ℝ) < δ := by
    have hh := NNReal.coe_lt_coe.mpr hdδ
    rwa [Real.coe_toNNReal _ hδ.le] at hh
  let τ (n : ℕ) : ℚ≥0 := min (q + (n : ℚ≥0) * d) r
  obtain ⟨N,hN⟩ := exists_nat_gt (r / d)
  have hNr : r ≤ q + (N : ℚ≥0) * d :=
    ((div_lt_iff₀ hd').mp hN).le.trans (le_add_of_nonneg_left zero_le)
  refine ⟨τ,N,by simp [τ,hqr], min_eq_right hNr, fun m n hmn => ?_,
    fun i => min_le_right _ _, fun i => ?_⟩
  · change min (q + (m : ℚ≥0) * d) r ≤ min (q + (n : ℚ≥0) * d) r
    gcongr
  · have hstep : τ (i+1) ≤ τ i + d := by
      have hid : q + ((i+1 : ℕ) : ℚ≥0) * d = q + (i : ℚ≥0) * d + d := by
        push_cast
        ring
      change min (q + ((i+1 : ℕ) : ℚ≥0) * d) r ≤ min (q + (i : ℚ≥0) * d) r + d
      rw [hid]
      by_cases h : q + (i : ℚ≥0) * d ≤ r
      · rw [min_eq_left h]
        exact min_le_left _ _
      · rw [min_eq_right (le_of_not_ge h)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right zero_le)
    have hstep' : (τ (i+1) : ℝ≥0) ≤ (τ i : ℝ≥0) + (d : ℝ≥0) := by exact_mod_cast hstep
    have hh := NNReal.coe_le_coe.mpr hstep'
    rw [NNReal.coe_add] at hh
    linarith

private theorem branch_prefix {w : Path} (hs : AllSimple w) (a : Branch w)
    {q r : ℚ≥0} (hre : q ≤ r) (hq : (q : ℝ≥0) ∈ a.I) (hr : (r : ℝ≥0) ∈ a.I)
    (n T : ℕ) {C : RationalTube} (hC : a.pos ⟨(q : ℝ≥0),hq⟩ ∈ inside C)
    (hFinish : ∀ D : RationalTube, a.pos ⟨(r : ℝ≥0),hr⟩ ∈ inside D →
      ∃ tr, reaches w n T tr r D) :
    ∃ tr, reaches w n T tr q C := by
  classical
  let K := Icc (q : ℝ≥0) (r : ℝ≥0)
  have hK : K ⊆ a.I := a.ordConnected.out hq hr
  have hex (t : K) := branch_has_tube hs a ⟨t.val,hK t.property⟩ isOpen_univ (mem_univ _)
  choose tube U h₁ h₂ hU htU _hV hmem using hex
  have hcover : K ⊆ ⋃ t : K, U t :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,htU ⟨x,hx⟩⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU hcover
  obtain ⟨τ,N,hτ0,hτN,hMono,hτU,hGap⟩ := rational_mesh hre hδ
  have hτK (i : ℕ) : (τ i : ℝ≥0) ∈ K := by
    have hq' : q ≤ τ i := hτ0 ▸ hMono (Nat.zero_le i)
    exact ⟨by exact_mod_cast hq',by exact_mod_cast hτU i⟩
  let v (s : ℝ≥0) : ℂ := if h : s ∈ a.I then a.pos ⟨s,h⟩ else 0
  have hv (s : ℝ≥0) (h : s ∈ a.I) : v s = a.pos ⟨s,h⟩ := by simp [v,h]
  have hStart : v (τ 0 : ℝ≥0) ∈ inside C := by rwa [hτ0,hv _ hq]
  have hSteps (i : ℕ) : ∃ D, tubeOK w D (τ i) (τ (i+1)) ∧
      v (τ i : ℝ≥0) ∈ inside D ∧ v (τ (i+1) : ℝ≥0) ∈ inside D := by
    have hM : (τ i : ℝ≥0) ≤ (τ (i+1) : ℝ≥0) := by exact_mod_cast hMono (Nat.le_succ i)
    obtain ⟨t,ht⟩ := hLeb _ (hτK i)
    have hin : Icc (τ i : ℝ≥0) (τ (i+1) : ℝ≥0) ⊆ U t := by
      intro x hx
      apply ht
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx.1))]
      exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hx.2) _).trans_lt (hGap i)
    refine ⟨tube t, ⟨h₁ t,h₂ t,fun s hs₁ hs₂ =>
      (hmem t s (hin ⟨by exact_mod_cast hs₁,by exact_mod_cast hs₂⟩)).choose_spec.2⟩, ?_, ?_⟩
    · obtain ⟨h,hm,_⟩ := hmem t _ (hin (left_mem_Icc.mpr hM))
      rwa [hv _ h]
    · obtain ⟨h,hm,_⟩ := hmem t _ (hin (right_mem_Icc.mpr hM))
      rwa [hv _ h]
  have hTransport (i : ℕ) : ∃ D, v (τ i : ℝ≥0) ∈ inside D ∧
      ∀ tr, reaches w n T tr (τ i) D → ∃ chain, reaches w n T chain q C := by
    induction i with
    | zero => exact ⟨C,hStart,fun tr ht => ⟨tr,hτ0 ▸ ht⟩⟩
    | succ i ih =>
      obtain ⟨D,hD,hTr⟩ := ih
      rcases lt_or_eq_of_le (hMono (Nat.le_succ i)) with hStrict | hEq
      · obtain ⟨E,hTube,hE₁,hE₂⟩ := hSteps i
        refine ⟨E,hE₂,fun tr hh => ?_⟩
        have hAtom : 1 ≤ (w (τ i : ℝ≥0)).toMeasure {v (τ i : ℝ≥0)} := by
          rw [hv _ (hK (hτK i))]
          exact a.present ⟨_,hK (hτK i)⟩
        have hJoin : joins w (τ i) D E :=
          hAtom.trans (measure_mono (singleton_subset_iff.mpr ⟨hD,hE₁⟩))
        exact hTr ((τ (i+1),E)::tr) ⟨hStrict,hTube,hJoin,hh⟩
      · exact ⟨D,hEq ▸ hD,fun tr ht => hTr tr (hEq.symm ▸ ht)⟩
  obtain ⟨D,hD,hTr⟩ := hTransport N
  have hDr : a.pos ⟨(r : ℝ≥0),hr⟩ ∈ inside D := by
    rwa [hτN,hv _ hr] at hD
  obtain ⟨tr,htr⟩ := hFinish D hDr
  exact hTr tr (hτN.symm ▸ htr)

private theorem nnrat_interval_in_open {U : Set ℝ≥0} (hU : IsOpen U)
    {t s : ℝ≥0} (ht : t ∈ U) (hs : s < t) :
    ∃ r e : ℚ≥0, s < (r : ℝ≥0) ∧ r < e ∧ Icc (r : ℝ≥0) (e : ℝ≥0) ⊆ U := by
  obtain ⟨l,u,_,hN,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds ht)
  have hl : l < t := by
    let : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨s,hs⟩
    have hI : ∀ᶠ v in 𝓝[<] t, v ∈ Icc l u := nhdsWithin_le_nhds hN
    obtain ⟨v,hv,hvt⟩ := (hI.and self_mem_nhdsWithin).exists
    exact hv.1.trans_lt hvt
  obtain ⟨v,htv,hv⟩ : ∃ v, t < v ∧ v ∈ Icc l u := Eventually.exists_gt hN
  obtain ⟨r,hr,hrt⟩ := nnrat_between (max_lt hs hl)
  obtain ⟨e,hte,he⟩ := nnrat_between htv
  exact ⟨r,e,(le_max_left _ _).trans_lt hr,by exact_mod_cast hrt.trans hte,
    (Icc_subset_Icc ((le_max_right _ _).trans hr.le) (he.le.trans hv.2)).trans hsub⟩

private theorem mem_badAt_of_finite_endpoint {w : Path} (hs : AllSimple w) {q : ℚ≥0}
    (a : Branch w) (ha : a.Maximal) (hq : (q : ℝ≥0) ∈ a.I)
    {b : ℝ≥0} (hb : a.RightEndpoint b) : w ∈ badAt q := by
  obtain ⟨T,hT⟩ := exists_nat_gt b
  obtain ⟨C,U,h₁,h₂,_,hUq,_,hU⟩ :=
    branch_has_tube hs a ⟨q,hq⟩ isOpen_univ (mem_univ _)
  obtain ⟨_,hC,hAt⟩ := hU (q : ℝ≥0) hUq
  have hSeed : tubeOK w C q q := ⟨h₁,h₂,fun u hqu huq => le_antisymm huq hqu ▸ hAt⟩
  refine ⟨T,C,hSeed,fun n => ?_⟩
  let l := comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b)
  let : NeBot l := a.rightEndpoint_neBot hb
  have hqLt : (q : ℝ≥0) < b := before_rightEndpoint hb hq
  have hlate : ∀ᶠ t : a.I in l, (q : ℝ≥0) < t.val :=
    preimage_mem_comap (nhdsWithin_le_nhds (Ioi_mem_nhds hqLt))
  have hlarge : ∀ᶠ t : a.I in l, (n : ℝ) < ‖a.pos t‖ :=
    (tendsto_atTop.mp (a.tendsto_norm_at_rightEndpoint hs ha hb) ((n : ℝ)+1)).mono
      (fun _ h => by linarith)
  obtain ⟨t,htq,htn⟩ := (hlate.and hlarge).exists
  let V : Set ℂ := {z | (n : ℝ) < ‖z‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  obtain ⟨D,J,hD₁,hD₂,hJ,htJ,hDV,hAtoms⟩ := branch_has_tube hs a t hV htn
  obtain ⟨r,e,hqr,hre,hI⟩ := nnrat_interval_in_open hJ htJ htq
  have hre' : (r : ℝ≥0) ≤ (e : ℝ≥0) := by exact_mod_cast hre.le
  obtain ⟨hr,hDr,_⟩ := hAtoms r (hI (left_mem_Icc.mpr hre'))
  obtain ⟨he,_,_⟩ := hAtoms e (hI (right_mem_Icc.mpr hre'))
  have heT : e ≤ (T : ℚ≥0) := by
    have h : (e : ℝ≥0) ≤ (T : ℝ≥0) := (hb.1.1 he).trans hT.le
    exact_mod_cast h
  have hD : tubeOK w D r e :=
    ⟨hD₁,hD₂,fun u hu₁ hu₂ =>
      (hAtoms u (hI ⟨by exact_mod_cast hu₁,by exact_mod_cast hu₂⟩)).choose_spec.2⟩
  apply branch_prefix hs a (by exact_mod_cast hqr.le) hq hr n T hC
  intro E hE
  have hJoin : joins w r E D := (a.present ⟨r,hr⟩).trans
    (measure_mono (singleton_subset_iff.mpr ⟨hE,hDr⟩))
  exact ⟨[(e,D)],hre,hD,hJoin,heT,hDV⟩

theorem mem_badAt_iff_finite_right_endpoint {w : Path} (hs : AllSimple w) (q : ℚ≥0) :
    w ∈ badAt q ↔
      ∃ a : Branch w, a.Maximal ∧ (q : ℝ≥0) ∈ a.I ∧ ∃ b, a.RightEndpoint b :=
  ⟨finite_endpoint_of_mem_badAt hs, fun ⟨a,ha,hq,_,hb⟩ =>
    mem_badAt_of_finite_endpoint hs a ha hq hb⟩

theorem not_mem_badInit_iff_initialBounded {w : Path} (hs : AllSimple w) :
    w ∉ badInit ↔ InitialBounded w := by
  rw [badInit, mem_badAt_iff_finite_right_endpoint hs,
    initialBounded_iff_no_initial_finite_right_endpoint hs]
  simp [imp_iff_not_or]

private def shiftBranch {w : Path} (a : Branch w) (s : ℝ≥0) (hs : s ∈ a.I) :
    Branch (shift s w) where
  I := (fun t => s + t) ⁻¹' a.I
  nonempty := ⟨0,by simpa using hs⟩
  isOpen := a.isOpen.preimage (continuous_const.add continuous_id)
  ordConnected := ⟨fun _ hx _ hy _ h => a.ordConnected.out hx hy
    ⟨add_le_add_right h.1 s,add_le_add_right h.2 s⟩⟩
  pos := fun t => a.pos ⟨s + t.val,t.property⟩
  continuous_pos := a.continuous_pos.comp
    (((continuous_const.add continuous_id).comp continuous_subtype_val).subtype_mk _)
  present := fun t => a.present ⟨s + t.val,t.property⟩

private theorem not_initialBounded_shift_of_rightEndpoint {w : Path} (hs : AllSimple w)
    (a : Branch w) (ha : a.Maximal) {b s : ℝ≥0} (hb : a.RightEndpoint b)
    (hsI : s ∈ a.I) : ¬ InitialBounded (shift s w) := by
  intro hB
  let v := shift s w
  have hsv : AllSimple v := fun u => hs (s+u)
  let c := shiftBranch a s hsI
  have hc : 0 ∈ c.I := by simpa [c,shiftBranch] using hsI
  let z := c.pos ⟨0,hc⟩
  have hz : 1 ≤ (v 0).toMeasure {z} := c.present ⟨0,hc⟩
  let d := maximalBranch v hsv 0 z hz
  have he : c.Extends d := c.extends_maximalBranch hsv ⟨hc,rfl⟩ hz
  obtain ⟨M,hM⟩ := hB d (maximalBranch_maximal v hsv 0 z hz) (he.1 hc) (b-s)
  let l := comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b)
  let : NeBot l := a.rightEndpoint_neBot hb
  have hsLt : s < b := before_rightEndpoint hb hsI
  have hlate : ∀ᶠ t : a.I in l, s < t.val :=
    preimage_mem_comap (nhdsWithin_le_nhds (Ioi_mem_nhds hsLt))
  have hlarge : ∀ᶠ t : a.I in l, M + 1 ≤ ‖a.pos t‖ :=
    tendsto_atTop.mp (a.tendsto_norm_at_rightEndpoint hs ha hb) (M+1)
  obtain ⟨t,hts,htM⟩ := (hlate.and hlarge).exists
  let r := t.val - s
  have hr : s+r = t.val := add_tsub_cancel_of_le hts.le
  have hrI : r ∈ c.I := by
    change s+r ∈ a.I
    rw [hr]
    exact t.property
  have hrB : r ≤ b-s := tsub_le_tsub_right (hb.1.1 t.property) s
  have heq : c.pos ⟨r,hrI⟩ = a.pos t :=
    congrArg a.pos (Subtype.ext hr)
  have hle := hM ⟨r,he.1 hrI⟩ hrB
  rw [← he.2 ⟨r,hrI⟩,heq] at hle
  linarith

open PolarPathEvent (PosRat)

/-- A branch which dies at a finite right endpoint is visible in a positive
rational shift. All-time simplicity is required for the certificate equivalence. -/
theorem badRight_subset_iUnion_shift_badInit :
    {w | AllSimple w} ∩ badRight ⊆
      ⋃ q : PosRat, shift (q.val : ℝ≥0) ⁻¹' badInit := by
  rintro w ⟨hs,hw⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hw
  obtain ⟨a,ha,hpI,b,hb⟩ := (mem_badAt_iff_finite_right_endpoint hs p).mp hp
  obtain ⟨t,hpt,ht⟩ : ∃ t, (p : ℝ≥0) < t ∧ t ∈ a.I :=
    Eventually.exists_gt (a.isOpen.mem_nhds hpI)
  obtain ⟨r,hpr,hrt⟩ := nnrat_between hpt
  have hr : (0 : ℚ≥0) < r := by
    exact_mod_cast (zero_le.trans_lt hpr : (0 : ℝ≥0) < (r : ℝ≥0))
  have hrI := a.ordConnected.out hpI ht ⟨hpr.le,hrt.le⟩
  refine mem_iUnion.mpr ⟨⟨r,hr⟩, ?_⟩
  change shift (r : ℝ≥0) w ∈ badInit
  by_contra h
  have hs' : AllSimple (shift (r : ℝ≥0) w) := fun u => hs ((r : ℝ≥0)+u)
  exact not_initialBounded_shift_of_rightEndpoint hs a ha hb hrI
    ((not_mem_badInit_iff_initialBounded hs').mp h)

section ConditionalAssembly

open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.ConfSpace.Labeling (simpleInfinite measurableSet_simpleInfinite)

def B5 : Prop := ginForm.cap {s | 0 < P s badInit} = 0

def B5Good : Prop :=
  ∃ Y : Set Conf, MeasurableSet Y ∧ ginForm.cap Yᶜ = 0 ∧ Y ⊆ simpleInfinite ∧
    ∀ s ∈ Y, ∀ᵐ w ∂(P s), ev 0 w = s ∧ (∀ t, ev t w ∈ Y) ∧ w ∉ badRight

def B5Faithful : Prop := ginForm.cap {s | ¬ ∀ᵐ w ∂(P s), InitialBounded w} = 0

private theorem badInit_subset_badRight : badInit ⊆ badRight :=
  fun _ hw => mem_iUnion.mpr ⟨0,hw⟩

private theorem ae_not_mem_badInit_of_B4 (h : B4Input) :
    ∀ᵐ w ∂(mu.bind P), w ∉ badInit := by
  filter_upwards [h.2] with w hw
  have hs : AllSimple w := fun t => (hw.1 t).1
  intro hbad
  obtain ⟨a,hMax,_,b,hb⟩ := (mem_badAt_iff_finite_right_endpoint hs 0).mp hbad
  exact hb.2 (hw.2 a hMax ▸ mem_univ b)

/-- Conditional DB5.D compilation on the exact equilibrium B4 input.
The same Borel co-polar set gives invariance and absence of finite right endpoints. -/
theorem ginInf_nonExplosion_good_of_B4 (h : B4Input) : B5Good := by
  have hnull : (mu.bind P) badInit = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using ae_not_mem_badInit_of_B4 h
  obtain ⟨Y,hsub,hgood,hshift⟩ := PolarPathEvent.gin_exists_good_avoid_shift_rat
    measurableSet_badInit hnull measurableSet_simpleInfinite h.1
  refine ⟨Y,hgood.1,hgood.2.1,hsub,fun s hs => ?_⟩
  have hUnion : (P s) (⋃ q : PosRat, shift (q.val : ℝ≥0) ⁻¹' badInit) = 0 :=
    measure_iUnion_null (hshift s hs)
  have hAE : ∀ᵐ w ∂(P s), w ∉ ⋃ q : PosRat, shift (q.val : ℝ≥0) ⁻¹' badInit := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hUnion
  filter_upwards [hgood.2.2 s hs,hAE] with w hw havoid
  exact ⟨hw.1,hw.2,fun hr => havoid
    (badRight_subset_iUnion_shift_badInit ⟨fun t => (hsub (hw.2 t)).1,hr⟩)⟩

theorem b5Faithful_of_b5Good (h : B5Good) : B5Faithful := by
  obtain ⟨Y,_,hcap,hsub,hgood⟩ := h
  unfold B5Faithful
  apply le_antisymm _ zero_le
  refine (ginForm.cap_mono (b := Yᶜ) ?_).trans hcap.le
  intro s hs hsY
  apply hs
  filter_upwards [hgood s hsY] with w hw
  exact (not_mem_badInit_iff_initialBounded (fun t => (hsub (hw.2.1 t)).1)).mp
    (fun hb => hw.2.2 (badInit_subset_badRight hb))

theorem ginInf_nonExplosion_of_B4 (h : B4Input) : B5 := by
  obtain ⟨Y,_,hcap,_,hgood⟩ := ginInf_nonExplosion_good_of_B4 h
  unfold B5
  apply le_antisymm _ zero_le
  refine (ginForm.cap_mono (b := Yᶜ) ?_).trans hcap.le
  intro s hs hsY
  have hab : ∀ᵐ w ∂(P s), w ∉ badInit :=
    (hgood s hsY).mono fun _ hw hb => hw.2.2 (badInit_subset_badRight hb)
  have hzero : P s badInit = 0 := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hab
  exact (ne_of_gt hs) hzero

theorem ginInf_nonExplosion_faithful_of_B4 (h : B4Input) : B5Faithful :=
  b5Faithful_of_b5Good (ginInf_nonExplosion_good_of_B4 h)

theorem ginInf_nonExplosion_faithful_of_frozen_B4
    (h : ginForm.cap simpleInfiniteᶜ = 0 ∧ (mu.bind P) AtomBranches.WNE = 1) :
    B5Faithful :=
  ginInf_nonExplosion_faithful_of_B4 (b4Input_of_frozen_B4 h)

end ConditionalAssembly

end Ginibre.Dyn.BranchTubes
