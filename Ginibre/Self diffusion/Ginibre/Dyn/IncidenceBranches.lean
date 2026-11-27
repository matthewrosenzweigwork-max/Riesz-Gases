import Ginibre.Dyn.AtomBranches
import Ginibre.Dyn.NonCollisionCap
import Mathlib.Topology.Order.T5

/-! Maximal atom branches built from the reviewed segment continuation. -/

noncomputable section

namespace Ginibre.Dyn.IncidenceBranches

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Labeling (simpleInfinite)
open Ginibre.ConfSpace.Campbell (mult_cast)
open GinibreLimit.Simple (simple)
open Ginibre.Dyn.AtomBranches
  (Path «continue?» continue_eq_some_iff continue_eq_some_iff_segment
    continue_self_eq_some_iff trace_eqOn exists_isTrace)

abbrev AllSimple (w : Path) : Prop := ∀ t, simple (w t)

/-- Closed incidence along a continuous vague path, with no simplicity requirement. -/
theorem isClosed_incidence (w : Path) :
    IsClosed {p : ℝ≥0 × ℂ | 1 ≤ (w p.1).toMeasure {p.2}} := by
  have h := (AtomBranches.isClosed_singleton_ge 1).preimage
    ((w.continuous.comp continuous_fst).prodMk continuous_snd)
  simpa using h

private theorem singleton_eq_one (w : Path) (hs : AllSimple w) {t : ℝ≥0} {z : ℂ}
    (hz : 1 ≤ (w t).toMeasure {z}) : (w t).toMeasure {z} = 1 := by
  apply le_antisymm _ hz
  rw [← mult_cast]
  exact_mod_cast hs t z

private theorem continue_restrict {w : Path} {s t : ℝ≥0} {z y : ℂ}
    (h : «continue?» w s t z = some y) {v : ℝ≥0} (hv : v ∈ uIcc s t) :
    ∃ x, «continue?» w s v z = some x := by
  obtain ⟨a, ha, _⟩ := continue_eq_some_iff.mp h
  obtain ⟨b, hb, he⟩ := exists_isTrace a ha.1 (w := w) (t := v)
    (fun r hr => ha.2.2 r (uIcc_subset_uIcc_left hv hr))
  exact ⟨a v, continue_eq_some_iff.mpr ⟨b, hb, he⟩⟩

/-- Concatenate successful continuation segments in any order of their times.
On their overlap the traces agree by the existing segment uniqueness theorem. -/
theorem continue_trans {w : Path} {s t u : ℝ≥0} {x y z : ℂ}
    (h₁ : «continue?» w s t x = some y) (h₂ : «continue?» w t u y = some z) :
    «continue?» w s u x = some z := by
  classical
  obtain ⟨a, ha, hat⟩ := continue_eq_some_iff.mp h₁
  obtain ⟨b, hb, hbu⟩ := continue_eq_some_iff.mp h₂
  let I := uIcc s t
  let J := uIcc t u
  have hat' : a t = b t := hat.trans hb.1.symm
  have hIJ : EqOn a b (I ∩ J) := by
    have hI : I.OrdConnected := inferInstance
    have hJ : J.OrdConnected := inferInstance
    exact trace_eqOn (hI.inter hJ).isPreconnected ⟨right_mem_uIcc, left_mem_uIcc⟩
      hat' w.continuous.continuousOn a.continuous.continuousOn b.continuous.continuousOn
      (fun r hr => ha.2.2 r hr.1) (fun r hr => hb.2.2 r hr.2)
  let c (v : ℝ≥0) := if v ∈ I then a v else b v
  have hcI : EqOn c a I := fun v hv => ite_eq_left hv
  have hcJ : EqOn c b J := by
    intro v hv
    by_cases h : v ∈ I
    · exact (ite_eq_left h).trans (hIJ ⟨h,hv⟩)
    · exact ite_eq_right h
  have hc : ContinuousOn c (uIcc s u) :=
    (((a.continuous.continuousOn.congr hcI).union_of_isClosed
      (b.continuous.continuousOn.congr hcJ) isClosed_Icc isClosed_Icc)).mono
        uIcc_subset_uIcc_union_uIcc
  apply continue_eq_some_iff_segment.mpr
  refine ⟨⟨(uIcc s u).domRestrict c, hc.domRestrict⟩, ?_, ?_, ?_⟩
  · exact (hcI left_mem_uIcc).trans ha.1
  · exact (hcJ right_mem_uIcc).trans hbu
  · intro v
    change (w v.val).toMeasure {c v.val} = 1
    rcases uIcc_subset_uIcc_union_uIcc v.property with h | h
    · rw [hcI h]; exact ha.2.2 v h
    · rw [hcJ h]; exact hb.2.2 v h

/-- An open, connected time chart obtained by pulling back an atom chart in Conf. -/
private theorem time_chart (w : Path) {t : ℝ≥0} {z : ℂ} (hz : (w t).toMeasure {z} = 1) :
    ∃ J : Set ℝ≥0, ∃ ht : t ∈ J, IsOpen J ∧ J.OrdConnected ∧
      ∃ c : C(J, ℂ), c ⟨t,ht⟩ = z ∧ ∀ r : J, 1 ≤ (w r.val).toMeasure {c r} := by
  obtain ⟨U, hU, hUopen, a, ha, hAtoms⟩ := AtomBranches.exists_continuous_chart hz
  let S := w ⁻¹' U
  let J := ordConnectedComponent S t
  have ht : t ∈ J := self_mem_ordConnectedComponent.mpr hU
  have hS : IsOpen S := hUopen.preimage w.continuous
  have hJ : IsOpen J := isOpen_iff_mem_nhds.mpr fun r hr => by
    change uIcc t r ⊆ S at hr
    change ordConnectedComponent S t ∈ 𝓝 r
    rw [ordConnectedComponent_eq hr, ordConnectedComponent_mem_nhds]
    exact hS.mem_nhds (hr right_mem_uIcc)
  let b : C(J, U) := ⟨fun r => ⟨w r.val,
    ordConnectedComponent_subset (s := S) (x := t) r.property⟩,
    (w.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨J, ht, hJ, inferInstance, a.comp b, ha, fun r => hAtoms (b r)⟩

private theorem continue_in_chart {w : Path} (hs : AllSimple w)
    {J : Set ℝ≥0} (hJ : J.OrdConnected) {c : C(J, ℂ)}
    (hAtoms : ∀ r : J, 1 ≤ (w r.val).toMeasure {c r}) (s t : J) :
    «continue?» w s.val t.val (c s) = some (c t) := by
  let b : C(↥(uIcc s.val t.val), J) :=
    ⟨fun r => ⟨r.val, hJ.uIcc_subset s.property t.property r.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  exact continue_eq_some_iff_segment.mpr
    ⟨c.comp b, rfl, rfl, fun r => singleton_eq_one w hs (hAtoms (b r))⟩

/-- A branch has an interval domain open in the nonnegative time axis. -/
structure Branch (w : Path) where
  I : Set ℝ≥0
  nonempty : I.Nonempty
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  pos : I → ℂ
  continuous_pos : Continuous pos
  present : ∀ t : I, 1 ≤ (w t.val).toMeasure {pos t}

def Branch.Extends {w : Path} (a b : Branch w) : Prop :=
  ∃ h : a.I ⊆ b.I, ∀ t : a.I, a.pos t = b.pos ⟨t.val, h t.property⟩

def Branch.Maximal {w : Path} (a : Branch w) : Prop :=
  ∀ b : Branch w, a.Extends b → b.I ⊆ a.I

def Branch.Through {w : Path} (a : Branch w) (q : ℝ≥0) (z : ℂ) : Prop :=
  ∃ hq : q ∈ a.I, a.pos ⟨q,hq⟩ = z

/-- One branch restricts to exactly the existing continuation on any pair of live times. -/
theorem Branch.continue_eq {w : Path} (hs : AllSimple w) (a : Branch w) (s t : a.I) :
    «continue?» w s.val t.val (a.pos s) = some (a.pos t) :=
  continue_in_chart hs a.ordConnected (c := ⟨a.pos, a.continuous_pos⟩) a.present s t

/-- The domain consists exactly of times reachable by segment continuation. -/
def continuationDomain (w : Path) (q : ℝ≥0) (z : ℂ) : Set ℝ≥0 :=
  {t | «continue?» w q t z ≠ none}

private def continuationPos (w : Path) (q : ℝ≥0) (z : ℂ)
    (t : continuationDomain w q z) : ℂ :=
  («continue?» w q t.val z).getD 0

private theorem continuationPos_spec (w : Path) (q : ℝ≥0) (z : ℂ)
    (t : continuationDomain w q z) :
    «continue?» w q t.val z = some (continuationPos w q z t) := by
  have h := t.property
  change «continue?» w q t.val z ≠ none at h
  cases he : «continue?» w q t.val z with
  | none => exact (h he).elim
  | some y => simp [continuationPos, he]

private theorem continuationPos_present (w : Path) (q : ℝ≥0) (z : ℂ)
    (t : continuationDomain w q z) :
    1 ≤ (w t.val).toMeasure {continuationPos w q z t} := by
  obtain ⟨a, ha, h⟩ := continue_eq_some_iff.mp (continuationPos_spec w q z t)
  rw [← h]
  exact (ha.2.2 t.val right_mem_uIcc).ge

private theorem continuation_local (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (s : continuationDomain w q z) :
    ∃ J : Set ℝ≥0, s.val ∈ J ∧ IsOpen J ∧
      ∃ hsub : J ⊆ continuationDomain w q z, ∃ c : C(J, ℂ),
        ∀ t : J, continuationPos w q z ⟨t.val, hsub t.property⟩ = c t := by
  have hmass := singleton_eq_one w hs (continuationPos_present w q z s)
  obtain ⟨J, hsJ, hJ, hconn, c, hc, hcAtoms⟩ := time_chart w hmass
  have hstep (t : J) : «continue?» w q t.val z = some (c t) :=
    continue_trans (continuationPos_spec w q z s)
      (hc ▸ continue_in_chart hs hconn hcAtoms ⟨s.val,hsJ⟩ t)
  have hsub : J ⊆ continuationDomain w q z := fun t ht => by
    change «continue?» w q t z ≠ none
    rw [hstep ⟨t,ht⟩]
    simp
  refine ⟨J, hsJ, hJ, hsub, c, fun t => ?_⟩
  exact Option.some.inj ((continuationPos_spec w q z ⟨t.val,hsub t.property⟩).symm.trans (hstep t))

/-- The maximal branch through a point of incidence, explicitly defined from
the successful continuations through that point. -/
def maximalBranch (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (hz : 1 ≤ (w q).toMeasure {z}) : Branch w where
  I := continuationDomain w q z
  nonempty := ⟨q, by
    change «continue?» w q q z ≠ none
    rw [continue_self_eq_some_iff.mpr ⟨singleton_eq_one w hs hz, rfl⟩]
    simp⟩
  isOpen := isOpen_iff_mem_nhds.mpr fun t ht => by
    obtain ⟨J, htJ, hJ, hsub, _, _⟩ := continuation_local w hs q z ⟨t,ht⟩
    exact mem_of_superset (hJ.mem_nhds htJ) hsub
  ordConnected := ordConnected_of_uIcc_subset_left fun t ht v hv => by
    obtain ⟨x, hx⟩ := continue_restrict (continuationPos_spec w q z ⟨t,ht⟩) hv
    change «continue?» w q v z ≠ none
    rw [hx]
    simp
  pos := continuationPos w q z
  continuous_pos := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨J, hsJ, hJ, hsub, c, hc⟩ := continuation_local w hs q z s
    let U : Set (continuationDomain w q z) := Subtype.val ⁻¹' J
    have hU : IsOpen U := hJ.preimage continuous_subtype_val
    have hUs : s ∈ U := hsJ
    have hcont : ContinuousOn (continuationPos w q z) U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let b (r : U) : J := ⟨r.val.val,r.property⟩
      have hb : Continuous b :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have he : U.domRestrict (continuationPos w q z) = c ∘ b := by
        funext r
        exact hc (b r)
      rw [he]
      exact c.continuous.comp hb
    exact (hcont s hUs).continuousAt (hU.mem_nhds hUs)
  present := continuationPos_present w q z

/-- The existing partial continuation records the value of the maximal branch
at every time in its domain. -/
theorem maximalBranch_continue_eq (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (hz : 1 ≤ (w q).toMeasure {z}) (t : (maximalBranch w hs q z hz).I) :
    «continue?» w q t.val z = some ((maximalBranch w hs q z hz).pos t) :=
  continuationPos_spec w q z t

theorem maximalBranch_through (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (hz : 1 ≤ (w q).toMeasure {z}) : (maximalBranch w hs q z hz).Through q z := by
  have h : «continue?» w q q z = some z :=
    continue_self_eq_some_iff.mpr ⟨singleton_eq_one w hs hz, rfl⟩
  have hq : q ∈ (maximalBranch w hs q z hz).I := by
    change «continue?» w q q z ≠ none
    simp [h]
  exact ⟨hq, Option.some.inj ((continuationPos_spec w q z ⟨q,hq⟩).symm.trans h)⟩

theorem Branch.extends_maximalBranch {w : Path} (hs : AllSimple w) (a : Branch w)
    {q : ℝ≥0} {z : ℂ} (h : a.Through q z) (hz : 1 ≤ (w q).toMeasure {z}) :
    a.Extends (maximalBranch w hs q z hz) := by
  obtain ⟨hq, he⟩ := h
  have hcont (t : a.I) : «continue?» w q t.val z = some (a.pos t) :=
    he ▸ a.continue_eq hs ⟨q,hq⟩ t
  have hsub : a.I ⊆ (maximalBranch w hs q z hz).I := fun _ ht => by
    change «continue?» w q _ z ≠ none
    rw [hcont ⟨_,ht⟩]
    simp
  exact ⟨hsub, fun t => Option.some.inj
    ((hcont t).symm.trans (continuationPos_spec w q z ⟨t.val,hsub t.property⟩))⟩

private theorem Branch.eq_of_extends_of_domain_eq {w : Path} {a b : Branch w}
    (he : a.Extends b) (hI : a.I = b.I) : a = b := by
  cases a with
  | mk I hne hO hC f hf hp =>
    cases b with
    | mk J hne' hO' hC' g hg hp' =>
      change I = J at hI
      subst J
      obtain ⟨_, h⟩ := he
      have heq : f = g := funext h
      subst g
      rfl

theorem maximalBranch_maximal (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (hz : 1 ≤ (w q).toMeasure {z}) : (maximalBranch w hs q z hz).Maximal := by
  rintro b ⟨hsub, he⟩
  obtain ⟨hq, heq⟩ := maximalBranch_through w hs q z hz
  have hb : b.Through q z := ⟨hsub hq, (he ⟨q,hq⟩).symm.trans heq⟩
  exact (b.extends_maximalBranch hs hb hz).1

theorem existsUnique_maximalBranch (w : Path) (hs : AllSimple w) (q : ℝ≥0) (z : ℂ)
    (hz : 1 ≤ (w q).toMeasure {z}) : ∃! a : Branch w, a.Maximal ∧ a.Through q z := by
  refine ⟨maximalBranch w hs q z hz,
    ⟨maximalBranch_maximal w hs q z hz, maximalBranch_through w hs q z hz⟩, ?_⟩
  intro a ha
  have he := a.extends_maximalBranch hs ha.2 hz
  exact Branch.eq_of_extends_of_domain_eq he (Subset.antisymm he.1 (ha.1 _ he))

/-- At a missing finite time, a maximal branch cannot accumulate in a compact
region of the plane. This also covers a missing left endpoint. -/
theorem Branch.tendsto_norm_at_missing_boundary {w : Path} (hs : AllSimple w)
    (a : Branch w) (ha : a.Maximal) {b : ℝ≥0} (hb : b ∉ a.I) :
    Tendsto (fun t : a.I => ‖a.pos t‖) (comap Subtype.val (𝓝 b)) atTop := by
  classical
  rw [tendsto_atTop]
  intro M
  by_contra hM
  have hfreq : ∃ᶠ t : a.I in comap Subtype.val (𝓝 b),
      a.pos t ∈ Metric.closedBall (0 : ℂ) M :=
    (Filter.not_eventually.mp hM).mono fun _ ht =>
      mem_closedBall_zero_iff.mpr (lt_of_not_ge ht).le
  obtain ⟨z, _, hcl⟩ := (isCompact_closedBall (0 : ℂ) M).exists_mapClusterPt_of_frequently hfreq
  obtain ⟨seq, hpos, htimes⟩ := hcl.exists_seq_tendsto
  have htime : Tendsto (fun n => (seq n).val) atTop (𝓝 b) :=
    tendsto_comap_iff.mp htimes
  have hlimit : Tendsto (fun n => ((seq n).val, a.pos (seq n))) atTop (𝓝 (b,z)) :=
    htime.prodMk_nhds hpos
  have hz : 1 ≤ (w b).toMeasure {z} :=
    (isClosed_incidence w).mem_of_tendsto hlimit
      (Eventually.of_forall fun n => a.present (seq n))
  have hone := singleton_eq_one w hs hz
  obtain ⟨r, hr, U, hU, hbU, hUniq⟩ := AtomBranches.exists_isolating_chart hone
  obtain ⟨J, hbJ, hJ, hconn, c, hc, hAtoms⟩ := time_chart w hone
  let chart (s : ℝ≥0) := if h : s ∈ J then c ⟨s,h⟩ else z
  have hcOn : ContinuousOn chart J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc' : J.domRestrict chart = c := by
      funext s
      simp [chart, s.property]
    rw [hc']
    exact c.continuous
  have hchart : Tendsto chart (𝓝 b) (𝓝 z) := by
    have he : chart b = z := by simpa [chart, hbJ] using hc
    rw [← he]
    exact (hcOn b hbJ).continuousAt (hJ.mem_nhds hbJ)
  have hj_ev : ∀ᶠ n in atTop, (seq n).val ∈ J := htime (hJ.mem_nhds hbJ)
  have hu_ev : ∀ᶠ n in atTop, w (seq n).val ∈ U :=
    (w.continuous.continuousAt.tendsto.comp htime) (hU.mem_nhds hbU)
  have hp_ev : ∀ᶠ n in atTop, a.pos (seq n) ∈ Metric.ball z r :=
    hpos (Metric.ball_mem_nhds z hr)
  have hc_ev : ∀ᶠ n in atTop, chart (seq n).val ∈ Metric.ball z r :=
    (hchart.comp htime) (Metric.ball_mem_nhds z hr)
  have hx_ev : ∀ᶠ n in atTop, ∃ ht : (seq n).val ∈ J,
      a.pos (seq n) = c ⟨(seq n).val, ht⟩ := by
    filter_upwards [hj_ev, hu_ev, hp_ev, hc_ev] with n hj hu hp hcnear
    obtain ⟨y, _, hy⟩ := hUniq (w (seq n).val) hu
    refine ⟨hj, (hy _ ⟨Metric.ball_subset_closedBall hp, a.present (seq n)⟩).trans ?_⟩
    exact (hy _ ⟨Metric.ball_subset_closedBall
      (by simpa [chart, hj] using hcnear), hAtoms ⟨(seq n).val, hj⟩⟩).symm
  obtain ⟨n, hnJ, hn⟩ := hx_ev.exists
  let t := seq n
  have hn' : a.pos t = c ⟨t.val,hnJ⟩ := hn
  have hstep : «continue?» w t.val b (a.pos t) = some z := by
    rw [hn', ← hc]
    exact continue_in_chart hs hconn hAtoms ⟨t.val,hnJ⟩ ⟨b,hbJ⟩
  have he := a.extends_maximalBranch hs (q := t.val) (z := a.pos t)
    ⟨t.property,rfl⟩ (a.present t)
  apply hb (ha _ he ?_)
  change «continue?» w t.val b (a.pos t) ≠ none
  simp [hstep]

/-- A finite right endpoint is a finite least upper bound of the open lifespan. -/
def Branch.RightEndpoint {w : Path} (a : Branch w) (b : ℝ≥0) : Prop :=
  IsLUB a.I b ∧ b ∉ a.I

private theorem Branch.not_mem_of_isLUB {w : Path} (a : Branch w) {b : ℝ≥0}
    (hb : IsLUB a.I b) : b ∉ a.I := by
  intro h
  obtain ⟨t, hbt, ht⟩ : ∃ t, b < t ∧ t ∈ a.I :=
    Eventually.exists_gt (a.isOpen.mem_nhds h)
  exact (not_lt_of_ge (hb.1 ht)) hbt

private theorem Branch.lt_rightEndpoint {w : Path} (a : Branch w) {b : ℝ≥0}
    (hb : a.RightEndpoint b) (t : a.I) : t.val < b :=
  lt_of_le_of_ne (hb.1.1 t.property) (fun h => hb.2 (h ▸ t.property))

private theorem Branch.comap_left_eq {w : Path} (a : Branch w) {b : ℝ≥0}
    (hb : a.RightEndpoint b) :
    comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b) = comap Subtype.val (𝓝 b) := by
  have he : (Subtype.val : a.I → ℝ≥0) ⁻¹' Iio b = univ :=
    eq_univ_of_forall fun t => a.lt_rightEndpoint hb t
  rw [nhdsWithin, comap_inf, comap_principal, he, principal_univ, inf_top_eq]

/-- The left-limit filter of a finite right endpoint is nontrivial. -/
theorem Branch.rightEndpoint_neBot {w : Path} (a : Branch w) {b : ℝ≥0}
    (hb : a.RightEndpoint b) :
    NeBot (comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b)) := by
  rw [a.comap_left_eq hb, comap_neBot_iff_frequently, Subtype.range_coe]
  exact mem_closure_iff_frequently.mp (hb.1.mem_closure a.nonempty)

/-- A maximal branch diverges in norm at every finite right endpoint. -/
theorem Branch.tendsto_norm_at_rightEndpoint {w : Path} (hs : AllSimple w)
    (a : Branch w) (ha : a.Maximal) {b : ℝ≥0} (hb : a.RightEndpoint b) :
    Tendsto (fun t : a.I => ‖a.pos t‖) (comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b)) atTop := by
  rw [a.comap_left_eq hb]
  exact a.tendsto_norm_at_missing_boundary hs ha hb.2

def InitialBounded (w : Path) : Prop :=
  ∀ a : Branch w, a.Maximal → 0 ∈ a.I →
    ∀ u : ℝ≥0, ∃ M : ℝ, ∀ t : a.I, t.val ≤ u → ‖a.pos t‖ ≤ M

/-- The frozen boundedness of the initial branches is exactly the absence of
finite right endpoints of those branches, on an all-time simple path. -/
theorem initialBounded_iff_no_initial_finite_right_endpoint {w : Path} (hs : AllSimple w) :
    InitialBounded w ↔ ∀ a : Branch w, a.Maximal → 0 ∈ a.I → ∀ b, ¬ a.RightEndpoint b := by
  classical
  constructor
  · intro h a ha hzero b hb
    obtain ⟨M, hM⟩ := h a ha hzero b
    let : NeBot (comap (Subtype.val : a.I → ℝ≥0) (𝓝[<] b)) := a.rightEndpoint_neBot hb
    have ht := tendsto_atTop.mp (a.tendsto_norm_at_rightEndpoint hs ha hb) (M + 1)
    obtain ⟨t, ht⟩ := ht.exists
    linarith [hM t (a.lt_rightEndpoint hb t).le]
  · intro h a ha hzero u
    have hunbdd : ¬ BddAbove a.I := by
      intro hB
      have hlub := isLUB_csSup a.nonempty hB
      exact h a ha hzero _ ⟨hlub, a.not_mem_of_isLUB hlub⟩
    have hall (r : ℝ≥0) : r ∈ a.I := by
      obtain ⟨s, hs', hsr⟩ := not_bddAbove_iff.mp hunbdd r
      exact a.ordConnected.out hzero hs' ⟨zero_le, hsr.le⟩
    have hc : Continuous (fun r : ℝ≥0 => ‖a.pos ⟨r,hall r⟩‖) :=
      (a.continuous_pos.comp (continuous_id.subtype_mk _)).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).bddAbove_image hc.continuousOn
    exact ⟨M, fun t ht => hM ⟨t.val, ⟨zero_le, ht⟩, rfl⟩⟩

def AllComplete (w : Path) : Prop :=
  (∀ t, w t ∈ simpleInfinite) ∧ ∀ a : Branch w, a.Maximal → a.I = univ

/-- The actual dB4 event gives complete maximal branches using its global atom
traces. This uses the shared simple-infinite carrier from Labeling. -/
theorem allComplete_of_WNE (w : Path) (hw : w ∈ AtomBranches.WNE) : AllComplete w := by
  obtain ⟨hS, labels, hlabels⟩ := hw
  refine ⟨hS, fun a ha => eq_univ_of_forall fun r => ?_⟩
  have hsimple : AllSimple w := fun t => (hS t).1
  obtain ⟨q, hq⟩ := a.nonempty
  let z := a.pos ⟨q,hq⟩
  have hmass : 1 ≤ (w q).toMeasure {z} := a.present ⟨q,hq⟩
  have hpos : z ∈ range (fun i => labels i q) :=
    (hlabels q).2.symm ▸ (zero_lt_one.trans_le hmass)
  obtain ⟨i, hi⟩ := hpos
  have htrace (t : ℝ≥0) : (w t).toMeasure {labels i t} = 1 := by
    have ht : labels i t ∈ {v | 0 < (w t).toMeasure {v}} :=
      (hlabels t).2 ▸ ⟨i,rfl⟩
    change 0 < (w t).toMeasure {labels i t} at ht
    have hm : 1 ≤ (w t).toMeasure {labels i t} := by
      rw [← mult_cast] at ht ⊢
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast (ne_of_gt ht)))
    exact singleton_eq_one w hsimple hm
  obtain ⟨b, htr, hend⟩ := exists_isTrace (labels i) hi (w := w) (t := r)
    (fun t _ => htrace t)
  have hF := a.extends_maximalBranch hsimple (q := q) (z := z) ⟨hq,rfl⟩ hmass
  apply ha _ hF
  change «continue?» w q r z ≠ none
  rw [continue_eq_some_iff.mpr ⟨b,htr,hend⟩]
  simp

open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.UnmarkedCore (mu)

def B4Input : Prop :=
  ginForm.cap simpleInfiniteᶜ = 0 ∧ ∀ᵐ w ∂(mu.bind P), AllComplete w

theorem b4Input_of_ae_WNE
    (h : ∀ᵐ w ∂(mu.bind P), w ∈ AtomBranches.WNE) : B4Input :=
  ⟨NonCollisionCap.cap_compl_Ssi, h.mono allComplete_of_WNE⟩

theorem b4Input_of_WNE_eq_one
    (h : (mu.bind P) AtomBranches.WNE = 1) : B4Input := by
  let : IsProbabilityMeasure (mu.bind P) := inferInstance
  exact b4Input_of_ae_WNE ((AtomBranches.measure_WNE_eq_one_iff_ae _).mp h)

/-- Adapter at the exact dB4 node's conjunction of capacity and mass one. -/
theorem b4Input_of_frozen_B4
    (h : ginForm.cap simpleInfiniteᶜ = 0 ∧ (mu.bind P) AtomBranches.WNE = 1) :
    B4Input :=
  b4Input_of_WNE_eq_one h.2

end Ginibre.Dyn.IncidenceBranches
