import Ginibre.Conf.Polish
import Ginibre.Dyn.Labeling
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Deterministic continuation of atoms on continuous vague configuration paths. -/

noncomputable section

namespace Ginibre.Dyn.AtomBranches

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open Ginibre.ConfSpace
open Ginibre.ConfSpace.Campbell (mult mult_cast singleton_count)
open GinibreLimit.Simple (simple)

abbrev Path := C(ℝ≥0, Conf)
abbrev AtomPath := C(ℝ≥0, ℂ)

/-- The simple infinite carrier of DB4. -/
abbrev Ssi : Set Conf := Labeling.simpleInfinite

/-- The frozen path event, with no prescribed initial ordering. -/
def WNE : Set Path := {w | (∀ t, w t ∈ Ssi) ∧
  ∃ a : ℕ → AtomPath, ∀ t : ℝ≥0,
    Function.Injective (fun j => a j t) ∧
    Set.range (fun j => a j t) = {z | 0 < (w t).toMeasure {z}}}

/-- Closed joint superlevels of singleton counts, including multiplicities. -/
theorem isClosed_singleton_ge (k : ℕ) :
    IsClosed {p : Conf × ℂ | (k : ℝ≥0∞) ≤ p.1.toMeasure {p.2}} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨ξ, z⟩ hz
  have hz' : ξ.toMeasure {z} < (k : ℝ≥0∞) := lt_of_not_ge hz
  obtain ⟨a, ha, hξ⟩ := exists_outer ξ z 0
  rw [Metric.closedBall_zero] at hξ
  have hlt := hξ.trans_lt hz'
  obtain ⟨U, hUsub, hUopen, hUm⟩ :=
    (Metric.closedBall z a).exists_isOpen_lt_of_lt (μ := ξ.toMeasure) _ hlt
  obtain ⟨f, hf1, hf0, hfI⟩ :=
    exists_cc_between (isCompact_closedBall z a) hUopen hUsub
  have hfξ := stat_le_measure ξ hUopen.measurableSet hfI hf0
    (hUm.trans_le le_top).ne
  have hfξ' : ξ.stat f < (k : ℝ) := by
    refine hfξ.trans_lt ?_
    exact_mod_cast ENNReal.toReal_strict_mono (ENNReal.natCast_ne_top k) hUm
  have h1 : {η : Conf | η.stat f < (k : ℝ)} ∈ 𝓝 ξ :=
    ((isOpen_Iio.preimage (continuous_stat f)).mem_nhds hfξ')
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod h1 (Metric.ball_mem_nhds z ha)) ?_
  rintro ⟨η, x⟩ ⟨hη, hx⟩ he
  have hc := measure_le_stat η (isCompact_singleton (x := x)) hfI
    (fun y hy => hf1 (show y ∈ Metric.closedBall z a from by
      rw [Set.mem_singleton_iff.mp hy]; exact Metric.ball_subset_closedBall hx))
  have hle : (k : ℝ) ≤ (η.toMeasure {x}).toReal := by
    exact_mod_cast ENNReal.toReal_mono
      (η.lt_top_of_bounded Bornology.isBounded_singleton).ne he
  exact (not_lt_of_ge (hle.trans hc)) hη

private theorem isOpen_compact_count_lt {K : Set ℂ} (hK : IsCompact K) (k : ℕ) :
    IsOpen {ξ : Conf | ξ.toMeasure K < (k : ℝ≥0∞)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro ξ hξ
  obtain ⟨U, hKU, hUopen, hUm⟩ := K.exists_isOpen_lt_of_lt (μ := ξ.toMeasure) _ hξ
  obtain ⟨f, hf1, hf0, hfI⟩ := exists_cc_between hK hUopen hKU
  have hξ' : ξ.stat f < (k : ℝ) := by
    refine (stat_le_measure ξ hUopen.measurableSet hfI hf0
      (hUm.trans_le le_top).ne).trans_lt ?_
    exact_mod_cast ENNReal.toReal_strict_mono (ENNReal.natCast_ne_top k) hUm
  filter_upwards [(isOpen_Iio.preimage (continuous_stat f)).mem_nhds hξ'] with η hη
  by_contra! hn
  have hc := measure_le_stat η hK hfI hf1
  have hle : (k : ℝ) ≤ (η.toMeasure K).toReal := by
    exact_mod_cast ENNReal.toReal_mono hK.measure_lt_top.ne hn
  exact (not_lt_of_ge (hle.trans hc)) hη

private theorem count_lt_two_of_le_one {x : ℝ≥0∞} (h : x ≤ 1) : x < 2 :=
  h.trans_lt (by norm_num)

private theorem one_le_of_pos {ξ : Conf} {z : ℂ} (h : 0 < ξ.toMeasure {z}) :
    1 ≤ ξ.toMeasure {z} := by
  obtain ⟨k, hk⟩ := singleton_count ξ z
  rw [hk] at h ⊢
  exact_mod_cast (show 1 ≤ k by exact_mod_cast h)

private theorem simple_le_one {ξ : Conf} (h : simple ξ) (z : ℂ) :
    ξ.toMeasure {z} ≤ 1 := by
  rw [← mult_cast]
  exact_mod_cast h z

/-- An occupied simple atom has a locally unique continuation. The smaller
disk contains the atom, while the larger closed disk has count less than two. -/
theorem exists_isolating_chart {ξ : Conf} {z : ℂ} (hz : ξ.toMeasure {z} = 1) :
    ∃ r > 0, ∃ U : Set Conf, IsOpen U ∧ ξ ∈ U ∧
      ∀ η ∈ U, ∃! x : ℂ, x ∈ Metric.closedBall z r ∧ 1 ≤ η.toMeasure {x} := by
  obtain ⟨r, hr, hξ⟩ := exists_outer ξ z 0
  rw [Metric.closedBall_zero, hz] at hξ
  let U : Set Conf :=
    {η | 0 < η.toMeasure (Metric.ball z r)} ∩
      {η | η.toMeasure (Metric.closedBall z r) < (2 : ℕ)}
  have hU : IsOpen U :=
    ((lowerSemicontinuous_count_open Metric.isOpen_ball).isOpen_preimage 0).inter
      (isOpen_compact_count_lt (isCompact_closedBall z r) 2)
  refine ⟨r, hr, U, hU, ⟨?_, by simpa using count_lt_two_of_le_one hξ⟩, ?_⟩
  · exact (show 0 < ξ.toMeasure {z} by simp [hz]).trans_le
      (measure_mono (singleton_subset_iff.2 (Metric.mem_ball_self hr)))
  intro η hη
  obtain ⟨x, hxb, hx⟩ := Measure.nonempty_inter_support_of_pos hη.1
  refine ⟨x, ⟨Metric.ball_subset_closedBall hxb,
    CompactCaps.one_le_singleton_of_mem_support η hx⟩, ?_⟩
  intro y hy
  by_contra hne
  have hd : Disjoint ({x} : Set ℂ) {y} := Set.disjoint_singleton.2 (Ne.symm hne)
  have hm := measure_mono (union_subset (singleton_subset_iff.2
    (Metric.ball_subset_closedBall hxb)) (singleton_subset_iff.2 hy.1)) (μ := η.toMeasure)
  rw [measure_union hd (measurableSet_singleton _)] at hm
  have ht := (add_le_add (CompactCaps.one_le_singleton_of_mem_support η hx) hy.2).trans hm
  exact (not_lt_of_ge ht) (by convert hη.2 using 1; norm_num)

private theorem traces_eq_locally {X : Type*} [TopologicalSpace X] {w : X → Conf}
    {a b : X → ℂ} {I : Set X} {x : X} (hx : x ∈ I) (he : a x = b x)
    (hw : ContinuousWithinAt w I x) (ha : ContinuousWithinAt a I x)
    (hb : ContinuousWithinAt b I x)
    (h1 : ∀ q ∈ I, (w q).toMeasure {a q} = 1)
    (h2 : ∀ q ∈ I, (w q).toMeasure {b q} = 1) :
    ∀ᶠ q in 𝓝[I] x, a q = b q := by
  obtain ⟨r, hr, U, hU, hwU, huniq⟩ := exists_isolating_chart (h1 x hx)
  have hU' := hw (hU.mem_nhds hwU)
  have hA := ha (Metric.ball_mem_nhds (a x) hr)
  have hB := hb (show Metric.ball (a x) r ∈ 𝓝 (b x) by rw [← he]; exact Metric.ball_mem_nhds _ hr)
  filter_upwards [hU', hA, hB, self_mem_nhdsWithin] with q hqu hqa hqb hq
  obtain ⟨z, _, hz⟩ := huniq (w q) hqu
  exact (hz (a q) ⟨Metric.ball_subset_closedBall hqa, (h1 q hq).ge⟩).trans
    (hz (b q) ⟨Metric.ball_subset_closedBall hqb, (h2 q hq).ge⟩).symm

/-- Two continuous atom traces agree throughout a connected time segment if
they agree at one point and the traced atoms each have multiplicity one. -/
theorem trace_eqOn {X : Type*} [TopologicalSpace X] {w : X → Conf}
    {a b : X → ℂ} {I : Set X} {x : X} (hI : IsPreconnected I) (hx : x ∈ I)
    (he : a x = b x) (hw : ContinuousOn w I) (ha : ContinuousOn a I)
    (hb : ContinuousOn b I) (h1 : ∀ q ∈ I, (w q).toMeasure {a q} = 1)
    (h2 : ∀ q ∈ I, (w q).toMeasure {b q} = 1) : EqOn a b I := by
  let S : Set I := {q | a q = b q}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h := traces_eq_locally q.property hq (hw q q.property) (ha q q.property)
      (hb q q.property) h1 h2
    have ht : Tendsto (Subtype.val : I → X) (𝓝 q) (𝓝[I] (q : X)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, Eventually.of_forall Subtype.property⟩
    exact ht h
  have hclosed : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp ha)
      (continuousOn_iff_continuous_domRestrict.mp hb)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  have huniv : S = univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
    (fun h => by
      have hm : (⟨x,hx⟩ : I) ∈ S := he
      rw [h] at hm
      exact hm)
  intro y hy
  have : (⟨y,hy⟩ : I) ∈ S := huniv ▸ mem_univ _
  exact this


private theorem isOpen_forall_compact {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) {V : Set (X × T)} (hV : IsOpen V) :
    IsOpen {x : X | ∀ t ∈ K, (x,t) ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, O, hU, _, hxU, hKO, hUO⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hK hV (fun p hp => by
      rcases p with ⟨y,t⟩
      rcases hp with ⟨h,hk⟩
      obtain rfl : y = x := Set.mem_singleton_iff.mp h
      exact hx t hk)
  exact Filter.mem_of_superset (hU.mem_nhds (hxU (mem_singleton x)))
    fun y hy t ht => hUO ⟨hy, hKO ht⟩

private theorem isGδ_forall_time {X : Type*} [TopologicalSpace X]
    {V : Set (X × ℝ≥0)} (hV : IsGδ V) : IsGδ {x : X | ∀ t, (x,t) ∈ V} := by
  obtain ⟨U, hU, h⟩ := hV.eq_iInter_nat
  rw [h]
  have heq : {x : X | ∀ t : ℝ≥0, (x,t) ∈ ⋂ i, U i} =
      ⋂ i : ℕ, ⋂ n : ℕ, {x : X | ∀ t ∈ Icc 0 (n : ℝ≥0), (x,t) ∈ U i} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_Icc]
    exact ⟨fun hx i n t _ => hx t i, fun hx t i => by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact hx i n t ⟨zero_le, hn⟩⟩
  rw [heq]
  exact IsGδ.iInter fun i =>
    IsGδ.iInter_of_isOpen fun n => isOpen_forall_compact isCompact_Icc (hU i)

private def clamp (s t q : ℝ≥0) : ℝ≥0 := max (min s t) (min (max s t) q)

private theorem continuous_clamp {X : Type*} [TopologicalSpace X]
    {s t q : X → ℝ≥0} (hs : Continuous s) (ht : Continuous t) (hq : Continuous q) :
    Continuous (fun x => clamp (s x) (t x) (q x)) :=
  (hs.min ht).max ((hs.max ht).min hq)

private theorem clamp_mem (s t q : ℝ≥0) : clamp s t q ∈ uIcc s t := by
  exact ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩

private theorem clamp_eq {s t q : ℝ≥0} (h : q ∈ uIcc s t) : clamp s t q = q := by
  exact (congrArg (max (min s t)) (min_eq_right h.2)).trans (max_eq_right h.1)

private def clampMap (s t : ℝ≥0) : C(ℝ≥0, ℝ≥0) :=
  ⟨clamp s t, continuous_clamp continuous_const continuous_const continuous_id⟩

abbrev EndpointInput := Path × ℝ≥0 × ℝ≥0 × ℂ

/-- The unique normalized trace, when it exists, on the closed segment between
the two times. The trace is made constant outside that segment. -/
def IsTrace (w : Path) (s t : ℝ≥0) (z : ℂ) (a : AtomPath) : Prop :=
  a s = z ∧ (∀ q, a q = a (clamp s t q)) ∧
    ∀ q ∈ uIcc s t, (w q).toMeasure {a q} = 1

/-- A continuous trace on the closed segment yields the normalized trace. -/
theorem exists_isTrace {w : Path} {s t : ℝ≥0} {z : ℂ} (a : AtomPath) (h : a s = z)
    (ha : ∀ q ∈ uIcc s t, (w q).toMeasure {a q} = 1) :
    ∃ b : AtomPath, IsTrace w s t z b ∧ b t = a t := by
  let b := a.comp (clampMap s t)
  have heq (q : ℝ≥0) (hq : q ∈ uIcc s t) : b q = a q := by
    change a (clamp s t q) = a q
    rw [clamp_eq hq]
  exact ⟨b, ⟨(heq s left_mem_uIcc).trans h,
    fun q => (heq (clamp s t q) (clamp_mem s t q)).symm, fun q hq => (heq q hq) ▸ ha q hq⟩,
    heq t right_mem_uIcc⟩

/-- Pathwise uniqueness on a closed segment. -/
theorem IsTrace.unique {w : Path} {s t : ℝ≥0} {z : ℂ} {a b : AtomPath}
    (ha : IsTrace w s t z a) (hb : IsTrace w s t z b) : a = b := by
  have he := trace_eqOn isPreconnected_uIcc left_mem_uIcc (ha.1.trans hb.1.symm)
    w.continuous.continuousOn a.continuous.continuousOn b.continuous.continuousOn ha.2.2 hb.2.2
  ext q
  exact (ha.2.1 q).trans ((he (clamp_mem s t q)).trans (hb.2.1 q).symm)

private def traceSet : Set (EndpointInput × AtomPath) :=
  {p | IsTrace p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2}

private theorem isGδ_exact_atom :
    IsGδ {p : Conf × ℂ | p.1.toMeasure {p.2} = 1} := by
  have he : {p : Conf × ℂ | p.1.toMeasure {p.2} = 1} =
      {p | (1 : ℝ≥0∞) ≤ p.1.toMeasure {p.2}} ∩
        {p | (2 : ℝ≥0∞) ≤ p.1.toMeasure {p.2}}ᶜ := by
    ext ⟨ξ,z⟩
    obtain ⟨n, hn⟩ := singleton_count ξ z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, hn]
    norm_cast
    omega
  rw [he]
  have h1 := isClosed_singleton_ge 1
  have h2 := isClosed_singleton_ge 2
  exact (by simpa using h1.isGδ : IsGδ {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}}).inter
    (by simpa using h2.isOpen_compl.isGδ)

private theorem measurableSet_traceSet : MeasurableSet traceSet := by
  let g (x : (EndpointInput × AtomPath) × ℝ≥0) :=
    clamp x.1.1.2.1 x.1.1.2.2.1 x.2
  have hg : Continuous g := continuous_clamp (by fun_prop) (by fun_prop) continuous_snd
  have hinit : IsClosed {p : EndpointInput × AtomPath | p.2 p.1.2.1 = p.1.2.2.2} := by
    apply isClosed_eq <;> fun_prop
  have hclamp : IsGδ {p : EndpointInput × AtomPath |
      ∀ q : ℝ≥0, p.2 q = p.2 (clamp p.1.2.1 p.1.2.2.1 q)} := by
    refine isGδ_forall_time (V := {x : (EndpointInput × AtomPath) × ℝ≥0 | x.1.2 x.2 = x.1.2 (g x)}) ?_
    exact (isClosed_eq (f := fun x : (EndpointInput × AtomPath) × ℝ≥0 => x.1.2 x.2)
      (g := fun x => x.1.2 (g x)) (by fun_prop) (by fun_prop)).isGδ
  have hatom : IsGδ {p : EndpointInput × AtomPath | ∀ q : ℝ≥0,
      (p.1.1 (clamp p.1.2.1 p.1.2.2.1 q)).toMeasure
        {p.2 (clamp p.1.2.1 p.1.2.2.1 q)} = 1} := by
    refine isGδ_forall_time (V := {x : (EndpointInput × AtomPath) × ℝ≥0 | (x.1.1.1 (g x)).toMeasure {x.1.2 (g x)} = 1}) ?_
    exact isGδ_exact_atom.preimage (f := fun x :
      (EndpointInput × AtomPath) × ℝ≥0 => (x.1.1.1 (g x), x.1.2 (g x))) (by fun_prop)
  have h := hinit.measurableSet.inter (hclamp.measurableSet.inter hatom.measurableSet)
  convert h using 1
  ext p
  simp only [traceSet, mem_ofPred_eq, mem_inter_iff, IsTrace]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h q => h _ (clamp_mem _ _ _), fun h q hq => by simpa only [clamp_eq hq] using h q⟩

private theorem traceSet_fst_injOn : InjOn Prod.fst traceSet := by
  rintro ⟨p,a⟩ ha ⟨q,b⟩ hb (rfl : p = q)
  exact Prod.ext rfl (IsTrace.unique ha hb)

private instance : PolishSpace AtomPath where

private instance : IsCompletelyMetrizableSpace Path := by
  let := upgradeIsCompletelyMetrizable Conf
  infer_instance

private instance : PolishSpace Path where

/-- The partial endpoint of a trace on the closed segment, in either direction. -/
def «continue?» (w : Path) (s t : ℝ≥0) (z : ℂ) : Option ℂ := by
  classical
  exact if h : ∃ a, IsTrace w s t z a then some (h.choose t) else none

theorem continue_eq_some_iff {w : Path} {s t : ℝ≥0} {z y : ℂ} :
    «continue?» w s t z = some y ↔ ∃ a, IsTrace w s t z a ∧ a t = y := by
  classical
  unfold «continue?»
  split
  · rename_i h
    constructor
    · intro he
      exact ⟨h.choose, h.choose_spec, Option.some.inj he⟩
    · rintro ⟨a,ha,hy⟩
      rw [IsTrace.unique h.choose_spec ha, hy]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨a,ha,_⟩
    exact h ⟨a,ha⟩

/-- Successful preimages of Borel sets are Borel, jointly in the path, both
times and the initial point. -/
theorem measurableSet_continue_some {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet {p : EndpointInput | ∃ y ∈ B, «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 = some y} := by
  let S : Set (EndpointInput × AtomPath) :=
    traceSet ∩ {p | p.2 p.1.2.2.1 ∈ B}
  have hS : MeasurableSet S := measurableSet_traceSet.inter (hB.preimage (by fun_prop))
  have hs := hS.image_of_measurable_injOn measurable_fst (traceSet_fst_injOn.mono inter_subset_left)
  convert hs using 1
  ext p
  simp only [S, mem_ofPred_eq, mem_image, mem_inter_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,ha,ht⟩ := continue_eq_some_iff.mp he
    exact ⟨(p,a), ⟨ha, ht ▸ hy⟩, rfl⟩
  · rintro ⟨⟨q,a⟩,⟨h,hB'⟩,(rfl : q = p)⟩
    exact ⟨a q.2.2.1, hB', continue_eq_some_iff.mpr ⟨a,h,rfl⟩⟩

/-- The failure set of the partial endpoint is Borel in the same variables. -/
theorem measurableSet_continue_none :
    MeasurableSet {p : EndpointInput | «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 = none} := by
  convert (measurableSet_continue_some (B := univ) MeasurableSet.univ).compl using 1
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, mem_univ, true_and]
  cases «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp


/-- Zero-length continuation checks the atom at the endpoint itself. -/
theorem continue_self_eq_some_iff {w : Path} {t : ℝ≥0} {z y : ℂ} :
    «continue?» w t t z = some y ↔ (w t).toMeasure {z} = 1 ∧ z = y := by
  rw [continue_eq_some_iff]
  constructor
  · rintro ⟨a,ha,hy⟩
    exact ⟨ha.1 ▸ ha.2.2 t left_mem_uIcc, ha.1.symm.trans hy⟩
  · rintro ⟨h,rfl⟩
    exact exists_isTrace (ContinuousMap.const _ z) rfl
      (fun q hq => by
        have he : q = t := by simpa using hq
        subst q
        exact h)

/-- Reversing the direction on the same closed segment reverses continuation. -/
theorem continue_swap {w : Path} {s t : ℝ≥0} {z y : ℂ} :
    «continue?» w s t z = some y ↔ «continue?» w t s y = some z := by
  have swap {s t : ℝ≥0} {z y : ℂ} :
      (∃ a, IsTrace w s t z a ∧ a t = y) → ∃ a, IsTrace w t s y a ∧ a s = z := by
    rintro ⟨a,ha,hy⟩
    refine ⟨a, ?_, ha.1⟩
    unfold IsTrace
    rw [uIcc_comm t s]
    have he : ∀ q, clamp t s q = clamp s t q := by
      intro q
      simp [clamp, min_comm, max_comm t s]
    exact ⟨hy, fun q => (he q).symm ▸ ha.2.1 q, ha.2.2⟩
  simp only [continue_eq_some_iff]
  exact ⟨swap, swap⟩

/-- Composition along a forward segment, including failures. -/
theorem continue_bind {w : Path} {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (z : ℂ) :
    («continue?» w s t z).bind (fun y => «continue?» w t u y) = «continue?» w s u z := by
  have hh (y : ℂ) : («continue?» w s t z).bind (fun x => «continue?» w t u x) = some y ↔
      «continue?» w s u z = some y := by
    rw [Option.bind_eq_some_iff, continue_eq_some_iff]
    simp only [continue_eq_some_iff]
    constructor
    · rintro ⟨x,⟨a,ha,hax⟩,⟨b,hb,hby⟩⟩
      have hmatch : a t = b t := hax.trans hb.1.symm
      let c : AtomPath := ⟨fun q => if q ≤ t then a q else b q,
        a.continuous.if_le b.continuous continuous_id continuous_const (fun q hq => hq ▸ hmatch)⟩
      have hcs : c s = z := by simpa [c, hst] using ha.1
      have hcu : c u = y := by
        have heq : c u = b u := by
          by_cases h : u ≤ t
          · obtain rfl : u = t := le_antisymm h htu
            simpa [c] using hmatch
          · simp [c, h]
        exact heq.trans hby
      obtain ⟨d,hd,hdu⟩ := exists_isTrace c hcs (w := w) (t := u) fun q hq => by
        rw [uIcc_of_le (hst.trans htu)] at hq
        by_cases h : q ≤ t
        · simpa [c, h] using ha.2.2 q (by rw [uIcc_of_le hst]; exact ⟨hq.1,h⟩)
        · simpa [c, h] using hb.2.2 q (by simpa [uIcc_of_le htu] using ⟨(le_of_not_ge h), hq.2⟩)
      exact ⟨d,hd,hdu.trans hcu⟩
    · rintro ⟨a,ha,hy⟩
      obtain ⟨b,hb,hbt⟩ := exists_isTrace a ha.1 (w := w) (t := t) (fun q hq =>
        ha.2.2 q (by rw [uIcc_of_le hst] at hq; rw [uIcc_of_le (hst.trans htu)]
                     exact ⟨hq.1, hq.2.trans htu⟩))
      obtain ⟨c,hc,hcu⟩ := exists_isTrace a (s := t) (w := w) (t := u) rfl (fun q hq =>
        ha.2.2 q (by rw [uIcc_of_le htu] at hq; rw [uIcc_of_le (hst.trans htu)]
                     exact ⟨hst.trans hq.1, hq.2⟩))
      exact ⟨a t, ⟨b,hb,hbt⟩, ⟨c,hc,hcu.trans hy⟩⟩
  generalize hA : («continue?» w s t z).bind (fun y => «continue?» w t u y) = A at *
  generalize hB : «continue?» w s u z = B at *
  cases A with
  | none =>
      cases B with
      | none => rfl
      | some y =>
        have hbad : (none : Option ℂ) = some y := (hh y).mpr rfl
        cases hbad
  | some y => exact ((hh y).mp rfl).symm

/-- Reversal on `[0,T]`, extended constantly after `T`. -/
def revPath (T : ℝ≥0) (w : Path) : Path :=
  ⟨fun q => w (T - q), w.continuous.comp (continuous_sub_left T)⟩

private theorem tsub_mem_uIcc {s t T q : ℝ≥0} (h : q ∈ uIcc (T - s) (T - t))
    (hs : s ≤ T) (ht : t ≤ T) : T - q ∈ uIcc s t := by
  rcases le_total s t with hst | hts
  · rw [uIcc_comm, uIcc_of_le (tsub_le_tsub_left hst _)] at h
    rw [uIcc_of_le hst]
    exact ⟨by simpa [tsub_tsub_cancel_of_le hs] using tsub_le_tsub_left h.2 T,
      by simpa [tsub_tsub_cancel_of_le ht] using tsub_le_tsub_left h.1 T⟩
  · rw [uIcc_of_le (tsub_le_tsub_left hts _)] at h
    rw [uIcc_comm, uIcc_of_le hts]
    exact ⟨by simpa [tsub_tsub_cancel_of_le ht] using tsub_le_tsub_left h.2 T,
      by simpa [tsub_tsub_cancel_of_le hs] using tsub_le_tsub_left h.1 T⟩

/-- Transport of the partial endpoint under time reversal. -/
theorem continue_rev {w : Path} {T s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (z : ℂ) :
    «continue?» (revPath T w) (T - s) (T - t) z = «continue?» w s t z := by
  have forward {v : Path} {p q : ℝ≥0} (hp : p ≤ T) (hq : q ≤ T) {y : ℂ}
      (h : «continue?» v p q z = some y) :
      «continue?» (revPath T v) (T-p) (T-q) z = some y := by
    obtain ⟨a,ha,hay⟩ := continue_eq_some_iff.mp h
    let b : AtomPath := ⟨fun r => a (T-r), a.continuous.comp (continuous_sub_left T)⟩
    obtain ⟨b',hb',he⟩ := exists_isTrace b
      (show b (T-p) = z from by simpa [b, tsub_tsub_cancel_of_le hp] using ha.1)
      (w := revPath T v) (t := T-q) (fun r hr => ha.2.2 _ (tsub_mem_uIcc hr hp hq))
    exact continue_eq_some_iff.mpr ⟨b',hb',he.trans
      (show b (T-q) = y from by simpa [b, tsub_tsub_cancel_of_le hq] using hay)⟩
  have back {y : ℂ} (h : «continue?» (revPath T w) (T-s) (T-t) z = some y) :
      «continue?» w s t z = some y := by
    have h' := forward (tsub_le_self : T-s ≤ T) (tsub_le_self : T-t ≤ T) h
    rw [tsub_tsub_cancel_of_le hs, tsub_tsub_cancel_of_le ht] at h'
    obtain ⟨a,ha,hay⟩ := continue_eq_some_iff.mp h'
    have he (r : ℝ≥0) (hr : r ∈ uIcc s t) : revPath T (revPath T w) r = w r := by
      have hrT : r ≤ T := hr.2.trans (max_le hs ht)
      change w (T-(T-r)) = w r
      rw [tsub_tsub_cancel_of_le hrT]
    exact continue_eq_some_iff.mpr ⟨a, ⟨ha.1,ha.2.1,fun r hr => he r hr ▸ ha.2.2 r hr⟩,hay⟩
  cases h : «continue?» w s t z with
  | none =>
    cases h' : «continue?» (revPath T w) (T-s) (T-t) z with
    | none => rfl
    | some y =>
      have hbad : (none : Option ℂ) = some y := h.symm.trans (back h')
      cases hbad
  | some y => exact forward hs ht h

/-- A finite endpoint at zero cannot be filled in if the atom escapes along
the branch as time decreases to zero. The endpoint test is on the closed segment. -/
theorem continue_to_zero_eq_none_of_escape {w : Path} {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ≥0 → ℂ} (ha : ContinuousOn a (Ioc 0 t))
    (hatom : ∀ q ∈ Ioc 0 t, (w q).toMeasure {a q} = 1)
    (hescape : Tendsto (fun q => ‖a q‖) (𝓝[Ioc 0 t] (0 : ℝ≥0)) atTop) :
    «continue?» w t 0 (a t) = none := by
  cases h : «continue?» w t 0 (a t) with
  | none => rfl
  | some y =>
    obtain ⟨b,hb,_⟩ := continue_eq_some_iff.mp h
    have hc : EqOn a b (Ioc 0 t) :=
      trace_eqOn isPreconnected_Ioc ⟨ht,le_rfl⟩ hb.1.symm
      w.continuous.continuousOn ha b.continuous.continuousOn hatom
      (fun q hq => hb.2.2 q (by simpa [uIcc_comm t 0, uIcc_of_le (show 0 ≤ t from zero_le)] using
        (show q ∈ Icc 0 t from ⟨hq.1.le,hq.2⟩)))
    have hnear : (𝓝[Ioc 0 t] (0 : ℝ≥0)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rw [closure_Ioc ht.ne]
      exact ⟨le_rfl, ht.le⟩
    have hlim : Tendsto (fun q => ‖a q‖) (𝓝[Ioc 0 t] (0 : ℝ≥0)) (𝓝 ‖b 0‖) :=
      b.continuous.continuousWithinAt.norm.tendsto.congr'
        (Filter.mem_of_superset self_mem_nhdsWithin fun q hq => congrArg norm (hc hq).symm)
    obtain ⟨q,hbig,hsmall⟩ := (((tendsto_atTop.1 hescape) (‖b 0‖ + 1)).and
      (hlim (gt_mem_nhds (show ‖b 0‖ < ‖b 0‖ + 1 by linarith)))).exists
    exact False.elim (not_lt_of_ge hbig hsmall)


private theorem isClosed_exists_compact {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) {V : Set (X × T)} (hV : IsClosed V) :
    IsClosed {x : X | ∃ t ∈ K, (x,t) ∈ V} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpre : IsClosed ((fun p : X × K => (p.1, (p.2 : T))) ⁻¹' V) :=
    hV.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have himage := isClosedMap_fst_of_compactSpace _ hpre
  convert himage using 1
  ext x
  exact ⟨fun ⟨t,ht,h⟩ => ⟨(x,⟨t,ht⟩),h,rfl⟩,
    fun ⟨⟨y,t⟩,h,he⟩ => by
      change y = x at he
      subst y
      exact ⟨t,t.property,h⟩⟩

theorem isGδ_Ssi : IsGδ Ssi := by
  have hsimple : {ξ : Conf | simple ξ} =
      ⋂ n : ℕ, {ξ : Conf | ∃ z ∈ Metric.closedBall (0 : ℂ) n,
        (2 : ℝ≥0∞) ≤ ξ.toMeasure {z}}ᶜ := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists]
    constructor
    · intro h n z hz
      exact not_le_of_gt (count_lt_two_of_le_one (simple_le_one h z)) hz.2
    · intro h z
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      have hz : ξ.toMeasure {z} < 2 := lt_of_not_ge fun htwo =>
        h n z ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn, htwo⟩
      rw [← mult_cast] at hz
      have : mult ξ z < 2 := by exact_mod_cast hz
      omega
  have hinf : {ξ : Conf | ξ.toMeasure univ = ⊤} =
      ⋂ n : ℕ, {ξ : Conf | (n : ℝ≥0∞) < ξ.toMeasure univ} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n => h ▸ ENNReal.natCast_lt_top n, fun h => by
      by_contra hn
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hn
      exact lt_asymm (h n) hn⟩
  have he : Ssi = {ξ : Conf | simple ξ} ∩ {ξ : Conf | ξ.toMeasure univ = ⊤} := rfl
  rw [he, hsimple, hinf]
  refine (IsGδ.iInter_of_isOpen fun n => ?_).inter
    (IsGδ.iInter_of_isOpen fun n =>
      (lowerSemicontinuous_count_open isOpen_univ).isOpen_preimage n)
  have h := isClosed_exists_compact (isCompact_closedBall (0 : ℂ) n) (isClosed_singleton_ge 2)
  exact h.isOpen_compl

theorem measurableSet_stays_Ssi : MeasurableSet {w : Path | ∀ t, w t ∈ Ssi} :=
  (isGδ_forall_time (V := {x : Path × ℝ≥0 | x.1 x.2 ∈ Ssi})
    (isGδ_Ssi.preimage (by fun_prop))).measurableSet

private abbrev LabelPaths := ℕ → AtomPath
private abbrev BasisSet := ↥(countableBasis ℂ)

private def compactPatch (B : BasisSet) (n : ℕ) : Set ℂ :=
  closure (B : Set ℂ) ∩ Metric.closedBall 0 n

private theorem compactPatch_compact (B : BasisSet) (n : ℕ) :
    IsCompact (compactPatch B n) :=
  (isCompact_closedBall _ _).inter_left isClosed_closure

private theorem exists_compactPatch {z : ℂ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) :
    ∃ (B : BasisSet) (n : ℕ), z ∈ compactPatch B n ∧ compactPatch B n ⊆ U := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz)
  obtain ⟨B,hB,hzB,hBr⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (Metric.mem_ball_self (half_pos hr) : z ∈ Metric.ball z (r/2)) Metric.isOpen_ball
  obtain ⟨n,hn⟩ := exists_nat_ge ‖z‖
  have hcl : closure B ⊆ Metric.closedBall z (r/2) :=
    closure_minimal (hBr.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  exact ⟨⟨B,hB⟩,n,⟨subset_closure hzB, by simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩,
    (inter_subset_left.trans hcl).trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU)⟩

private def missingIn (O : BasisSet) (B : BasisSet) (n : ℕ)
    (p : (Path × LabelPaths) × ℝ≥0) : Prop :=
  compactPatch B n ⊆ (O : Set ℂ) ∧
  1 ≤ (p.1.1 p.2).toMeasure (compactPatch B n) ∧
  ∀ i, p.1.2 i p.2 ∉ (O : Set ℂ)

private theorem isClosed_missingIn (O B : BasisSet) (n : ℕ) :
    IsClosed {p : (Path × LabelPaths) × ℝ≥0 | missingIn O B n p} := by
  have h1 : IsClosed {ξ : Conf | 1 ≤ ξ.toMeasure (compactPatch B n)} := by
    convert (isOpen_compact_count_lt (compactPatch_compact B n) 1).isClosed_compl using 1
    ext ξ
    simp
  have h2 : IsClosed (⋂ i : ℕ,
      {p : (Path × LabelPaths) × ℝ≥0 | p.1.2 i p.2 ∉ (O : Set ℂ)}) :=
    isClosed_iInter fun _ => (isOpen_of_mem_countableBasis O.property).isClosed_compl.preimage
      (by fun_prop)
  have h3 : IsClosed {p : (Path × LabelPaths) × ℝ≥0 |
      compactPatch B n ⊆ (O : Set ℂ)} := isClosed_const
  have h := h3.inter ((h1.preimage (by fun_prop : Continuous
    (fun p : (Path × LabelPaths) × ℝ≥0 => p.1.1 p.2))).inter h2)
  convert h using 1
  ext p
  simp [missingIn]

private def missed : Set (Path × LabelPaths) :=
  ⋃ O : BasisSet, ⋃ B : BasisSet, ⋃ n : ℕ, ⋃ m : ℕ,
    {p | ∃ t ∈ Icc 0 (m : ℝ≥0), missingIn O B n (p,t)}

private theorem measurableSet_missed : MeasurableSet missed := by
  let : Countable BasisSet := (countable_countableBasis ℂ).to_subtype
  exact MeasurableSet.iUnion fun O => MeasurableSet.iUnion fun B =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (isClosed_exists_compact isCompact_Icc (isClosed_missingIn O B n)).measurableSet

private theorem missed_iff {w : Path} {a : LabelPaths}
    (hs : ∀ t, w t ∈ Ssi) (ha : ∀ i t, (w t).toMeasure {a i t} = 1) :
    (w,a) ∈ missed ↔ ∃ t z, 0 < (w t).toMeasure {z} ∧ z ∉ range (fun i => a i t) := by
  constructor
  · simp only [missed, mem_iUnion, mem_ofPred_eq]
    rintro ⟨O,B,n,_,t,_,hK,hpos,hmiss⟩
    obtain ⟨z,hzK,hz⟩ := Measure.nonempty_inter_support_of_pos (zero_lt_one.trans_le hpos)
    refine ⟨t,z,zero_lt_one.trans_le (CompactCaps.one_le_singleton_of_mem_support _ hz),?_⟩
    rintro ⟨i,hi⟩
    apply hmiss i
    change a i t ∈ (O : Set ℂ)
    change a i t = z at hi
    rw [hi]
    exact hK hzK
  · rintro ⟨t,z,hz,hmiss⟩
    have hz1 := le_antisymm (simple_le_one (hs t).1 z) (one_le_of_pos hz)
    obtain ⟨r,hr,U,_,htU,huniq⟩ := exists_isolating_chart hz1
    obtain ⟨O,hO,hzO,hOb⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
      (Metric.mem_ball_self hr : z ∈ Metric.ball z r) Metric.isOpen_ball
    obtain ⟨B,n,hzB,hBO⟩ := exists_compactPatch (isOpen_of_mem_countableBasis hO) hzO
    obtain ⟨m,hm⟩ := exists_nat_ge t
    refine mem_iUnion.2 ⟨⟨O,hO⟩,mem_iUnion.2 ⟨B,mem_iUnion.2 ⟨n,mem_iUnion.2
      ⟨m,t,⟨zero_le,hm⟩,hBO,(one_le_of_pos hz).trans (measure_mono (singleton_subset_iff.2 hzB)),?_⟩⟩⟩⟩
    intro i hi
    obtain ⟨v,_,hu⟩ := huniq (w t) htU
    have hEq := (hu (a i t) ⟨Metric.ball_subset_closedBall (hOb hi), (ha i t).ge⟩).trans
      (hu z ⟨Metric.mem_closedBall_self hr.le,hz1.ge⟩).symm
    exact hmiss ⟨i,hEq⟩

private def labeledEvent : Set (Path × LabelPaths) :=
  {p | (∀ t, p.1 t ∈ Ssi) ∧ (∀ i, p.2 i 0 = Labeling.labelAt i (p.1 0)) ∧
    ∀ t, Function.Injective (fun j => p.2 j t) ∧
      range (fun j => p.2 j t) = {z | 0 < (p.1 t).toMeasure {z}}}

private theorem measurableSet_labeledEvent : MeasurableSet labeledEvent := by
  have hs : MeasurableSet {p : Path × LabelPaths | ∀ t, p.1 t ∈ Ssi} :=
    measurableSet_stays_Ssi.preimage measurable_fst
  have hinit : MeasurableSet {p : Path × LabelPaths | ∀ i, p.2 i 0 = Labeling.labelAt i (p.1 0)} := by
    have he : {p : Path × LabelPaths | ∀ i, p.2 i 0 = Labeling.labelAt i (p.1 0)} =
        ⋂ i : ℕ, {p | p.2 i 0 = Labeling.labelAt i (p.1 0)} := by ext; simp
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      (by fun_prop) ((Labeling.measurable_labelAt i).comp (by fun_prop))
  have ha : MeasurableSet {p : Path × LabelPaths | ∀ i t, (p.1 t).toMeasure {p.2 i t} = 1} := by
    have he : {p : Path × LabelPaths | ∀ i t, (p.1 t).toMeasure {p.2 i t} = 1} =
        ⋂ i : ℕ, {p | ∀ t, (p.1 t).toMeasure {p.2 i t} = 1} := by ext; simp
    rw [he]
    exact MeasurableSet.iInter fun i => (isGδ_forall_time
      (V := {x : (Path × LabelPaths) × ℝ≥0 | (x.1.1 x.2).toMeasure {x.1.2 i x.2} = 1})
      (isGδ_exact_atom.preimage (f := fun x : (Path × LabelPaths) × ℝ≥0 =>
        (x.1.1 x.2, x.1.2 i x.2)) (by fun_prop))).measurableSet
  have hi : MeasurableSet {p : Path × LabelPaths | ∀ t, Function.Injective (fun j => p.2 j t)} := by
    have he : {p : Path × LabelPaths | ∀ t, Function.Injective (fun j => p.2 j t)} =
        ⋂ i : ℕ, ⋂ j : ℕ, {p | ∀ t, i = j ∨ p.2 i t ≠ p.2 j t} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
      exact ⟨fun h i j t => or_iff_not_imp_right.mpr (by simpa using h t (a₁ := i) (a₂ := j)),
        fun h t i j hij => (h i j t).resolve_right (by simpa using hij)⟩
    rw [he]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h, false_or]
      exact (isGδ_forall_time
        (V := {x : (Path × LabelPaths) × ℝ≥0 | x.1.2 i x.2 ≠ x.1.2 j x.2})
        ((isClosed_eq (f := fun x : (Path × LabelPaths) × ℝ≥0 => x.1.2 i x.2)
          (g := fun x => x.1.2 j x.2) (by fun_prop) (by fun_prop)).isOpen_compl.isGδ)).measurableSet
  have h := hs.inter (hinit.inter (hi.inter (ha.inter measurableSet_missed.compl)))
  convert h using 1
  ext ⟨w,a⟩
  simp only [labeledEvent, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hs,hin,hall⟩
    have hatom (i : ℕ) (t : ℝ≥0) : (w t).toMeasure {a i t} = 1 := by
      have hp : a i t ∈ range (fun j => a j t) := ⟨i,rfl⟩
      rw [(hall t).2] at hp
      exact le_antisymm (simple_le_one (hs t).1 _) (one_le_of_pos hp)
    exact ⟨hs,hin,fun t => (hall t).1,hatom,fun hm => by
      obtain ⟨t,z,hz,hn⟩ := (missed_iff hs hatom).mp hm
      apply hn
      rwa [(hall t).2]⟩
  · rintro ⟨hs,hin,hi,ha,hn⟩
    refine ⟨hs,hin,fun t => ⟨hi t,?_⟩⟩
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact zero_lt_one.trans_le (ha i t).ge
    · intro hz
      by_contra hnot
      exact hn ((missed_iff hs ha).mpr ⟨t,z,hz,hnot⟩)

private theorem labeledEvent_fst_injOn : InjOn Prod.fst labeledEvent := by
  rintro ⟨w,a⟩ ha ⟨v,b⟩ hb (rfl : w = v)
  refine Prod.ext (show w = w from rfl) ?_
  funext i
  ext t
  have hatom (f : LabelPaths) (hf : (w,f) ∈ labeledEvent) (t : ℝ≥0) :
      (w t).toMeasure {f i t} = 1 := by
    have hp : f i t ∈ range (fun j => f j t) := ⟨i,rfl⟩
    rw [(hf.2.2 t).2] at hp
    exact le_antisymm (simple_le_one (hf.1 t).1 _) (one_le_of_pos hp)
  have ee : a i 0 = b i 0 := (ha.2.1 i).trans (hb.2.1 i).symm
  exact trace_eqOn isPreconnected_univ (mem_univ 0) ee w.continuous.continuousOn
    (a i).continuous.continuousOn (b i).continuous.continuousOn (fun t _ => hatom a ha t)
    (fun t _ => hatom b hb t) (mem_univ t)

private theorem labelAt_range {ξ : Conf} (hξ : ξ ∈ Ssi) :
    range (fun i => Labeling.labelAt i ξ) = {z | 0 < ξ.toMeasure {z}} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hd : Measure.dirac (Labeling.labelAt i ξ) ≤ ξ.toMeasure := by
      rw [← Labeling.sum_labelAt_dirac_eq hξ]
      exact Measure.le_sum (fun j : ℕ => Measure.dirac (Labeling.labelAt j ξ)) i
    exact zero_lt_one.trans_le (by simpa using hd ({Labeling.labelAt i ξ} : Set ℂ))
  · intro hz
    exact Labeling.exists_labelAt_eq hξ (one_le_of_pos hz)

private theorem WNE_eq_image_labeledEvent : WNE = Prod.fst '' labeledEvent := by
  ext w
  constructor
  · rintro ⟨hs,a,ha⟩
    have hr : range (fun i => Labeling.labelAt i (w 0)) = range (fun i => a i 0) :=
      (labelAt_range (hs 0)).trans (ha 0).2.symm
    have hfound (i : ℕ) : ∃ j, a j 0 = Labeling.labelAt i (w 0) := by
      rw [← mem_range, ← hr]
      exact ⟨i,rfl⟩
    choose f hf using hfound
    have hfi : Function.Injective f := fun i j hij =>
      Labeling.labelAt_injective (hs 0) ((hf i).symm.trans ((congrArg (fun k => a k 0) hij).trans (hf j)))
    have hfs : Function.Surjective f := by
      intro j
      have hj : a j 0 ∈ range (fun i => Labeling.labelAt i (w 0)) := hr.symm ▸ ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := hj
      exact ⟨i,(ha 0).1 ((hf i).trans hi)⟩
    refine ⟨(w, fun i => a (f i)), ⟨hs,hf,fun t => ⟨(ha t).1.comp hfi,?_⟩⟩,rfl⟩
    exact hfs.range_comp (fun i => a i t) |>.trans (ha t).2
  · rintro ⟨⟨v,a⟩,h,(rfl : v = w)⟩
    exact ⟨h.1,a,h.2.2⟩

/-- The exact WNE event is Borel in the compact-open path topology. -/
theorem measurableSet_WNE : MeasurableSet WNE := by
  rw [WNE_eq_image_labeledEvent]
  exact measurableSet_labeledEvent.image_of_measurable_injOn measurable_fst labeledEvent_fst_injOn

/-- The measure-one and almost-everywhere forms of the frozen event agree. -/
theorem measure_WNE_eq_one_iff_ae (m : Measure Path) [IsProbabilityMeasure m] :
    m WNE = 1 ↔ ∀ᵐ w ∂m, w ∈ WNE :=
  (mem_ae_iff_prob_eq_one measurableSet_WNE).symm


theorem mem_WNE_iff {w : Path} :
    w ∈ WNE ↔ (∀ t, w t ∈ Ssi) ∧
      ∃ a : ℕ → C(ℝ≥0, ℂ), ∀ t : ℝ≥0,
        Function.Injective (fun j => a j t) ∧
        Set.range (fun j => a j t) = {z | 0 < (w t).toMeasure {z}} := Iff.rfl


private theorem exists_global_trace {w : Path} {z : ℂ}
    (h : ∀ n : ℕ, ∃ b : AtomPath, IsTrace w 0 n z b) :
    ∃ a : AtomPath, a 0 = z ∧ ∀ t, (w t).toMeasure {a t} = 1 := by
  choose b hb using h
  choose k hk using (fun q : ℝ≥0 => exists_nat_gt q)
  have he (i j : ℕ) (q : ℝ≥0) (hi : q ≤ i) (hj : q ≤ j) : b i q = b j q := by
    have hle (n : ℕ) (hn : q ≤ n) : Icc (0 : ℝ≥0) q ⊆ uIcc 0 (n : ℝ≥0) := by
      rw [uIcc_of_le (show (0 : ℝ≥0) ≤ n from zero_le)]
      exact Icc_subset_Icc_right hn
    exact trace_eqOn isPreconnected_Icc (show (0 : ℝ≥0) ∈ Icc 0 q from ⟨le_rfl,zero_le⟩)
      ((hb i).1.trans (hb j).1.symm) w.continuous.continuousOn
      (b i).continuous.continuousOn (b j).continuous.continuousOn
      (fun t ht => (hb i).2.2 t (hle i hi ht)) (fun t ht => (hb j).2.2 t (hle j hj ht))
      ⟨zero_le,le_rfl⟩
  let a (q : ℝ≥0) := b (k q) q
  have hc : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro q
    have heq : a =ᶠ[𝓝 q] b (k q) :=
      (gt_mem_nhds (hk q)).mono fun r hr => he (k r) (k q) r (hk r).le hr.le
    exact (b (k q)).continuous.continuousAt.congr heq.symm
  refine ⟨⟨a,hc⟩,(hb _).1,fun t => (hb (k t)).2.2 t ?_⟩
  rw [uIcc_of_le (show (0 : ℝ≥0) ≤ k t from zero_le)]
  exact ⟨zero_le,(hk t).le⟩

/-- WNE is equivalent to forward survival of every initial atom through
every integer and backward survival of each atom through time zero. Both
tests include the endpoints. -/
theorem mem_WNE_iff_survival {w : Path} :
    w ∈ WNE ↔ (∀ t, w t ∈ Ssi) ∧
      (∀ z, 0 < (w 0).toMeasure {z} → ∀ n : ℕ, «continue?» w 0 n z ≠ none) ∧
      (∀ t z, 0 < (w t).toMeasure {z} → «continue?» w t 0 z ≠ none) := by
  constructor
  · rintro ⟨hs,a,ha⟩
    have h (s t : ℝ≥0) (z : ℂ) (hz : 0 < (w s).toMeasure {z}) :
        «continue?» w s t z ≠ none := by
      have hz' : z ∈ range (fun i => a i s) := (ha s).2.symm ▸ hz
      obtain ⟨i,hi⟩ := hz'
      have he : ∀ q ∈ uIcc s t, (w q).toMeasure {a i q} = 1 := by
        intro q _
        have hp : a i q ∈ range (fun j => a j q) := ⟨i,rfl⟩
        rw [(ha q).2] at hp
        exact le_antisymm (simple_le_one (hs q).1 _) (one_le_of_pos hp)
      obtain ⟨b,hb,heq⟩ := exists_isTrace (a i) hi he
      rw [continue_eq_some_iff.mpr ⟨b,hb,heq⟩]
      simp
    exact ⟨hs,fun z hz n => h 0 n z hz,fun t z hz => h t 0 z hz⟩
  · rintro ⟨hs,hf,hb⟩
    have obtainTrace (s t : ℝ≥0) (z : ℂ) (h : «continue?» w s t z ≠ none) :
        ∃ a, IsTrace w s t z a := by
      cases he : «continue?» w s t z with
      | none => exact (h he).elim
      | some y =>
        obtain ⟨a,ha,_⟩ := continue_eq_some_iff.mp he
        exact ⟨a,ha⟩
    have allLabels (i : ℕ) : ∃ a : AtomPath, a 0 = Labeling.labelAt i (w 0) ∧
        ∀ t, (w t).toMeasure {a t} = 1 := by
      apply exists_global_trace
      have hi : Labeling.labelAt i (w 0) ∈ {z | 0 < (w 0).toMeasure {z}} :=
        labelAt_range (hs 0) ▸ ⟨i,rfl⟩
      exact fun n => obtainTrace 0 n _ (hf _ hi n)
    choose a ha using allLabels
    refine ⟨hs,a,fun t => ⟨?_,?_⟩⟩
    · intro i j hij
      have h' := trace_eqOn isPreconnected_univ (mem_univ t)
        (show a i t = a j t from hij)
        w.continuous.continuousOn (a i).continuous.continuousOn (a j).continuous.continuousOn
        (fun q _ => (ha i).2 q) (fun q _ => (ha j).2 q) (mem_univ 0)
      exact Labeling.labelAt_injective (hs 0) ((ha i).1.symm.trans (h'.trans (ha j).1))
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        change 0 < (w t).toMeasure {a i t}
        rw [(ha i).2 t]
        exact zero_lt_one
      · intro hz
        obtain ⟨b,hb'⟩ := obtainTrace t 0 z (hb t z hz)
        have h0 : 1 ≤ (w 0).toMeasure {b 0} := (hb'.2.2 0 right_mem_uIcc).ge
        obtain ⟨i,hi⟩ := Labeling.exists_labelAt_eq (hs 0) h0
        have he := trace_eqOn isPreconnected_uIcc right_mem_uIcc
          ((ha i).1.trans hi) w.continuous.continuousOn (a i).continuous.continuousOn
          b.continuous.continuousOn (fun q _ => (ha i).2 q) hb'.2.2 left_mem_uIcc
        exact ⟨i,he.trans hb'.1⟩


/-- A trace through a closed interval can be given directly on its subtype.
This characterization does not require a pre-existing complete trajectory. -/
theorem continue_eq_some_iff_segment {w : Path} {s t : ℝ≥0} {z y : ℂ} :
    «continue?» w s t z = some y ↔
      ∃ a : C(↥(uIcc s t), ℂ),
        a ⟨s,left_mem_uIcc⟩ = z ∧ a ⟨t,right_mem_uIcc⟩ = y ∧
        ∀ q : ↥(uIcc s t), (w q.val).toMeasure {a q} = 1 := by
  rw [continue_eq_some_iff]
  constructor
  · rintro ⟨a,ha,hy⟩
    exact ⟨a.comp ⟨Subtype.val,continuous_subtype_val⟩,ha.1,hy,fun q => ha.2.2 q q.property⟩
  · rintro ⟨a,ha,hy,hm⟩
    let b : AtomPath := a.comp ⟨fun q => ⟨clamp s t q,clamp_mem s t q⟩,
      (continuous_clamp continuous_const continuous_const continuous_id).subtype_mk _⟩
    have hb (q : ↥(uIcc s t)) : b q.val = a q := by
      change a ⟨clamp s t q.val,clamp_mem s t q.val⟩ = a q
      exact congrArg a (Subtype.ext (clamp_eq q.property))
    obtain ⟨c,hc,he⟩ := exists_isTrace b ((hb ⟨s,left_mem_uIcc⟩).trans ha) (w := w) (t := t)
      (fun q hq => by rw [hb ⟨q,hq⟩]; exact hm ⟨q,hq⟩)
    exact ⟨c,hc,he.trans ((hb ⟨t,right_mem_uIcc⟩).trans hy)⟩

/-- Off a collision, the unique atom in an isolating chart can be chosen continuously. -/
theorem exists_continuous_chart {ξ : Conf} {z : ℂ} (hz : ξ.toMeasure {z} = 1) :
    ∃ U : Set Conf, ∃ hx : ξ ∈ U, IsOpen U ∧
      ∃ a : C(U, ℂ), a ⟨ξ,hx⟩ = z ∧
        ∀ η : U, 1 ≤ η.val.toMeasure {a η} := by
  obtain ⟨r,hr,U,hU,hx,h⟩ := exists_isolating_chart hz
  have hex (η : U) := (h η.val η.property).exists
  choose a ha using hex
  let b (η : U) : ↥(Metric.closedBall z r) := ⟨a η,(ha η).1⟩
  have hc : Continuous b := by
    have : CompactSpace ↥(Metric.closedBall z r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    apply continuous_of_isClosed_graph
    have he : b.graph =
        (fun p : U × ↥(Metric.closedBall z r) => (p.1.val,p.2.val)) ⁻¹'
          {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}} := by
      ext ⟨η,y⟩
      change b η = y ↔ 1 ≤ η.val.toMeasure {y.val}
      constructor
      · rintro rfl
        exact (ha η).2
      · intro hp
        obtain ⟨x,_,hu⟩ := h η.val η.property
        exact Subtype.ext ((hu _ (ha η)).trans (hu _ ⟨y.property,hp⟩).symm)
    rw [he]
    exact (by simpa using isClosed_singleton_ge 1 :
      IsClosed {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}}).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
       (continuous_subtype_val.comp continuous_snd))
  refine ⟨U,hx,hU,⟨a,continuous_subtype_val.comp hc⟩,?_,fun η => (ha η).2⟩
  obtain ⟨x,_,hu⟩ := h ξ hx
  exact (hu _ (ha ⟨ξ,hx⟩)).trans (hu z ⟨Metric.mem_closedBall_self hr.le,hz.ge⟩).symm

/-- An atom that enters immediately after zero violates the frozen WNE event. -/
theorem not_mem_WNE_of_escape_zero {w : Path} {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ≥0 → ℂ} (ha : ContinuousOn a (Ioc 0 t))
    (hatom : ∀ q ∈ Ioc 0 t, (w q).toMeasure {a q} = 1)
    (hescape : Tendsto (fun q => ‖a q‖) (𝓝[Ioc 0 t] (0 : ℝ≥0)) atTop) :
    w ∉ WNE := by
  intro hw
  have hb := (mem_WNE_iff_survival.mp hw).2.2 t (a t)
    (zero_lt_one.trans_le (hatom t ⟨ht,le_rfl⟩).ge)
  exact hb (continue_to_zero_eq_none_of_escape ht ha hatom hescape)


/-- Continuation depends only on the specified closed segment. -/
theorem continue_congrOn {w v : Path} {s t : ℝ≥0} (h : EqOn w v (uIcc s t)) (z : ℂ) :
    «continue?» w s t z = «continue?» v s t z := by
  have he (a : AtomPath) : IsTrace w s t z a ↔ IsTrace v s t z a := by
    unfold IsTrace
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hw q hq => h hq ▸ hw q hq, fun hv q hq => (h hq).symm ▸ hv q hq⟩
  have hh (y : ℂ) : «continue?» w s t z = some y ↔ «continue?» v s t z = some y := by
    simp only [continue_eq_some_iff, he]
  cases hw : «continue?» w s t z with
  | some y => exact ((hh y).mp hw).symm
  | none =>
    cases hv : «continue?» v s t z with
    | none => rfl
    | some y =>
      have hbad : (none : Option ℂ) = some y := hw.symm.trans ((hh y).mpr hv)
      cases hbad

/-- The jointly measurable partial endpoint in a measurable disjoint sum.
The right summand means absence of a continuation. -/
def endpoint (p : EndpointInput) : ℂ ⊕ Unit :=
  match «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 with
  | some z => .inl z
  | none => .inr ()

theorem measurable_endpoint : Measurable endpoint := by
  intro B hB
  have hL : MeasurableSet (Sum.inl ⁻¹' B) := (measurableSet_sum_iff.mp hB).1
  by_cases h : Sum.inr () ∈ B
  · convert (measurableSet_continue_some hL).union measurableSet_continue_none using 1
    ext p
    cases hh : «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [endpoint, hh, h]
  · convert measurableSet_continue_some hL using 1
    ext p
    cases hh : «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [endpoint, hh, h]

private theorem exists_rational_backward_segment {w : Path} {t : ℝ≥0} (ht : 0 < t)
    {z : ℂ} (hz : (w t).toMeasure {z} = 1) (hw : ∀ q, simple (w q)) :
    ∃ b : ℚ≥0, ∃ y, (b : ℝ≥0) < t ∧ «continue?» w t b z = some y := by
  obtain ⟨U, htU, hU, a, ha, hatom⟩ := exists_continuous_chart hz
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage w.continuous).mem_nhds htU)
  obtain ⟨q, hq, hleft, hright⟩ := (NNReal.lt_iff_exists_rat_btwn
      (Real.toNNReal ((t : ℝ) - ε)) t).mp (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
        exact max_lt (by linarith) (show (0 : ℝ) < t from ht))
  let b : ℚ≥0 := ⟨q,hq⟩
  have hb : (b : ℝ≥0) = Real.toNNReal (q : ℝ) := by
    apply NNReal.eq
    change (q : ℝ) = ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq)]
  have hbt : (b : ℝ≥0) < t := hb ▸ hright
  have hall (u : ↥(uIcc t (b : ℝ≥0))) : w u.val ∈ U := by
    apply he
    have hu : u.val ∈ Icc (b : ℝ≥0) t := by
      simpa only [uIcc_comm t (b : ℝ≥0), uIcc_of_le hbt.le] using u.property
    have hl : (t : ℝ) - ε < (u.val : ℝ) := by
      have hleft' : Real.toNNReal ((t : ℝ) - ε) < (b : ℝ≥0) := hb ▸ hleft
      have hh : (Real.toNNReal ((t : ℝ) - ε) : ℝ) < (u.val : ℝ) :=
        (NNReal.coe_lt_coe.mpr hleft').trans_le hu.1
      rw [Real.coe_toNNReal'] at hh
      exact (le_max_left _ _).trans_lt hh
    change dist (u.val : ℝ) (t : ℝ) < ε
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (u.val : ℝ) ≤ (t : ℝ) from hu.2))]
    linarith
  let g : C(↥(uIcc t (b : ℝ≥0)), U) :=
    ⟨fun u => ⟨w u.val, hall u⟩,
      (w.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let c := a.comp g
  refine ⟨b,c ⟨b,right_mem_uIcc⟩,hbt,continue_eq_some_iff_segment.mpr ⟨c,ha,rfl,?_⟩⟩
  intro u
  exact le_antisymm (simple_le_one (hw u.val) _) (hatom (g u))

/-- Rational anchors suffice, with forward checks through closed integer
horizons and backward checks through the actual time zero. -/
theorem mem_WNE_iff_rational_survival {w : Path} :
    w ∈ WNE ↔ (∀ t, w t ∈ Ssi) ∧
      ∀ (q : ℚ≥0) (z : ℂ), 0 < (w (q : ℝ≥0)).toMeasure {z} →
        «continue?» w q 0 z ≠ none ∧
          ∀ n : ℕ, (q : ℝ≥0) ≤ n → «continue?» w q n z ≠ none := by
  constructor
  · rintro ⟨hs,a,ha⟩
    refine ⟨hs,fun q z hz => ?_⟩
    have he : z ∈ range (fun j => a j (q : ℝ≥0)) := (ha q).2.symm ▸ hz
    obtain ⟨i,hi⟩ := he
    have go (t : ℝ≥0) : «continue?» w q t z ≠ none := by
      obtain ⟨b,hb,hy⟩ := exists_isTrace (a i) hi (w := w) (t := t) fun s _ => by
        have hp : a i s ∈ range (fun j => a j s) := ⟨i,rfl⟩
        rw [(ha s).2] at hp
        exact le_antisymm (simple_le_one (hs s).1 _) (one_le_of_pos hp)
      rw [continue_eq_some_iff.mpr ⟨b,hb,hy⟩]
      simp
    exact ⟨go 0,fun n _ => go n⟩
  · rintro ⟨hs,h⟩
    apply mem_WNE_iff_survival.mpr
    refine ⟨hs,fun z hz n => ?_,fun t z hz => ?_⟩
    · simpa using (h 0 z (by simpa using hz)).2 n (by simp)
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with hzero | ht
    · subst t
      simpa using (h 0 z (by simpa using hz)).1
    have h1 := le_antisymm (simple_le_one (hs t).1 _) (one_le_of_pos hz)
    obtain ⟨q,y,hqt,hy⟩ := exists_rational_backward_segment ht h1 (fun s => (hs s).1)
    obtain ⟨a,ha,he⟩ := continue_eq_some_iff.mp hy
    have hyatom : 0 < (w (q : ℝ≥0)).toMeasure {y} :=
      zero_lt_one.trans_le (he ▸ (ha.2.2 _ right_mem_uIcc).ge)
    have hq0 := (h q y hyatom).1
    cases hev : «continue?» w q 0 y with
    | none => exact (hq0 hev).elim
    | some x =>
      have hxq := continue_swap.mp hev
      have hqy := continue_swap.mp hy
      have hh := continue_bind (w := w) (s := 0) (t := (q : ℝ≥0)) (u := t) zero_le hqt.le x
      rw [hxq] at hh
      change «continue?» w q t y = _ at hh
      rw [hqy] at hh
      rw [continue_swap.mp hh.symm]
      simp

end Ginibre.Dyn.AtomBranches
