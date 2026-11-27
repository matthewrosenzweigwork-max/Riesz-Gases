import Ginibre.Conf.Space
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Ginibre.ConfSpace.CompactCaps

open MeasureTheory Topology Set
open scoped CompactlySupported ENNReal

noncomputable section

/-- The open exhaustion used for the count caps. -/
def capBall (j : ℕ) : Set ℂ := Metric.ball 0 ((j : ℝ) + 1)

/-- Configurations satisfying each of the prescribed finite count caps. -/
def capped (cap : ℕ → ℕ) : Set Conf :=
  {ξ | ∀ j, ξ.toMeasure (capBall j) ≤ (cap j : ℝ≥0∞)}

theorem isClosed_capped (cap : ℕ → ℕ) : IsClosed (capped cap) := by
  have h : capped cap = ⋂ j : ℕ, {ξ : Conf | ξ.toMeasure (capBall j) ≤ (cap j : ℝ≥0∞)} := by
    ext ξ
    simp [capped]
  rw [h]
  exact isClosed_iInter fun j =>
    (lowerSemicontinuous_count_open Metric.isOpen_ball).isClosed_preimage (cap j : ℝ≥0∞)

/-- Restriction to a measurable region preserves integer counts. -/
def restrict (ξ : Conf) (U : Set ℂ) (hU : MeasurableSet U) : Conf where
  toMeasure := ξ.toMeasure.restrict U
  count_nat s hs hb := by
    rw [Measure.restrict_apply hs]
    exact ξ.count_nat _ (hs.inter hU) (hb.subset inter_subset_left)

/-- At a support point the singleton has at least one unit of mass. -/
lemma one_le_singleton_of_mem_support (ξ : Conf) {z : ℂ} (hz : z ∈ ξ.toMeasure.support) :
    1 ≤ ξ.toMeasure {z} := by
  obtain ⟨r, hr, hle⟩ := exists_outer ξ z 0
  have hpos : 0 < ξ.toMeasure (Metric.ball z r) :=
    ((Measure.mem_support_iff_forall z).1 hz) _ (Metric.ball_mem_nhds _ hr)
  rw [Metric.closedBall_zero] at hle
  have hsing := hpos.trans_le ((measure_mono Metric.ball_subset_closedBall).trans hle)
  obtain ⟨n, hn⟩ := ξ.count_nat {z} (MeasurableSet.singleton z) Bornology.isBounded_singleton
  rw [hn] at hsing ⊢
  exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.mpr (by
    intro h
    simp [h] at hsing))

lemma dirac_le_of_one_le_singleton (ξ : Conf) (z : ℂ) (hz : 1 ≤ ξ.toMeasure {z}) :
    Measure.dirac z ≤ ξ.toMeasure := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.dirac_apply' _ hs]
  by_cases h : z ∈ s
  · simp only [indicator_of_mem h, Pi.one_apply]
    exact hz.trans (measure_mono (singleton_subset_iff.2 h))
  · simp [h]

/-- Remove one occurrence of an atom while retaining integer counts. -/
def eraseOne (ξ : Conf) (z : ℂ) (hz : Measure.dirac z ≤ ξ.toMeasure) : Conf where
  toMeasure := ξ.toMeasure - Measure.dirac z
  count_nat s hs hb := by
    obtain ⟨a, ha⟩ := ξ.count_nat s hs hb
    obtain ⟨b, hb'⟩ := (ofTuple (fun _ : Fin 1 => z)).count_nat s hs hb
    have hd : Measure.dirac z s = (b : ℝ≥0∞) := by
      simpa [Ginibre.Finite.conf] using hb'
    exact ⟨a - b, by rw [Measure.sub_apply hs hz, ha, hd, ENNReal.natCast_sub]⟩

/-- An integer-valued configuration of total mass n is a labelled tuple, with repetitions. -/
theorem exists_tuple_of_mass (ξ : Conf) (n : ℕ) (hn : ξ.toMeasure univ = (n : ℝ≥0∞)) :
    ∃ x : Fin n → ℂ, ofTuple x = ξ := by
  induction n generalizing ξ with
  | zero =>
    have hz : ξ.toMeasure = 0 := Measure.measure_univ_eq_zero.1 (by simpa using hn)
    exact ⟨Fin.elim0, Conf.ext (by simp [hz, Ginibre.Finite.conf])⟩
  | succ n ih =>
    have hne : ξ.toMeasure ≠ 0 := by
      intro h
      have h' : (0 : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) := by simpa [h] using hn
      exact (Nat.succ_ne_zero n) (by exact_mod_cast h'.symm)
    obtain ⟨z, hz⟩ := Measure.nonempty_support hne
    have hd := dirac_le_of_one_le_singleton ξ z (one_le_singleton_of_mem_support ξ hz)
    let η := eraseOne ξ z hd
    have hη : η.toMeasure univ = (n : ℝ≥0∞) := by
      change (ξ.toMeasure - Measure.dirac z) univ = _
      rw [Measure.sub_apply MeasurableSet.univ hd, hn, Measure.dirac_apply_of_mem (mem_univ z)]
      norm_cast
    obtain ⟨x, hx⟩ := ih η hη
    refine ⟨Fin.cons z x, Conf.ext ?_⟩
    have he : η.toMeasure + Measure.dirac z = ξ.toMeasure :=
      Measure.sub_add_cancel_of_le hd
    calc
      (ofTuple (Fin.cons z x)).toMeasure =
          Measure.dirac z + (ofTuple x).toMeasure := by
        simp [Ginibre.Finite.conf, Fin.sum_univ_succ]
      _ = ξ.toMeasure := by rw [hx, add_comm, he]

/-- A finite configuration giving no mass to a complement has all labels in the region. -/
lemma tuple_mem_of_compl_null {n : ℕ} (x : Fin n → ℂ) {U : Set ℂ}
    (h0 : (ofTuple x).toMeasure Uᶜ = 0) (i : Fin n) :
    x i ∈ U := by
  classical
  by_contra hi
  have hle : Measure.dirac (x i) ≤ (ofTuple x).toMeasure := by
    rw [ofTuple_toMeasure, Ginibre.Finite.conf]
    exact Finset.single_le_sum (f := fun j : Fin n => Measure.dirac (x j))
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
  have h := hle Uᶜ
  rw [h0, Measure.dirac_apply_of_mem (show x i ∈ Uᶜ from hi)] at h
  exact (not_le_of_gt zero_lt_one) h

/-- The compact family of finite tuples of length at most m with labels in K. -/
def tupleWindow (K : Set ℂ) (m : ℕ) : Set Conf :=
  ⋃ n : Fin (m + 1), range (fun x : Fin n.val → K => ofTuple fun i => (x i : ℂ))

theorem isCompact_tupleWindow {K : Set ℂ} (hK : IsCompact K) (m : ℕ) :
    IsCompact (tupleWindow K m) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact isCompact_iUnion fun n => isCompact_range
    ((continuous_ofTuple n.val).comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i)))

lemma exists_tuple_of_mem_tupleWindow {K : Set ℂ} {m : ℕ} {ξ : Conf}
    (h : ξ ∈ tupleWindow K m) : ∃ (n : ℕ) (_ : n ≤ m) (x : Fin n → K),
      ofTuple (fun i => (x i : ℂ)) = ξ := by
  obtain ⟨n, x, hx⟩ := mem_iUnion.1 h
  exact ⟨n.val, Nat.le_of_lt_succ n.isLt, x, hx⟩

/-- A half-open shell of the exhaustion. -/
def ringPart (j : ℕ) : Set ℂ := {z | (j : ℝ) ≤ ‖z‖ ∧ ‖z‖ < (j : ℝ) + 1}

/-- The corresponding closed shell, used for compact parameter spaces. -/
def shell (j : ℕ) : Set ℂ := Metric.closedBall 0 ((j : ℝ) + 1) \ Metric.ball 0 (j : ℝ)

lemma ringPart_subset_shell (j : ℕ) : ringPart j ⊆ shell j := by
  intro z hz
  exact ⟨by simpa using hz.2.le, by simpa using hz.1⟩

lemma ringPart_subset_capBall (j : ℕ) : ringPart j ⊆ capBall j := by
  intro z hz
  simpa [capBall] using hz.2

lemma measurableSet_ringPart (j : ℕ) : MeasurableSet (ringPart j) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

lemma isCompact_shell (j : ℕ) : IsCompact (shell j) :=
  (isCompact_closedBall _ _).diff Metric.isOpen_ball

lemma pairwise_disjoint_ringPart : Pairwise (Function.onFun Disjoint ringPart) := by
  intro i j hij
  refine disjoint_left.2 fun z hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
    have he := hi.2
    have hg := hj.1
    linarith
  · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
    have he := hj.2
    have hg := hi.1
    linarith

lemma iUnion_ringPart : ⋃ j : ℕ, ringPart j = univ := by
  apply eq_univ_of_forall
  intro z
  exact mem_iUnion.2 ⟨⌊‖z‖⌋₊, Nat.floor_le (norm_nonneg z), Nat.lt_floor_add_one _⟩

/-- A capped configuration's restriction to one half-open shell lies in the compact tuple family. -/
lemma restrict_ringPart_mem_tupleWindow (cap : ℕ → ℕ) {ξ : Conf} (hξ : ξ ∈ capped cap) (j : ℕ) :
    restrict ξ (ringPart j) (measurableSet_ringPart j) ∈ tupleWindow (shell j) (cap j) := by
  let η := restrict ξ (ringPart j) (measurableSet_ringPart j)
  have hb : Bornology.IsBounded (ringPart j) :=
    Metric.isBounded_ball.subset (ringPart_subset_capBall j)
  obtain ⟨n, hn⟩ := ξ.count_nat (ringPart j) (measurableSet_ringPart j) hb
  have hmass : η.toMeasure univ = (n : ℝ≥0∞) := by
    change (ξ.toMeasure.restrict (ringPart j)) univ = _
    rw [Measure.restrict_apply_univ, hn]
  have hncap : n ≤ cap j := by
    have hh : (n : ℝ≥0∞) ≤ (cap j : ℝ≥0∞) := hn ▸
      (measure_mono (ringPart_subset_capBall j)).trans (hξ j)
    exact_mod_cast hh
  obtain ⟨x, hx⟩ := exists_tuple_of_mass η n hmass
  have h0 : (ofTuple x).toMeasure (ringPart j)ᶜ = 0 := by
    rw [hx]
    change (ξ.toMeasure.restrict (ringPart j)) (ringPart j)ᶜ = 0
    rw [Measure.restrict_apply (measurableSet_ringPart j).compl, compl_inter_self, measure_empty]
  have hmem : ∀ i, x i ∈ shell j := fun i =>
    ringPart_subset_shell j (tuple_mem_of_compl_null x h0 i)
  exact mem_iUnion.2 ⟨⟨n, Nat.lt_succ_of_le hncap⟩, fun i => ⟨x i, hmem i⟩, hx⟩

lemma measure_zero_of_disjoint_tupleWindow {K U : Set ℂ} {m : ℕ} {ξ : Conf}
    (hξ : ξ ∈ tupleWindow K m) (hU : MeasurableSet U) (hd : Disjoint K U) :
    ξ.toMeasure U = 0 := by
  classical
  obtain ⟨n, -, x, rfl⟩ := exists_tuple_of_mem_tupleWindow hξ
  rw [ofTuple_toMeasure, conf_apply_eq_card _ hU]
  have h : (Finset.univ.filter fun i : Fin n => (x i : ℂ) ∈ U) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => fun hi => disjoint_left.1 hd (x i).2 hi
  simp [h]

lemma shell_lower {j : ℕ} {z : ℂ} (hz : z ∈ shell j) : (j : ℝ) ≤ ‖z‖ :=
  le_of_not_gt (fun h => hz.2 (by simpa using h))

abbrev ShellFamily (cap : ℕ → ℕ) := ∀ j : ℕ, ↥(tupleWindow (shell j) (cap j))

/-- Summing the finite shell measures gives a configuration. Only finitely many
shells can meet a fixed bounded set, including when adjacent shells share boundary points. -/
def fromShells (cap : ℕ → ℕ) (g : ShellFamily cap) : Conf where
  toMeasure := Measure.sum fun j => (g j).1.toMeasure
  count_nat s hs hb := by
    classical
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    obtain ⟨r, hr⟩ := exists_nat_gt R
    have hzero : ∀ j ∉ Finset.range r, (g j).1.toMeasure s = 0 := by
      intro j hj
      apply measure_zero_of_disjoint_tupleWindow (g j).2 hs
      refine disjoint_left.2 fun z hz hzs => ?_
      have hzR : ‖z‖ ≤ R := by simpa using hR hzs
      have hrj : (r : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt
        (fun h => hj (Finset.mem_range.2 h)))
      exact (not_lt_of_ge ((hrj.trans (shell_lower hz)).trans hzR)) hr
    choose n hn using fun j : ℕ => (g j).1.count_nat s hs hb
    refine ⟨∑ j ∈ Finset.range r, n j, ?_⟩
    rw [Measure.sum_apply _ hs, tsum_eq_sum hzero]
    simp_rw [hn]
    norm_cast

/-- On a test supported inside a radius-r disk, the glued statistic is a finite sum. -/
lemma stat_fromShells (cap : ℕ → ℕ) (g : ShellFamily cap) (f : C_c(ℂ, ℝ)) (r : ℕ)
    (hr : ∀ z : ℂ, (r : ℝ) < ‖z‖ → f z = 0) :
    (fromShells cap g).stat f = ∑ j ∈ Finset.range (r + 1), (g j).1.stat f := by
  change (∫ z, f z ∂Measure.sum (fun j => (g j).1.toMeasure)) = _
  rw [integral_sum_measure ((fromShells cap g).integrable f)]
  apply tsum_eq_sum
  intro j hj
  have hrj : (r : ℝ) < j := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_not_gt
    (fun h => hj (Finset.mem_range.2 h))))
  change (g j).1.stat f = 0
  obtain ⟨n, -, x, hx⟩ := exists_tuple_of_mem_tupleWindow (g j).2
  rw [← hx, stat_ofTuple]
  exact Finset.sum_eq_zero fun i _ => hr _ (hrj.trans_le (shell_lower (x i).2))

theorem continuous_fromShells (cap : ℕ → ℕ) : Continuous (fromShells cap) := by
  rw [continuous_iff_stat]
  intro f
  obtain ⟨r, hr⟩ := exists_radius f
  simp_rw [stat_fromShells cap _ f r hr]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_stat f).comp (continuous_subtype_val.comp (continuous_apply j))

/-- Every configuration satisfying the caps is obtained by assembling its half-open shells. -/
lemma capped_subset_range_fromShells (cap : ℕ → ℕ) : capped cap ⊆ range (fromShells cap) := by
  intro ξ hξ
  let g : ShellFamily cap := fun j =>
    ⟨restrict ξ (ringPart j) (measurableSet_ringPart j), restrict_ringPart_mem_tupleWindow cap hξ j⟩
  refine ⟨g, Conf.ext ?_⟩
  change Measure.sum (fun j => ξ.toMeasure.restrict (ringPart j)) = ξ.toMeasure
  rw [← Measure.restrict_iUnion pairwise_disjoint_ringPart measurableSet_ringPart,
    iUnion_ringPart, Measure.restrict_univ]

/-- Compactness of the natural count caps in the vague topology on Conf. -/
theorem isCompact_capped (cap : ℕ → ℕ) : IsCompact (capped cap) := by
  let (j : ℕ) : CompactSpace ↥(tupleWindow (shell j) (cap j)) :=
    isCompact_iff_compactSpace.1 (isCompact_tupleWindow (isCompact_shell j) (cap j))
  exact (isCompact_range (continuous_fromShells cap)).of_isClosed_subset
    (isClosed_capped cap) (capped_subset_range_fromShells cap)

end

end Ginibre.ConfSpace.CompactCaps
