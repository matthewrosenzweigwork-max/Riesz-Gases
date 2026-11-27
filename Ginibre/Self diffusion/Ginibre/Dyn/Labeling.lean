import Ginibre.Dyn.FormHyp
import Ginibre.Limit.RepSel
import Ginibre.Limit.Simple

/-! An exhaustive measurable initial labeling on the simple infinite configuration space. -/

namespace Ginibre.ConfSpace.Labeling

open Filter MeasureTheory Set
open Ginibre.ConfSpace.Campbell GinibreLimit GinibreLimit.Simple
open scoped ENNReal Topology

noncomputable section

/-- The simple infinite carrier of the initial label. -/
def simpleInfinite : Set Conf := {ξ | simple ξ ∧ ξ.toMeasure Set.univ = ⊤}

/-- Order by modulus, breaking ties by real part and then by imaginary part. -/
def radialLT (z w : ℂ) : Prop :=
  ‖z‖ < ‖w‖ ∨
    (‖z‖ = ‖w‖ ∧ (z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)))

/-- A measurable enumeration with no repeated label entries, reconstructing the configuration. -/
def IsInitialLabel (ℓ : ↥simpleInfinite → ℕ → ℂ) : Prop :=
  Measurable ℓ ∧ ∀ ξ,
    Function.Injective (ℓ ξ) ∧
    Measure.sum (fun i : ℕ => Measure.dirac (ℓ ξ i)) = ξ.val.toMeasure

/-- The open origin balls used to find the first atom. -/
def searchBall (j : ℕ) : Set ℂ := Metric.ball 0 ((j : ℝ) + 1)

private def searchHit (ξ : Conf) (j : ℕ) : Prop :=
  ξ.toMeasure (searchBall j) ≠ 0 ∨ (ξ.toMeasure Set.univ = 0 ∧ j = 0)

private theorem exists_searchHit (ξ : Conf) : ∃ j, searchHit ξ j := by
  by_cases h : ξ.toMeasure Set.univ = 0
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨z, _, hz⟩ := (Ginibre.Limit.RepSel.toMeasure_ne_zero_iff ξ Set.univ).mp h
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    refine ⟨j, Or.inl ?_⟩
    apply ne_of_gt (hz.trans_le (measure_mono (singleton_subset_iff.2 ?_)))
    rw [searchBall, Metric.mem_ball, dist_zero_right]
    linarith

open Classical in
/-- Index of the first occupied ball of radius j+1, with default zero on the empty configuration. -/
def firstNonemptyBall (ξ : Conf) : ℕ := Nat.find (exists_searchHit ξ)

theorem measurable_firstNonemptyBall : Measurable firstNonemptyBall := by
  classical
  apply measurable_find (p := searchHit) exists_searchHit
  intro j
  exact ((measurable_count Metric.isOpen_ball.measurableSet)
    (measurableSet_singleton (0 : ℝ≥0∞))).compl.union
      (((measurable_count MeasurableSet.univ) (measurableSet_singleton (0 : ℝ≥0∞))).inter
        (measurable_const (measurableSet_singleton (0 : ℕ))))

theorem firstNonemptyBall_spec {ξ : Conf} (h : ξ.toMeasure Set.univ ≠ 0) :
    ξ.toMeasure (searchBall (firstNonemptyBall ξ)) ≠ 0 ∧
      ∀ j < firstNonemptyBall ξ, ξ.toMeasure (searchBall j) = 0 := by
  classical
  have hhit := Nat.find_spec (exists_searchHit ξ)
  refine ⟨hhit.resolve_right (fun hj => h hj.1), fun j hj => ?_⟩
  by_contra hn
  exact Nat.find_min (exists_searchHit ξ) hj (Or.inl hn)

theorem firstNonemptyBall_of_empty {ξ : Conf} (h : ξ.toMeasure Set.univ = 0) :
    firstNonemptyBall ξ = 0 := by
  classical
  exact Nat.le_zero.mp (Nat.find_min' (exists_searchHit ξ) (Or.inr ⟨h, rfl⟩))

/-- The globally least atom of a nonempty configuration. -/
def firstAtom (ξ : Conf) : ℂ :=
  Ginibre.Limit.RepSel.rep ξ 0 ((firstNonemptyBall ξ : ℝ) + 1)

theorem measurable_firstAtom : Measurable firstAtom :=
  Ginibre.Limit.RepSel.measurable_rep_of measurable_id measurable_const
    ((measurable_of_countable (fun j : ℕ => (j : ℝ) + 1)).comp measurable_firstNonemptyBall)

private theorem one_le_singleton_of_pos {ξ : Conf} {z : ℂ}
    (h : 0 < ξ.toMeasure {z}) : 1 ≤ ξ.toMeasure {z} := by
  rw [← mult_cast] at h ⊢
  exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast h : 0 < mult ξ z))

theorem firstAtom_spec {ξ : Conf} (h : ξ.toMeasure Set.univ ≠ 0) :
    1 ≤ ξ.toMeasure {firstAtom ξ} ∧
      ∀ z, 1 ≤ ξ.toMeasure {z} → firstAtom ξ = z ∨ radialLT (firstAtom ξ) z := by
  have hr := Ginibre.Limit.RepSel.rep_spec ξ 0 ((firstNonemptyBall ξ : ℝ) + 1)
    (firstNonemptyBall_spec h).1
  refine ⟨one_le_singleton_of_pos hr.1.2, fun z hz => ?_⟩
  by_cases hzB : z ∈ searchBall (firstNonemptyBall ξ)
  · have hc := hr.2 z ⟨hzB, zero_lt_one.trans_le hz⟩
    change dist (firstAtom ξ) 0 < dist z 0 ∨
      (dist (firstAtom ξ) 0 = dist z 0 ∧
        ((firstAtom ξ).re < z.re ∨ ((firstAtom ξ).re = z.re ∧ (firstAtom ξ).im ≤ z.im))) at hc
    simp only [dist_zero_right] at hc
    rcases hc with hnorm | ⟨hnorm, hre | ⟨hre, him⟩⟩
    · exact Or.inr (Or.inl hnorm)
    · exact Or.inr (Or.inr ⟨hnorm, Or.inl hre⟩)
    · rcases him.lt_or_eq with him | him
      · exact Or.inr (Or.inr ⟨hnorm, Or.inr ⟨hre, him⟩⟩)
      · exact Or.inl (Complex.ext hre him)
  · right
    left
    have hx : firstAtom ξ ∈ searchBall (firstNonemptyBall ξ) := hr.1.1
    simp only [searchBall, Metric.mem_ball, dist_zero_right] at hx hzB
    exact hx.trans_le (le_of_not_gt hzB)

/-- The configuration left after removing the first n occurrences. -/
def residue : ℕ → Conf → Conf
  | 0, ξ => ξ
  | n + 1, ξ => eraseAt (residue n ξ) (firstAtom (residue n ξ))

/-- The n-th selected position, with indexing starting at zero. -/
def labelAt (n : ℕ) (ξ : Conf) : ℂ := firstAtom (residue n ξ)

theorem measurable_residue (n : ℕ) : Measurable (residue n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    exact measurable_eraseAt.comp ((measurable_firstAtom.comp ih).prodMk ih)

theorem measurable_labelAt (n : ℕ) : Measurable (labelAt n) :=
  measurable_firstAtom.comp (measurable_residue n)

private theorem eraseAt_le (ξ : Conf) (z : ℂ) : (eraseAt ξ z).toMeasure ≤ ξ.toMeasure := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [eraseAt_apply _ _ hS]
  split
  · exact tsub_le_self
  · exact le_rfl

theorem residue_antitone (ξ : Conf) : Antitone fun n => (residue n ξ).toMeasure :=
  antitone_nat_of_succ_le fun n => eraseAt_le (residue n ξ) (labelAt n ξ)

private theorem simple_of_toMeasure_le {ξ η : Conf} (h : simple ξ) (hle : η.toMeasure ≤ ξ.toMeasure) :
    simple η := by
  intro z
  have hc := hle {z}
  rw [← mult_cast ξ, ← mult_cast η] at hc
  exact (by exact_mod_cast hc : mult η z ≤ mult ξ z).trans (h z)

theorem residue_mem_simpleInfinite {ξ : Conf} (hξ : ξ ∈ simpleInfinite) (n : ℕ) :
    residue n ξ ∈ simpleInfinite := by
  induction n with
  | zero => exact hξ
  | succ n ih =>
    refine ⟨simple_of_toMeasure_le ih.1 (eraseAt_le (residue n ξ) (labelAt n ξ)), ?_⟩
    have hn : (residue n ξ).toMeasure Set.univ ≠ 0 := by simp [ih.2]
    have hs := congrArg (fun μ : Measure ℂ => μ Set.univ)
      (eraseAt_add (residue n ξ) (labelAt n ξ) (firstAtom_spec hn).1)
    rw [Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _), ih.2] at hs
    exact (ENNReal.add_eq_top.mp hs.symm).resolve_right (by simp)

private theorem labelAt_atom {ξ : Conf} (hξ : ξ ∈ simpleInfinite) (n : ℕ) :
    1 ≤ (residue n ξ).toMeasure {labelAt n ξ} := by
  apply (firstAtom_spec ?_).1
  rw [(residue_mem_simpleInfinite hξ n).2]
  simp

private theorem residue_split {ξ : Conf} (hξ : ξ ∈ simpleInfinite) (n : ℕ) :
    (residue n ξ).toMeasure = (residue (n + 1) ξ).toMeasure + Measure.dirac (labelAt n ξ) :=
  eraseAt_add _ _ (labelAt_atom hξ n)

theorem residue_split_prefix {ξ : Conf} (hξ : ξ ∈ simpleInfinite) (m : ℕ) :
    ξ.toMeasure =
      (residue m ξ).toMeasure + ∑ i : Fin m, Measure.dirac (labelAt i.val ξ) := by
  induction m with
  | zero => simp [residue]
  | succ m ih =>
    rw [ih, residue_split hξ m, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ac_rfl

private theorem residue_erased_label {ξ : Conf} (hξ : ξ ∈ simpleInfinite) (n : ℕ) :
    (residue (n + 1) ξ).toMeasure {labelAt n ξ} = 0 := by
  have h₁ : (residue n ξ).toMeasure {labelAt n ξ} = 1 := by
    apply le_antisymm _ (labelAt_atom hξ n)
    rw [← mult_cast]
    exact_mod_cast (residue_mem_simpleInfinite hξ n).1 (labelAt n ξ)
  change (eraseAt (residue n ξ) (labelAt n ξ)).toMeasure {labelAt n ξ} = 0
  rw [eraseAt_apply _ _ (measurableSet_singleton _), ite_eq_left (labelAt_atom hξ n), h₁,
    indicator_of_mem (mem_singleton _)]
  exact tsub_self _

theorem labelAt_radialLT {ξ : Conf} (hξ : ξ ∈ simpleInfinite) {i j : ℕ} (hij : i < j) :
    radialLT (labelAt i ξ) (labelAt j ξ) := by
  have hn : (residue i ξ).toMeasure Set.univ ≠ 0 := by
    rw [(residue_mem_simpleInfinite hξ i).2]
    simp
  have hj := (labelAt_atom hξ j).trans (residue_antitone ξ hij.le _)
  refine ((firstAtom_spec hn).2 _ hj).resolve_left fun h => ?_
  change labelAt i ξ = labelAt j ξ at h
  have hzero := (residue_antitone ξ (Nat.succ_le_of_lt hij) {labelAt i ξ}).trans_eq
    (residue_erased_label hξ i)
  rw [h] at hzero
  exact not_le_of_gt zero_lt_one ((labelAt_atom hξ j).trans hzero)

theorem labelAt_injective {ξ : Conf} (hξ : ξ ∈ simpleInfinite) :
    Function.Injective (fun n => labelAt n ξ) := by
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [heq, radialLT] using labelAt_radialLT hξ hij
  · rfl
  · simpa [heq, radialLT] using labelAt_radialLT hξ hji

theorem residue_closedBall_eq_zero {ξ : Conf} (hξ : ξ ∈ simpleInfinite) {R : ℝ}
    (_hR : 0 ≤ R) {M : ℕ} (hM : ξ.toMeasure (Metric.closedBall 0 R) = (M : ℝ≥0∞)) :
    (residue M ξ).toMeasure (Metric.closedBall 0 R) = 0 := by
  let C := Metric.closedBall (0 : ℂ) R
  by_contra hn
  have hi (i : Fin M) : labelAt i.val ξ ∈ C := by
    have hne : (residue i.val ξ).toMeasure C ≠ 0 :=
      ne_of_gt ((pos_iff_ne_zero.mpr hn).trans_le (residue_antitone ξ i.isLt.le C))
    obtain ⟨z, hzC, hz⟩ :=
      (Ginibre.Limit.RepSel.toMeasure_ne_zero_iff (residue i.val ξ) C).mp hne
    have hn' : (residue i.val ξ).toMeasure Set.univ ≠ 0 := by
      rw [(residue_mem_simpleInfinite hξ i.val).2]
      simp
    rcases (firstAtom_spec hn').2 z (one_le_singleton_of_pos hz) with heq | hlt
    · change labelAt i.val ξ = z at heq
      rw [heq]
      exact hzC
    · have hnorm : ‖labelAt i.val ξ‖ ≤ ‖z‖ := hlt.elim le_of_lt (fun h => h.1.le)
      simpa only [C, Metric.mem_closedBall, dist_zero_right] using
        hnorm.trans (by simpa only [C, Metric.mem_closedBall, dist_zero_right] using hzC : ‖z‖ ≤ R)
  have hsplit := congrArg (fun μ : Measure ℂ => μ C) (residue_split_prefix hξ M)
  simp only [Measure.add_apply, Measure.finsetSum_apply,
    fun i : Fin M => Measure.dirac_apply_of_mem (hi i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_one] at hsplit
  change ξ.toMeasure C = _ at hM
  rw [hM] at hsplit
  exact hn (by
    have ht : ((M : ℝ≥0∞) + (residue M ξ).toMeasure C) = (M : ℝ≥0∞) + 0 := by
      rw [add_zero, add_comm, ← hsplit]
    exact ENNReal.add_right_inj (by simp) |>.mp ht)

theorem exists_labelAt_eq {ξ : Conf} (hξ : ξ ∈ simpleInfinite) {z : ℂ}
    (hz : 1 ≤ ξ.toMeasure {z}) : ∃ i : ℕ, labelAt i ξ = z := by
  let C := Metric.closedBall (0 : ℂ) ‖z‖
  obtain ⟨M, hM⟩ := ξ.count_nat C Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
  have hzero := residue_closedBall_eq_zero hξ (norm_nonneg z) hM
  have hsing : (residue M ξ).toMeasure {z} = 0 :=
    le_antisymm ((measure_mono (singleton_subset_iff.2 (by simp))).trans_eq hzero) bot_le
  by_contra hn
  push Not at hn
  have hsplit := congrArg (fun μ : Measure ℂ => μ {z}) (residue_split_prefix hξ M)
  simp only [Measure.add_apply, Measure.finsetSum_apply, hsing, zero_add] at hsplit
  have hsum : (∑ i : Fin M, (Measure.dirac (labelAt i.val ξ)) {z}) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : labelAt i.val ξ ∉ ({z} : Set ℂ) := hn i.val
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem hi]
  rw [hsplit, hsum] at hz
  exact not_le_of_gt zero_lt_one hz

private theorem occ_fst_injective {ξ : Conf} (hξ : simple ξ) :
    Function.Injective (fun o : Occ ξ => o.1) := by
  rintro ⟨z, i⟩ ⟨w, j⟩ heq
  change z = w at heq
  subst w
  have hi := i.isLt
  have hj := j.isLt
  have h := hξ z
  rw [show i = j from Fin.ext (by omega)]

theorem sum_labelAt_dirac_eq {ξ : Conf} (hξ : ξ ∈ simpleInfinite) :
    Measure.sum (fun i : ℕ => Measure.dirac (labelAt i ξ)) = ξ.toMeasure := by
  let f (i : ℕ) : Occ ξ :=
    ⟨labelAt i ξ, ⟨0, by
      have hi := (labelAt_atom hξ i).trans (residue_antitone ξ (Nat.zero_le i) _)
      change 1 ≤ ξ.toMeasure {labelAt i ξ} at hi
      rw [← mult_cast] at hi
      exact Nat.succ_le_iff.mp (by exact_mod_cast hi)⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => labelAt_injective hξ (congrArg Sigma.fst h), ?_⟩
    intro o
    have ho : 1 ≤ ξ.toMeasure {o.1} := by
      rw [← mult_cast]
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le o.2.val) o.2.isLt))
    obtain ⟨i, hi⟩ := exists_labelAt_eq hξ ho
    exact ⟨i, occ_fst_injective hξ.1 hi⟩
  let e := Equiv.ofBijective f hf
  rw [toMeasure_eq_sum]
  refine Measure.ext fun B hB => ?_
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  exact e.tsum_eq (fun o : Occ ξ => Measure.dirac o.1 B)

theorem measurableSet_simpleInfinite : MeasurableSet simpleInfinite :=
  measurableSet_simple.inter (measurable_count MeasurableSet.univ (measurableSet_singleton _))

theorem ae_ginInf_simpleInfinite :
    ∀ᵐ ξ ∂(ginInf : Measure Conf), ξ ∈ simpleInfinite :=
  ginibre_simple.and Ginibre.Dyn.ginInf_ae_infinite

/-- The measurable initial label on the full-measure simple infinite Ginibre carrier. -/
theorem ginInf_initialLabel :
    ∃ ℓ : ↥simpleInfinite → ℕ → ℂ,
      IsInitialLabel ℓ ∧ ∀ ξ (i j : ℕ), i < j → radialLT (ℓ ξ i) (ℓ ξ j) :=
  ⟨fun ξ n => labelAt n ξ.val,
    ⟨measurable_pi_iff.2 fun n => (measurable_labelAt n).comp measurable_subtype_coe,
      fun ξ => ⟨labelAt_injective ξ.property, sum_labelAt_dirac_eq ξ.property⟩⟩,
    fun ξ _ _ hij => labelAt_radialLT ξ.property hij⟩

/-- The conull Borel carrier, together with the pointwise initial-label contract. -/
theorem ginInf_initialLabel_endpoint :
    MeasurableSet simpleInfinite ∧
      (∀ᵐ ξ ∂(ginInf : Measure Conf), ξ ∈ simpleInfinite) ∧
      ∃ ℓ : ↥simpleInfinite → ℕ → ℂ,
        IsInitialLabel ℓ ∧ ∀ ξ (i j : ℕ), i < j → radialLT (ℓ ξ i) (ℓ ξ j) :=
  ⟨measurableSet_simpleInfinite, ae_ginInf_simpleInfinite, ginInf_initialLabel⟩

/-! Static interfaces for the initial labelled law and window counts. -/

/-- The label map on the ambient space, including its values after exhaustion. -/
def labelTotal (ξ : Conf) (i : ℕ) : ℂ := labelAt i ξ

theorem measurable_labelTotal : Measurable labelTotal :=
  measurable_pi_iff.2 measurable_labelAt

/-- The pushforward Ginibre law on initial labelled sequences. -/
def labelledGin : Measure (ℕ → ℂ) :=
  Measure.map labelTotal (ginInf : Measure Conf)

instance labelledGin_isProbabilityMeasure : IsProbabilityMeasure labelledGin where
  measure_univ := by
    rw [labelledGin, Measure.map_apply measurable_labelTotal MeasurableSet.univ, preimage_univ,
      measure_univ]

theorem tsum_labelTotal_indicator_eq {B : Set ℂ} (hB : MeasurableSet B) {ξ : Conf}
    (hξ : ξ ∈ simpleInfinite) :
    (∑' i : ℕ, B.indicator (1 : ℂ → ℝ≥0∞) (labelTotal ξ i)) = ξ.toMeasure B := by
  rw [← sum_labelAt_dirac_eq hξ, Measure.sum_apply _ hB]
  simp_rw [Measure.dirac_apply' _ hB]
  rfl

open Classical in
/-- The number of labels in B beyond the first m entries. -/
def labelTailCount (B : Set ℂ) (m : ℕ) (ξ : Conf) : ℝ≥0∞ :=
  ∑' i : ℕ, if m ≤ i ∧ labelTotal ξ i ∈ B then 1 else 0

theorem measurable_labelTailCount {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (labelTailCount B m) := by
  classical
  refine Measurable.tsum fun i => ?_
  by_cases hi : m ≤ i
  · simp only [hi, true_and, labelTotal]
    exact Measurable.ite ((measurable_labelAt i) hB) measurable_const measurable_const
  · simp [hi]

theorem labelTailCount_le_count {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) {ξ : Conf}
    (hξ : ξ ∈ simpleInfinite) : labelTailCount B m ξ ≤ ξ.toMeasure B := by
  rw [← tsum_labelTotal_indicator_eq hB hξ]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : labelTotal ξ i ∈ B
  · rw [indicator_of_mem hi]
    simp only [Pi.one_apply]
    split <;> simp
  · simp [hi]

/-- On the simple infinite carrier all labels in a bounded window appear by some finite index. -/
theorem eventually_labelTailCount_eq_zero {B : Set ℂ} (hb : Bornology.IsBounded B)
    {ξ : Conf} (hξ : ξ ∈ simpleInfinite) :
    ∀ᶠ m in atTop, labelTailCount B m ξ = 0 := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  let C := Metric.closedBall (0 : ℂ) (max R 0)
  have hBC : B ⊆ C := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := ξ.count_nat C Metric.isClosed_closedBall.measurableSet
    Metric.isBounded_closedBall
  have hzero := residue_closedBall_eq_zero hξ (le_max_right R 0) hM
  filter_upwards [eventually_ge_atTop M] with m hm
  apply ENNReal.tsum_eq_zero.2
  intro i
  apply ite_eq_right
  rintro ⟨hi, hiB⟩
  have hCi : (residue i ξ).toMeasure C ≤ 0 :=
    (residue_antitone ξ (hm.trans hi) C).trans_eq hzero
  have hsub : {labelAt i ξ} ⊆ C := singleton_subset_iff.2 (hBC hiB)
  exact not_le_of_gt zero_lt_one
    ((labelAt_atom hξ i).trans ((measure_mono hsub).trans hCi))

theorem tendsto_lintegral_labelTailCount {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    Tendsto (fun m : ℕ => ∫⁻ ξ, labelTailCount B m ξ ∂(ginInf : Measure Conf)) atTop (𝓝 0) := by
  have hfin : (∫⁻ ξ, ξ.toMeasure B ∂(ginInf : Measure Conf)) ≠ ⊤ := by
    rw [lintegral_count_ginInf hB hb]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne
  simpa only [lintegral_zero] using
    (tendsto_lintegral_of_dominated_convergence (μ := (ginInf : Measure Conf))
      (F := fun m ξ => labelTailCount B m ξ) (f := fun _ => 0)
      (fun ξ => ξ.toMeasure B) (measurable_labelTailCount hB)
      (fun m => ae_ginInf_simpleInfinite.mono fun _ hξ => labelTailCount_le_count hB m hξ)
      hfin (ae_ginInf_simpleInfinite.mono fun ξ hξ => by
        have he : (fun m => labelTailCount B m ξ) =ᶠ[atTop] (fun _ => 0) :=
          eventually_labelTailCount_eq_zero hb hξ
        exact tendsto_const_nhds.congr' he.symm))

/-- Injective sequences with finitely many entries in every bounded window. -/
def simpleLabelSequences : Set (ℕ → ℂ) :=
  {s | Function.Injective s ∧ ∀ j : ℕ, ({i : ℕ | s i ∈ searchBall j} : Set ℕ).Finite}

private theorem tsum_window_indicator (B : Set ℂ) (s : ℕ → ℂ) :
    (∑' i : ℕ, B.indicator (1 : ℂ → ℝ≥0∞) (s i)) =
      (({i : ℕ | s i ∈ B}.encard : ℕ∞) : ℝ≥0∞) := by
  rw [← Ginibre.Dyn.SectorLift.tsum_indicator_one_eq_encard]
  apply tsum_congr
  intro i
  by_cases hi : s i ∈ B <;> simp [hi]

theorem measurableSet_simpleLabelSequences : MeasurableSet simpleLabelSequences := by
  have hInj : MeasurableSet {s : ℕ → ℂ | Function.Injective s} := by
    have he : {s : ℕ → ℂ | Function.Injective s} =
        ⋂ i : ℕ, ⋂ j : ℕ, {s : ℕ → ℂ | s i = s j → i = j} := by
      ext s
      simp [Function.Injective]
    rw [he]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hi : Measurable (fun s : ℕ → ℂ => s i) := measurable_pi_apply i
      have hj : Measurable (fun s : ℕ → ℂ => s j) := measurable_pi_apply j
      convert (measurableSet_eq_fun hi hj).compl using 1
      ext s
      simp [hij]
  have he : {s : ℕ → ℂ | ∀ j : ℕ, ({i : ℕ | s i ∈ searchBall j} : Set ℕ).Finite} =
      ⋂ j : ℕ, {s : ℕ → ℂ | ({i : ℕ | s i ∈ searchBall j} : Set ℕ).Finite} := by
    ext s
    simp
  refine hInj.inter ?_
  change MeasurableSet {s : ℕ → ℂ | ∀ j : ℕ, ({i : ℕ | s i ∈ searchBall j} : Set ℕ).Finite}
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  have hEq (s : ℕ → ℂ) : ({i : ℕ | s i ∈ searchBall j} : Set ℕ).Finite ↔
      (∑' i : ℕ, (searchBall j).indicator (1 : ℂ → ℝ≥0∞) (s i)) ≠ ⊤ := by
    rw [tsum_window_indicator, ← ENat.toENNReal_top, ne_eq, ENat.toENNReal_inj, ← ne_eq]
    exact Set.encard_ne_top_iff.symm
  simp_rw [hEq]
  have hm : Measurable (fun s : ℕ → ℂ =>
      ∑' i : ℕ, (searchBall j).indicator (1 : ℂ → ℝ≥0∞) (s i)) :=
    Measurable.tsum fun i =>
      (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp (measurable_pi_apply i)
  exact (hm (measurableSet_singleton (⊤ : ℝ≥0∞))).compl

/-- Forget the labels of a locally finite injective sequence. -/
def unlabel (s : ↥simpleLabelSequences) : Conf where
  toMeasure := Measure.sum (fun i : ℕ => Measure.dirac (s.val i))
  count_nat B hB hb := by
    obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
    obtain ⟨j, hj⟩ := exists_nat_gt R
    have hsub : B ⊆ searchBall j :=
      hR.trans (Metric.ball_subset_ball (by linarith))
    have hfin : ({i : ℕ | s.val i ∈ B} : Set ℕ).Finite :=
      (s.property.2 j).subset (fun _ hi => hsub hi)
    use hfin.toFinset.card
    rw [Measure.sum_apply _ hB]
    simp_rw [Measure.dirac_apply' _ hB]
    rw [tsum_window_indicator, hfin.encard_eq_coe_toFinset_card]
    rfl

theorem measurable_unlabel : Measurable unlabel := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [unlabel, Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]
  refine Measurable.tsum fun i => ?_
  exact (measurable_const.indicator hB).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem labelTotal_mem_simpleLabelSequences {ξ : Conf} (hξ : ξ ∈ simpleInfinite) :
    labelTotal ξ ∈ simpleLabelSequences := by
  refine ⟨labelAt_injective hξ, fun j => ?_⟩
  apply Set.encard_ne_top_iff.mp
  intro hh
  have h := (tsum_labelTotal_indicator_eq (B := searchBall j)
    Metric.isOpen_ball.measurableSet hξ).symm
  rw [tsum_window_indicator, hh, ENat.toENNReal_top] at h
  exact (ξ.lt_top_of_bounded Metric.isBounded_ball).ne h

theorem unlabel_labelTotal {ξ : Conf} (hξ : ξ ∈ simpleInfinite) :
    unlabel ⟨labelTotal ξ, labelTotal_mem_simpleLabelSequences hξ⟩ = ξ :=
  Conf.ext (sum_labelAt_dirac_eq hξ)

end

end Ginibre.ConfSpace.Labeling
