import Ginibre.Conf.OccurrenceHit
import Ginibre.Limit.BadWeight
import Ginibre.Limit.Simple
import Ginibre.Finite.BadAll


























namespace Ginibre.Limit.BadEvents

open MeasureTheory Set Filter Topology Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Finite Ginibre.Rotation GinibreLimit
open Ginibre.ConfSpace.OccurrenceHit (hit measurableSet_hit isOpen_hit exists_equiv_ofTuple)
open scoped ENNReal

noncomputable section

/-! ## Definitions (spec (b)) -/

/-- F1: some representative open disk of site `i` carries no point. -/
def occBad (L : ℝ) (i : ℤ × ℤ) : Set Conf :=
  {ξ | ∃ s : Fin 3, ξ.toMeasure (BadFin.disk L i s) = 0}

/-- F3, inclusive threshold: an ordered occurrence witness of a near collision. -/
def nearLE (L d : ℝ) (a : ℂ) : Set Conf :=
  hit (NearColl.witness3 L d a) ∪ hit (NearColl.witness4 L d a)

/-- F3, strict surrogate: a witness at some threshold `b < d`. -/
def nearLT (L d : ℝ) (a : ℂ) : Set Conf :=
  ⋃ b : {b : ℝ // b < d}, nearLE L b.val a

/-- The bad-site event: an empty disk, a large weight, or a near collision. -/
def bad (L M d : ℝ) (i : ℤ × ℤ) : Set Conf :=
  occBad L i ∪ {ξ | ENNReal.ofReal M < BadWeight.wt L (BadFin.siteC L i) ξ}
    ∪ nearLE L d (BadFin.siteC L i)

/-- The three bad-site types, in `BadComb` order. -/
def F (L M d : ℝ) (t : Fin 3) (i : ℤ × ℤ) : Set Conf :=
  ![occBad L i, {ξ | ENNReal.ofReal M < BadWeight.wt L (BadFin.siteC L i) ξ},
    nearLE L d (BadFin.siteC L i)] t

theorem bad_eq_iUnion_F (L M d : ℝ) (i : ℤ × ℤ) : bad L M d i = ⋃ t, F L M d t i := by
  ext ξ
  simp only [bad, F, mem_union, mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  tauto

/-! ## Measurability -/

theorem measurableSet_occBad (L : ℝ) (i : ℤ × ℤ) : MeasurableSet (occBad L i) := by
  have h : occBad L i = ⋃ s : Fin 3, {ξ : Conf | ξ.toMeasure (BadFin.disk L i s) = 0} := by
    ext ξ; simp [occBad]
  rw [h]
  exact MeasurableSet.iUnion fun s =>
    (measurable_count (BadFin.measurableSet_disk L i s)) (measurableSet_singleton 0)

theorem measurableSet_weightBad (L M : ℝ) (a : ℂ) :
    MeasurableSet {ξ : Conf | ENNReal.ofReal M < BadWeight.wt L a ξ} :=
  measurableSet_lt measurable_const (BadWeight.measurable_wt L a)

theorem measurableSet_nearLE (L d : ℝ) (a : ℂ) : MeasurableSet (nearLE L d a) :=
  (measurableSet_hit (NearColl.measurableSet_witness3 L d a)).union
    (measurableSet_hit (NearColl.measurableSet_witness4 L d a))

theorem measurableSet_F (L M d : ℝ) (t : Fin 3) (i : ℤ × ℤ) : MeasurableSet (F L M d t i) := by
  fin_cases t
  · exact measurableSet_occBad L i
  · exact measurableSet_weightBad L M _
  · exact measurableSet_nearLE L d _

theorem measurableSet_bad (L M d : ℝ) (i : ℤ × ℤ) : MeasurableSet (bad L M d i) :=
  ((measurableSet_occBad L i).union (measurableSet_weightBad L M _)).union
    (measurableSet_nearLE L d _)

/-! ## C1: pullbacks along `ofTuple` -/

/-- Ordered occurrence hits of `ofTuple x` are exactly label injections, at every tuple
(repeated positions included). -/
theorem ofTuple_mem_hit_iff {N k : ℕ} (x : Fin N → ℂ) (A : Set (Fin k → ℂ)) :
    ofTuple x ∈ hit A ↔ ∃ ι : Fin k ↪ Fin N, x ∘ ι ∈ A := by
  obtain ⟨E, hE⟩ := exists_equiv_ofTuple x
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.trans E.symm.toEmbedding, ?_⟩
    convert he using 1
    funext j
    simp only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      tuple]
    rw [← hE, Equiv.apply_symm_apply]
  · rintro ⟨ι, hι⟩
    refine ⟨ι.trans E.toEmbedding, ?_⟩
    convert hι using 1
    funext j
    simp [tuple, hE]

/-- Public restatement of the (private) `NearColl.mem_failure_iff`. -/
theorem mem_failure_iff {N : ℕ} {L δ : ℝ} {a : ℂ} {x : Fin N → ℂ} :
    x ∈ NearColl.failure L δ a ↔
      (∃ ι : Fin 3 ↪ Fin N, x ∘ ι ∈ NearColl.witness3 L δ a) ∨
      (∃ ι : Fin 4 ↪ Fin N, x ∘ ι ∈ NearColl.witness4 L δ a) := by
  classical
  constructor
  · intro h
    simp only [NearColl.failure, NearColl.separated, mem_compl_iff, mem_ofPred_eq, not_forall,
      not_and, not_lt] at h
    obtain ⟨ι, hι, t, ht, h⟩ := h
    by_cases hj : ∃ j k : Fin 3, j ≠ k ∧ ‖rot t (x ∘ ι) j - rot t (x ∘ ι) k‖ ≤ δ
    · obtain ⟨j, k, hjk, hδ⟩ := hj
      exact Or.inl ⟨ι, hι, j, k, hjk, t, ht, hδ⟩
    · have h3 : ∀ j k : Fin 3, j ≠ k → δ < ‖rot t (x ∘ ι) j - rot t (x ∘ ι) k‖ :=
        fun j k hne => lt_of_not_ge (fun hδ => hj ⟨j, k, hne, hδ⟩)
      obtain ⟨m, hm, hma, j, hδ⟩ := h h3
      let tail : Fin 1 → Fin N := fun _ => m
      have hdis : ∀ r s, ι r ≠ tail s := fun r _ hr => hm ⟨r, hr⟩
      let e : Fin 4 ↪ Fin N := ⟨Fin.append ι tail,
        NearColl.append_injective ι.injective (fun u v _ => Subsingleton.elim u v) hdis⟩
      have hh : (fun k : Fin 3 => (x ∘ e) (Fin.castAdd 1 k)) = x ∘ ι := by
        funext k
        simp [e, Function.comp_apply]
      have hl : (x ∘ e) (Fin.natAdd 3 (0 : Fin 1)) = x m := by
        change x (Fin.append ι tail (Fin.natAdd 3 (0 : Fin 1))) = x m
        rw [Fin.append_right]
      right
      refine ⟨e, ?_⟩
      change (∀ j, ‖(fun k : Fin 3 => (x ∘ e) (Fin.castAdd 1 k)) j - a‖ < 2 * L) ∧
        ‖(x ∘ e) (Fin.natAdd 3 (0 : Fin 1)) - a‖ < 12 * L ∧
        ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha, ‖(x ∘ e) (Fin.natAdd 3 (0 : Fin 1)) -
          rot t (fun k : Fin 3 => (x ∘ e) (Fin.castAdd 1 k)) j‖ ≤ δ
      rw [hh, hl]
      exact ⟨hι, hma, j, t, ht, hδ⟩
  · rintro (⟨ι, hp, j, k, hjk, t, ht, hd⟩ | ⟨e, hp, hm, j, t, ht, hd⟩) h
    · exact (not_lt_of_ge hd) ((h ι hp t ht).1 j k hjk)
    · let ι : Fin 3 ↪ Fin N := ⟨fun k => e (Fin.castAdd 1 k),
        e.injective.comp (Fin.castAdd_injective 3 1)⟩
      let m : Fin N := e (Fin.natAdd 3 (0 : Fin 1))
      have hnot : m ∉ range ι := by
        rintro ⟨k, he⟩
        have hk := e.injective (show e (Fin.castAdd 1 k) = e (Fin.natAdd 3 (0 : Fin 1)) from he)
        have hk' := congrArg Fin.val hk
        simp at hk'
        omega
      exact (not_lt_of_ge hd) ((h ι hp t ht).2 m hnot hm j)

theorem ofTuple_preimage_nearLE {N : ℕ} (L d : ℝ) (a : ℂ) :
    ofTuple (N := N) ⁻¹' nearLE L d a = NearColl.failure L d a := by
  ext x
  rw [mem_failure_iff, mem_preimage, nearLE, mem_union, ofTuple_mem_hit_iff, ofTuple_mem_hit_iff]

theorem ofTuple_preimage_occBad {N : ℕ} (L : ℝ) (i : ℤ × ℤ) :
    ofTuple (N := N) ⁻¹' occBad L i = {x | ∃ s, ∀ j, x j ∉ BadFin.disk L i s} := by
  classical
  ext x
  simp only [mem_preimage, occBad, mem_ofPred_eq, ofTuple_toMeasure,
    conf_apply_eq_card x (BadFin.measurableSet_disk L i _), Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]

/-- The weight of a finite configuration is the finite sum of the weights. -/
theorem wt_ofTuple {N : ℕ} {L : ℝ} (hL : 0 < L) (a : ℂ) (x : Fin N → ℂ) :
    BadWeight.wt L a (ofTuple x) = ENNReal.ofReal (∑ j, wa L a (x j)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => (wa_pos L hL a (x j)).le]
  simp only [BadWeight.wt, ofTuple_toMeasure, Ginibre.Finite.conf]
  rw [lintegral_finsetSum_measure]
  simp [lintegral_dirac]

theorem ofTuple_preimage_weight {N : ℕ} {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (a : ℂ) :
    ofTuple (N := N) ⁻¹' {ξ | ENNReal.ofReal M < BadWeight.wt L a ξ} =
      {x | M < ∑ j : Fin N, wa L a (x j)} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, wt_ofTuple hL]
  rw [ENNReal.ofReal_lt_ofReal_iff']
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hM.trans_lt h⟩

/-- **C1.** Each Conf-level bad type pulls back to the exact labelled finite failure. -/
theorem ofTuple_preimage_F {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (d : ℝ) (N : ℕ) (t : Fin 3)
    (i : ℤ × ℤ) :
    ofTuple (N := N) ⁻¹' F L M d t i =
      BadFin.failure N L M (fun j => NearColl.failure L d (BadFin.siteC L j)) t i := by
  fin_cases t
  · exact ofTuple_preimage_occBad L i
  · exact ofTuple_preimage_weight hL hM _
  · exact ofTuple_preimage_nearLE L d _

/-- **C1, whole site.** The Conf bad event recovers exactly `BadAll.badSite`. -/
theorem ofTuple_preimage_bad {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (d : ℝ) (N : ℕ)
    (i : ℤ × ℤ) :
    ofTuple (N := N) ⁻¹' bad L M d i = BadAll.badSite N L M d i := by
  rw [bad_eq_iUnion_F, preimage_iUnion, BadAll.badSite]
  exact iUnion_congr fun t => ofTuple_preimage_F hL hM d N t i

/-- **C1, finite intersections** (the form consumed by the portmanteau transfer). -/
theorem ofTuple_preimage_biInter_F {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (d : ℝ) (N : ℕ)
    (t : Fin 3) (A : Finset (ℤ × ℤ)) :
    ofTuple (N := N) ⁻¹' (⋂ i ∈ A, F L M d t i) =
      ⋂ i ∈ A, BadFin.failure N L M (fun j => NearColl.failure L d (BadFin.siteC L j)) t i := by
  simp only [preimage_iInter₂, ofTuple_preimage_F hL hM d N t]

/-! ## C4: the strict near-collision surrogate -/

/-- Strict moving/moving witness. -/
def witness3LT (L d : ℝ) (a : ℂ) : Set (Fin 3 → ℂ) :=
  {p | (∀ j, ‖p j - a‖ < 2 * L) ∧
    ∃ j k : Fin 3, j ≠ k ∧ ∃ t ∈ Icc (0 : ℝ) alpha, ‖rot t p j - rot t p k‖ < d}

/-- Strict moving/fixed witness. -/
def witness4LT (L d : ℝ) (a : ℂ) : Set (Fin 4 → ℂ) :=
  {p | (∀ j : Fin 3, ‖p (Fin.castAdd 1 j) - a‖ < 2 * L) ∧ ‖p (Fin.natAdd 3 (0 : Fin 1)) - a‖ < 12 * L ∧
    ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha,
      ‖p (Fin.natAdd 3 (0 : Fin 1)) - rot t (fun k => p (Fin.castAdd 1 k)) j‖ < d}

theorem isOpen_witness3LT (L d : ℝ) (a : ℂ) : IsOpen (witness3LT L d a) := by
  have hd : IsOpen {p : Fin 3 → ℂ | ∀ j, ‖p j - a‖ < 2 * L} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const
  have hw : IsOpen {p : Fin 3 → ℂ |
      ∃ j k : Fin 3, j ≠ k ∧ ∃ t ∈ Icc (0 : ℝ) alpha, ‖rot t p j - rot t p k‖ < d} := by
    have he : {p : Fin 3 → ℂ |
        ∃ j k : Fin 3, j ≠ k ∧ ∃ t ∈ Icc (0 : ℝ) alpha, ‖rot t p j - rot t p k‖ < d} =
        ⋃ j : Fin 3, ⋃ k : Fin 3, ⋃ (_ : j ≠ k), ⋃ t ∈ Icc (0 : ℝ) alpha,
          {p : Fin 3 → ℂ | ‖rot t p j - rot t p k‖ < d} := by
      ext p; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [he]
    refine isOpen_iUnion fun j => isOpen_iUnion fun k => isOpen_iUnion fun _ =>
      isOpen_biUnion fun t _ => isOpen_lt ?_ continuous_const
    exact ((Continuous.rot_apply' continuous_const continuous_id j).sub
      (Continuous.rot_apply' continuous_const continuous_id k)).norm
  exact hd.inter hw

theorem isOpen_witness4LT (L d : ℝ) (a : ℂ) : IsOpen (witness4LT L d a) := by
  have hh : Continuous fun p : Fin 4 → ℂ => fun k : Fin 3 => p (Fin.castAdd 1 k) :=
    continuous_pi fun k => continuous_apply _
  have hz : Continuous fun p : Fin 4 → ℂ => p (Fin.natAdd 3 (0 : Fin 1)) := continuous_apply _
  have hd : IsOpen {p : Fin 4 → ℂ | ∀ j : Fin 3, ‖p (Fin.castAdd 1 j) - a‖ < 2 * L} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply _).sub continuous_const).norm continuous_const
  have hz' : IsOpen {p : Fin 4 → ℂ | ‖p (Fin.natAdd 3 (0 : Fin 1)) - a‖ < 12 * L} :=
    isOpen_lt (hz.sub continuous_const).norm continuous_const
  have hw : IsOpen {p : Fin 4 → ℂ | ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha,
      ‖p (Fin.natAdd 3 (0 : Fin 1)) - rot t (fun k => p (Fin.castAdd 1 k)) j‖ < d} := by
    have he : {p : Fin 4 → ℂ | ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha,
        ‖p (Fin.natAdd 3 (0 : Fin 1)) - rot t (fun k => p (Fin.castAdd 1 k)) j‖ < d} =
        ⋃ j : Fin 3, ⋃ t ∈ Icc (0 : ℝ) alpha, {p : Fin 4 → ℂ |
          ‖p (Fin.natAdd 3 (0 : Fin 1)) - rot t (fun k => p (Fin.castAdd 1 k)) j‖ < d} := by
      ext p; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [he]
    refine isOpen_iUnion fun j => isOpen_biUnion fun t _ => isOpen_lt ?_ continuous_const
    exact (hz.sub (Continuous.rot_apply' continuous_const hh j)).norm
  exact hd.inter (hz'.inter hw)

theorem mem_witness3LT_iff {L d : ℝ} {a : ℂ} {p : Fin 3 → ℂ} :
    p ∈ witness3LT L d a ↔ ∃ b < d, p ∈ NearColl.witness3 L b a := by
  constructor
  · rintro ⟨hp, j, k, hjk, t, ht, hlt⟩
    exact ⟨_, hlt, hp, j, k, hjk, t, ht, le_rfl⟩
  · rintro ⟨b, hb, hp, j, k, hjk, t, ht, hle⟩
    exact ⟨hp, j, k, hjk, t, ht, hle.trans_lt hb⟩

theorem mem_witness4LT_iff {L d : ℝ} {a : ℂ} {p : Fin 4 → ℂ} :
    p ∈ witness4LT L d a ↔ ∃ b < d, p ∈ NearColl.witness4 L b a := by
  constructor
  · rintro ⟨hp, hm, j, t, ht, hlt⟩
    exact ⟨_, hlt, hp, hm, j, t, ht, le_rfl⟩
  · rintro ⟨b, hb, hp, hm, j, t, ht, hle⟩
    exact ⟨hp, hm, j, t, ht, hle.trans_lt hb⟩

/-- `nearLT` is the occurrence hit of the strict witnesses. -/
theorem nearLT_eq_hit (L d : ℝ) (a : ℂ) :
    nearLT L d a = hit (witness3LT L d a) ∪ hit (witness4LT L d a) := by
  ext ξ
  simp only [nearLT, nearLE, mem_iUnion, mem_union, hit, mem_ofPred_eq, mem_witness3LT_iff,
    mem_witness4LT_iff, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨b, hb, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact Or.inl ⟨e, b, hb, he⟩
    · exact Or.inr ⟨e, b, hb, he⟩
  · rintro (⟨e, b, hb, he⟩ | ⟨e, b, hb, he⟩)
    · exact ⟨b, hb, Or.inl ⟨e, he⟩⟩
    · exact ⟨b, hb, Or.inr ⟨e, he⟩⟩

/-- **C4.** The strict near-collision event is vague-open. -/
theorem isOpen_nearLT (L d : ℝ) (a : ℂ) : IsOpen (nearLT L d a) := by
  rw [nearLT_eq_hit]
  exact (isOpen_hit (isOpen_witness3LT L d a)).union (isOpen_hit (isOpen_witness4LT L d a))

theorem measurableSet_nearLT (L d : ℝ) (a : ℂ) : MeasurableSet (nearLT L d a) :=
  (isOpen_nearLT L d a).measurableSet

theorem hit_mono {k : ℕ} {A B : Set (Fin k → ℂ)} (h : A ⊆ B) : hit A ⊆ hit B :=
  fun _ ⟨e, he⟩ => ⟨e, h he⟩

theorem nearLE_mono (L : ℝ) {d r : ℝ} (hdr : d ≤ r) (a : ℂ) : nearLE L d a ⊆ nearLE L r a := by
  refine union_subset_union (hit_mono ?_) (hit_mono ?_)
  · rintro p ⟨hp, j, k, hjk, t, ht, hle⟩
    exact ⟨hp, j, k, hjk, t, ht, hle.trans hdr⟩
  · rintro p ⟨hp, hm, j, t, ht, hle⟩
    exact ⟨hp, hm, j, t, ht, hle.trans hdr⟩

/-- **C4 sandwich, left.** -/
theorem nearLE_subset_nearLT (L : ℝ) {d r : ℝ} (hdr : d < r) (a : ℂ) :
    nearLE L d a ⊆ nearLT L r a :=
  fun _ h => mem_iUnion.2 ⟨⟨d, hdr⟩, h⟩

/-- **C4 sandwich, right.** -/
theorem nearLT_subset_nearLE (L r : ℝ) (a : ℂ) : nearLT L r a ⊆ nearLE L r a := by
  intro ξ h
  obtain ⟨⟨b, hb⟩, h⟩ := mem_iUnion.1 h
  exact nearLE_mono L hb.le a h

/-- Pullback of the strict surrogate: contained in the finite failure at the same radius. -/
theorem ofTuple_preimage_nearLT_subset {N : ℕ} (L r : ℝ) (a : ℂ) :
    ofTuple (N := N) ⁻¹' nearLT L r a ⊆ NearColl.failure L r a := by
  rw [← ofTuple_preimage_nearLE]
  exact preimage_mono (nearLT_subset_nearLE L r a)

/-! ## C2: the open surrogate of the empty-disk event -/

/-- Open surrogate for `occBad`: its interior. -/
def occBadOpen (L : ℝ) (i : ℤ × ℤ) : Set Conf := interior (occBad L i)

theorem isOpen_occBadOpen (L : ℝ) (i : ℤ × ℤ) : IsOpen (occBadOpen L i) := isOpen_interior

theorem occBadOpen_subset (L : ℝ) (i : ℤ × ℤ) : occBadOpen L i ⊆ occBad L i := interior_subset

theorem ofTuple_preimage_occBadOpen_subset {N : ℕ} (L : ℝ) (i : ℤ × ℤ) :
    ofTuple (N := N) ⁻¹' occBadOpen L i ⊆ {x | ∃ s, ∀ j, x j ∉ BadFin.disk L i s} := by
  rw [← ofTuple_preimage_occBad]
  exact preimage_mono (occBadOpen_subset L i)

/-- If the three bounding circles carry no point, an empty disk stays empty nearby. -/
theorem mem_occBadOpen_of_sphere {L : ℝ} {i : ℤ × ℤ} {ξ : Conf}
    (hS : ∀ s : Fin 3, ξ.toMeasure (Metric.sphere (BadFin.diskC L i s) (L / 5)) = 0)
    (h : ξ ∈ occBad L i) : ξ ∈ occBadOpen L i := by
  obtain ⟨s, hs⟩ := h
  rw [occBadOpen, mem_interior_iff_mem_nhds]
  filter_upwards [eventually_count_eq ξ (B := BadFin.disk L i s) subset_rfl
    Metric.ball_subset_closedBall (BadFin.measurableSet_disk L i s) (hS s)] with η hη
  exact ⟨s, hη.trans hs⟩

/-- `ginInf`-a.s., every circle is empty, so `occBadOpen` and `occBad` agree at every site. -/
theorem ae_mem_occBadOpen_iff (L : ℝ) :
    ∀ᵐ ξ ∂(ginInf : Measure Conf), ∀ i : ℤ × ℤ, ξ ∈ occBadOpen L i ↔ ξ ∈ occBad L i := by
  have hS : ∀ᵐ ξ ∂(ginInf : Measure Conf), ∀ i : ℤ × ℤ, ∀ s : Fin 3,
      ξ.toMeasure (Metric.sphere (BadFin.diskC L i s) (L / 5)) = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro s
    exact Moments.ae_sphere_null_of_tendsto (s := id) unmarked_tendsto _ _
  filter_upwards [hS] with ξ hξ i
  exact ⟨fun h => occBadOpen_subset L i h, mem_occBadOpen_of_sphere (hξ i)⟩

/-- **C2.** `occBadOpen L i =ᵐ[ginInf] occBad L i`. -/
theorem occBadOpen_ae_eq (L : ℝ) (i : ℤ × ℤ) :
    occBadOpen L i =ᵐ[(ginInf : Measure Conf)] occBad L i :=
  (ae_mem_occBadOpen_iff L).mono fun _ h => propext (h i)

/-- **C2, finite intersections.** -/
theorem biInter_occBadOpen_ae_eq (L : ℝ) (A : Finset (ℤ × ℤ)) :
    (⋂ i ∈ A, occBadOpen L i) =ᵐ[(ginInf : Measure Conf)] ⋂ i ∈ A, occBad L i :=
  (ae_mem_occBadOpen_iff L).mono fun _ h => propext (by
    simp only [mem_iInter₂]
    exact forall₂_congr fun i _ => h i)

theorem isOpen_biInter_occBadOpen (L : ℝ) (A : Finset (ℤ × ℤ)) :
    IsOpen (⋂ i ∈ A, occBadOpen L i) :=
  isOpen_biInter_finset fun i _ => isOpen_occBadOpen L i

theorem measure_biInter_occBad_eq (L : ℝ) (A : Finset (ℤ × ℤ)) :
    (ginInf : Measure Conf) (⋂ i ∈ A, occBad L i) =
      (ginInf : Measure Conf) (⋂ i ∈ A, occBadOpen L i) :=
  (measure_congr (biInter_occBadOpen_ae_eq L A)).symm

/-! ## Meaning on simple configurations -/

/-- On a simple configuration an ordered occurrence hit is an injective tuple of atoms. -/
theorem mem_hit_iff_of_simple {ξ : Conf} (hξ : Simple.simple ξ) {k : ℕ}
    (A : Set (Fin k → ℂ)) :
    ξ ∈ hit A ↔ ∃ p ∈ A, Function.Injective p ∧ ∀ j, 0 < ξ.toMeasure {p j} := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨tuple ξ e, he, fun j j' hjj => e.injective (Simple.occ_eq_of_fst_eq hξ hjj),
      fun j => ?_⟩
    rw [tuple, ← mult_cast]
    exact_mod_cast Nat.zero_lt_of_lt (e j).2.isLt
  · rintro ⟨p, hp, hinj, hpos⟩
    have hm : ∀ j, 0 < mult ξ (p j) := fun j => by
      have h := hpos j
      rw [← mult_cast] at h
      exact_mod_cast h
    refine ⟨⟨fun j => ⟨p j, ⟨0, hm j⟩⟩, fun j j' h => hinj (congrArg Sigma.fst h)⟩, ?_⟩
    exact hp

/-- `ginInf`-a.s. meaning of every occurrence hit (via `Simple.ginibre_simple`). -/
theorem ae_mem_hit_iff :
    ∀ᵐ ξ ∂(ginInf : Measure Conf), ∀ (k : ℕ) (A : Set (Fin k → ℂ)),
      ξ ∈ hit A ↔ ∃ p ∈ A, Function.Injective p ∧ ∀ j, 0 < ξ.toMeasure {p j} :=
  Simple.ginibre_simple.mono fun _ hξ _ A => mem_hit_iff_of_simple hξ A

/-! ## Public restatement of the private scalar identity `BadAll.three_mul_epsilon_cubeRoot` -/


theorem three_mul_epsilon_cubeRoot (q : ℝ) :
    3 * BadAll.epsilon q ^ ((1 : ℝ) / 3) = q ^ 676 := by
  have h : 0 ≤ q ^ 676 / 3 := by positivity
  unfold BadAll.epsilon
  calc 3 * ((q ^ 676 / 3) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)
      = 3 * (q ^ 676 / 3) ^ ((3 : ℝ) * (1 / 3)) := by
        rw [← Real.rpow_natCast (q ^ 676 / 3) (3 : ℕ), ← Real.rpow_mul h]
        norm_num
    _ = q ^ 676 := by
      rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
      ring

end

end Ginibre.Limit.BadEvents
