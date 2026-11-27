import Ginibre.Limit.RestrictedTransport
import Ginibre.Limit.BadEvents
import Ginibre.Limit.IsGinUnique
import Mathlib.Data.Fin.Tuple.Embedding

/-! # The physical good site and the restricted Campbell source

All comparisons are pointwise on counting configurations, with multiplicities. The cap at
one in the separation statistic is retained even when there are no witness triples. -/

namespace GinibreLimit.GoodBridge

open MeasureTheory Set Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Rotation
open Ginibre.Finite Ginibre.Limit.BadEvents GinibreLimit.HStat GinibreLimit.JointWeight
open GinibreLimit.BoundedMark
open scoped ENNReal

private abbrev WindowTriple (L : ℝ) (a : ℂ) (ξ : Conf) :=
  {ι : Fin 3 ↪ Occ ξ // ∀ j, tuple ξ ι j ∈ Metric.ball a (2 * L)}

private abbrev WindowOther (L : ℝ) (a : ℂ) (ξ : Conf) :=
  {u : Occ ξ // u.1 ∈ Metric.ball a (12 * L)}

private theorem finite_triples (L : ℝ) (a : ℂ) (ξ : Conf) : Finite (WindowTriple L a ξ) := by
  have : Finite {u : Occ ξ // u.1 ∈ Metric.ball a (2 * L)} :=
    IsGinUnique.finite_occIn ξ measurableSet_ball Metric.isBounded_ball
  apply Finite.of_injective
    (fun (t : WindowTriple L a ξ) (j : Fin 3) =>
      (⟨t.1 j, t.2 j⟩ : {u : Occ ξ // u.1 ∈ Metric.ball a (2 * L)}))
  intro t t' h
  exact Subtype.ext (Function.Embedding.ext fun j => congrArg Subtype.val (congrFun h j))

private def pairImages (p : Fin 3 → ℂ) : Set ℝ := ⋃ (j : Fin 3) (k : Fin 3) (_ : j ≠ k),
  (fun s => ‖rot s p j - rot s p k‖) '' Icc 0 alpha

private def otherImages {L : ℝ} {a : ℂ} {ξ : Conf} (t : WindowTriple L a ξ) : Set ℝ :=
  ⋃ (u : WindowOther L a ξ) (_ : u.1 ∉ range t.1) (j : Fin 3),
    (fun s => ‖u.1.1 - rot s (tuple ξ t.1) j‖) '' Icc 0 alpha

private theorem sepVals_eq_union (L : ℝ) (a : ℂ) (ξ : Conf) :
    sepVals L a ξ = ⋃ t : WindowTriple L a ξ, pairImages (tuple ξ t.1) ∪ otherImages t := by
  ext d
  simp only [pairImages, otherImages, mem_iUnion, mem_union, mem_image]
  constructor
  · rintro ⟨ι, hι, s, hs, ⟨j, k, hjk, rfl⟩ | ⟨u, hu, hub, j, rfl⟩⟩
    · exact ⟨⟨ι, hι⟩, Or.inl ⟨j, k, hjk, s, hs, rfl⟩⟩
    · exact ⟨⟨ι, hι⟩, Or.inr ⟨⟨u, hub⟩, hu, j, s, hs, rfl⟩⟩
  · rintro ⟨t, ⟨j, k, hjk, s, hs, rfl⟩ | ⟨u, hu, j, s, hs, rfl⟩⟩
    · exact ⟨t.1, t.2, s, hs, Or.inl ⟨j, k, hjk, rfl⟩⟩
    · exact ⟨t.1, t.2, s, hs, Or.inr ⟨u.1, hu, u.2, j, rfl⟩⟩

private theorem rot_continuous_angle (p : Fin 3 → ℂ) (j : Fin 3) :
    Continuous fun s : ℝ => rot s p j :=
  Continuous.rot_apply' (f := id) (g := fun _ : ℝ => p) continuous_id continuous_const j

private theorem compact_pairImages (p : Fin 3 → ℂ) : IsCompact (pairImages p) := by
  unfold pairImages
  refine isCompact_iUnion fun j => isCompact_iUnion fun k => isCompact_iUnion fun _ => ?_
  exact isCompact_Icc.image ((rot_continuous_angle p j).sub (rot_continuous_angle p k)).norm

private theorem compact_otherImages {L : ℝ} {a : ℂ} {ξ : Conf} (t : WindowTriple L a ξ) :
    IsCompact (otherImages t) := by
  have : Finite (WindowOther L a ξ) := IsGinUnique.finite_occIn ξ measurableSet_ball Metric.isBounded_ball
  unfold otherImages
  refine isCompact_iUnion fun u => isCompact_iUnion fun _ => isCompact_iUnion fun j => ?_
  exact isCompact_Icc.image (continuous_const.sub (rot_continuous_angle (tuple ξ t.1) j)).norm

/-- Bounded windows give finitely many choices of occurrences. For each choice, varying
the rotation angle gives a compact set of distances. -/
theorem isCompact_sepVals (L : ℝ) (a : ℂ) (ξ : Conf) : IsCompact (sepVals L a ξ) := by
  have : Finite (WindowTriple L a ξ) := finite_triples L a ξ
  rw [sepVals_eq_union]
  exact isCompact_iUnion fun t => (compact_pairImages _).union (compact_otherImages t)

theorem isCompact_insert_sepVals (L : ℝ) (a : ℂ) (ξ : Conf) :
    IsCompact (insert 1 (sepVals L a ξ)) := (isCompact_sepVals L a ξ).insert 1

theorem H_mem_insert_sepVals (L : ℝ) (a : ℂ) (ξ : Conf) :
    H L a ξ ∈ insert 1 (sepVals L a ξ) :=
  (isCompact_insert_sepVals L a ξ).sInf_mem (insert_nonempty _ _)

theorem lt_H_iff {L δ : ℝ} {a : ℂ} {ξ : Conf} :
    δ < H L a ξ ↔ δ < 1 ∧ ∀ d ∈ sepVals L a ξ, δ < d := by
  constructor
  · intro h
    exact ⟨h.trans_le (H_le_one ..), fun _ hd => h.trans_le (H_le_of_mem hd)⟩
  · rintro ⟨hc, hall⟩
    rcases H_mem_insert_sepVals L a ξ with he | hd
    · exact he.symm ▸ hc
    · exact hall _ hd

/-- The fourth occurrence is the final coordinate of the four-point witness, outside
the ordered moving triple. Injectivity concerns occurrences even when positions coincide. -/
theorem mem_nearLE_iff {L δ : ℝ} {a : ℂ} {ξ : Conf} :
    ξ ∈ nearLE L δ a ↔ ∃ d ∈ sepVals L a ξ, d ≤ δ := by
  constructor
  · rintro (⟨ι, hp, j, k, hjk, s, hs, hd⟩ | ⟨e, hp, hm, j, s, hs, hd⟩)
    · exact ⟨_, ⟨ι, by simpa [Metric.mem_ball, dist_eq_norm] using hp,
        s, hs, Or.inl ⟨j, k, hjk, rfl⟩⟩, hd⟩
    · let ι : Fin 3 ↪ Occ ξ := ⟨fun k => e (Fin.castAdd 1 k),
          e.injective.comp (Fin.castAdd_injective 3 1)⟩
      let u := e (Fin.natAdd 3 (0 : Fin 1))
      have hu : u ∉ range ι := by
        rintro ⟨k, he⟩
        have hk := congrArg Fin.val (e.injective
          (show e (Fin.castAdd 1 k) = e (Fin.natAdd 3 (0 : Fin 1)) from he))
        simp at hk
        omega
      refine ⟨_, ⟨ι, ?_, s, hs, Or.inr ⟨u, hu, ?_, j, rfl⟩⟩, hd⟩
      · intro k
        rw [Metric.mem_ball, dist_eq_norm]
        exact hp k
      · rw [Metric.mem_ball, dist_eq_norm]
        exact hm
  · rintro ⟨d, ⟨ι, hp, s, hs, ⟨j, k, hjk, rfl⟩ | ⟨u, hu, hub, j, rfl⟩⟩, hd⟩
    · exact Or.inl ⟨ι, by simpa [Metric.mem_ball, dist_eq_norm] using hp,
        j, k, hjk, s, hs, hd⟩
    · let e := Fin.Embedding.snoc ι hu
      have hh : (fun k : Fin 3 => tuple ξ e (Fin.castAdd 1 k)) = tuple ξ ι := by
        funext k
        exact congrArg Sigma.fst (Fin.Embedding.snoc_castSucc (i := k) (ha := hu))
      have hl : tuple ξ e (Fin.natAdd 3 (0 : Fin 1)) = u.1 :=
        congrArg Sigma.fst (Fin.Embedding.snoc_last (ha := hu))
      refine Or.inr ⟨e, ?_⟩
      change (∀ k, ‖(fun r : Fin 3 => tuple ξ e (Fin.castAdd 1 r)) k - a‖ < 2 * L) ∧
        ‖tuple ξ e (Fin.natAdd 3 (0 : Fin 1)) - a‖ < 12 * L ∧
        ∃ j : Fin 3, ∃ s ∈ Icc (0 : ℝ) alpha, ‖tuple ξ e (Fin.natAdd 3 (0 : Fin 1)) -
          rot s (fun r : Fin 3 => tuple ξ e (Fin.castAdd 1 r)) j‖ ≤ δ
      rw [hh, hl]
      exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hp,
        by simpa [Metric.mem_ball, dist_eq_norm] using hub, j, s, hs, hd⟩

theorem mem_nearLT_iff {L δ : ℝ} {a : ℂ} {ξ : Conf} :
    ξ ∈ nearLT L δ a ↔ ∃ d ∈ sepVals L a ξ, d < δ := by
  simp only [nearLT, mem_iUnion, mem_nearLE_iff]
  exact ⟨fun ⟨b, d, hd, hdb⟩ => ⟨d, hd, hdb.trans_lt b.2⟩,
    fun ⟨d, hd, hdδ⟩ => ⟨⟨d, hdδ⟩, d, hd, le_rfl⟩⟩

theorem notMem_nearLE_iff {L δ : ℝ} {a : ℂ} {ξ : Conf} (hδ : δ < 1) :
    ξ ∉ nearLE L δ a ↔ δ < H L a ξ := by
  simp [lt_H_iff, mem_nearLE_iff, hδ]

theorem notMem_occBad_iff {L : ℝ} {i : ℤ × ℤ} {ξ : Conf} :
    ξ ∉ occBad L i ↔ occ3 L (BadFin.siteC L i) ξ := by
  have h (s : Fin 3) : BadFin.diskC L i s = occC L (BadFin.siteC L i) s := by
    fin_cases s <;> simp [BadFin.diskC, occC]
  simp [occBad, occ3, BadFin.disk, h, pos_iff_ne_zero]

theorem notMem_bad_iff {L M δ : ℝ} {i : ℤ × ℤ} {ξ : Conf} (hδ : δ < 1) :
    ξ ∉ bad L M δ i ↔ occ3 L (BadFin.siteC L i) ξ ∧
      WInf L (BadFin.siteC L i) ξ ≤ ENNReal.ofReal M ∧ δ < H L (BadFin.siteC L i) ξ := by
  simp only [bad, mem_union, mem_ofPred_eq, not_or, not_lt, notMem_occBad_iff,
    notMem_nearLE_iff hδ, and_assoc]
  rfl

theorem mem_srcSet_iff {L M δ : ℝ} {i : ℤ × ℤ} {y : MarkedThree} (hδ : δ < 1) :
    y ∈ srcSet L (BadFin.siteC L i) M δ ↔ Q y ∉ bad L M δ i :=
  (notMem_bad_iff hδ).symm

/-- The mark-window condition belongs to the bounded Campbell measure. The source test
itself depends only on the full reinserted configuration. -/
theorem tuple_erase_mem_srcSet_iff {L M δ : ℝ} {i : ℤ × ℤ} {ξ : Conf}
    (ι : Fin 3 ↪ Occ ξ) (hδ : δ < 1) :
    (tuple ξ ι, erase ξ ι) ∈ srcSet L (BadFin.siteC L i) M δ ↔ ξ ∉ bad L M δ i := by
  rw [mem_srcSet_iff hδ, Q_tuple_erase]

/-- Converse of the finite pullback: both the mark window and the source test are recovered. -/
theorem hmap_mem_src_of_goodP0A {n : ℕ} {L M δ : ℝ} (hL : 0 < L) (hδ : δ < 1)
    {a : ℂ} {q : P3 n} (hg : q ∈ goodP0A n L δ M a) :
    (∀ j, (RTrans.hmap n q).1 j ∈ Metric.ball a (2 * L)) ∧
      RTrans.hmap n q ∈ srcSet L a M δ := by
  classical
  obtain ⟨⟨⟨hp, hw⟩, ho⟩, hs⟩ := hg
  refine ⟨fun j => by simpa [RTrans.hmap, Metric.mem_ball, dist_eq_norm] using hp j, ?_⟩
  change occ3 L a (Q _) ∧ WInf L a (Q _) ≤ _ ∧ δ < H L a (Q _)
  rw [RTrans.Q_hmap]
  let x := Fin.append q.1 q.2
  refine ⟨occ3_iff.2 (fun c hc => ?_), ?_, (notMem_nearLE_iff hδ).1 ?_⟩
  · obtain ⟨j, hj⟩ := ho c hc
    rw [ofTuple_toMeasure, conf_apply_eq_card x measurableSet_ball]
    exact_mod_cast Finset.card_pos.mpr (show (Finset.univ.filter
      (fun k => x k ∈ Metric.ball c (L / 5))).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Metric.mem_ball, dist_eq_norm, x] using hj⟩⟩)
  · rw [RTrans.WInf_ofTuple, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => (wa_pos L hL a _).le)]
    exact ENNReal.ofReal_le_ofReal hw
  · change x ∉ ofTuple ⁻¹' nearLE L δ a
    rw [ofTuple_preimage_nearLE]
    exact fun h => h hs

end GinibreLimit.GoodBridge
