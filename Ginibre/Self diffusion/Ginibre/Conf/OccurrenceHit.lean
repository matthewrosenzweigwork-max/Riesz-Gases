import Ginibre.Conf.Campbell

/-! # Open and measurable hits by ordered occurrences

An injection chooses separate occurrences even when some of their positions coincide.
Finite-window matching transports such a choice to nearby configurations.
-/

namespace Ginibre.ConfSpace.OccurrenceHit

open MeasureTheory Filter Set Topology Campbell
open scoped ENNReal

/-- Configurations containing an ordered occurrence tuple with positions in `A`. -/
def hit {k : ℕ} (A : Set (Fin k → ℂ)) : Set Conf :=
  {ξ | ∃ e : Fin k ↪ Occ ξ, tuple ξ e ∈ A}

theorem measurableSet_hit {k : ℕ} {A : Set (Fin k → ℂ)} (hA : MeasurableSet A) :
    MeasurableSet (hit A) := by
  classical
  let F (q : (Fin k → ℂ) × Conf) : ℝ≥0∞ := A.indicator 1 q.1
  have hm : Measurable F := (measurable_one.indicator hA).comp measurable_fst
  have he : hit A = {ξ : Conf | (∑' e : Fin k ↪ Occ ξ, F (tuple ξ e, erase ξ e)) ≠ 0} := by
    ext ξ
    simp [hit, ENNReal.tsum_eq_zero, F, Set.indicator]
  rw [he]
  exact (measurable_occSum k hm) (measurableSet_singleton 0).compl

/-- Enumerate precisely the occurrences in a window represented by a finite tuple. -/
private theorem windowEnumeration {ξ : Conf} {D : Set ℂ} {N : ℕ} {x : Fin N → ℂ}
    (hD : MeasurableSet D) (hx : ξ.toMeasure.restrict D = Ginibre.Finite.conf x)
    (hin : ∀ j, x j ∈ D) :
    ∃ E : Fin N ≃ {u : Occ ξ // u.1 ∈ D}, ∀ j, (E j).1.1 = x j := by
  classical
  let pos (j : Fin N) : D := ⟨x j, hin j⟩
  have fiber (z : D) : Nonempty ({j : Fin N // pos j = z} ≃ Fin (mult ξ z)) := by
    have h := measure_singleton_eq_card ξ hD hx z.property
    rw [← mult_cast] at h
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_fin]
    simpa [pos, Subtype.ext_iff] using (Nat.cast_injective (R := ℝ≥0∞) h.symm)
  let unpack : (Σ z : D, Fin (mult ξ z)) ≃ {u : Occ ξ // u.1 ∈ D} :=
    { toFun := fun ⟨z, j⟩ => ⟨⟨z.1, j⟩, z.2⟩
      invFun := fun ⟨⟨z, j⟩, hz⟩ => ⟨⟨z, hz⟩, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨((Equiv.sigmaFiberEquiv pos).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiber z).some)).trans unpack, fun _ => rfl⟩

/-- Forgetting finite labels preserves every occurrence and its position. -/
theorem exists_equiv_ofTuple {N : ℕ} (x : Fin N → ℂ) :
    ∃ E : Fin N ≃ Occ (ofTuple x), ∀ j, (E j).1 = x j := by
  obtain ⟨E, hE⟩ := windowEnumeration (ξ := ofTuple x) (D := Set.univ)
    MeasurableSet.univ (by rw [Measure.restrict_univ, ofTuple_toMeasure]) (fun _ => trivial)
  exact ⟨E.trans (Equiv.Set.univ _), hE⟩

/-- A closed ball whose boundary is empty of atoms and which contains the selected marks. -/
private theorem exists_matching_ball {k : ℕ} (ξ : Conf) (p : Fin k → ℂ) :
    ∃ r > 0, ξ.toMeasure (frontier (Metric.closedBall 0 r)) = 0 ∧
      ∀ j, p j ∈ Metric.closedBall 0 r := by
  obtain ⟨R, hR⟩ := (Set.finite_range p).isBounded.subset_ball (0 : ℂ)
  let s := max R 0
  obtain ⟨r, hr, hle⟩ := exists_outer ξ 0 s
  have hpos : 0 < r := (le_max_right R 0).trans_lt hr
  have hnull : ξ.toMeasure (Metric.closedBall 0 r \ Metric.closedBall 0 s) = 0 := by
    rw [measure_sdiff (Metric.closedBall_subset_closedBall hr.le)
      Metric.isClosed_closedBall.nullMeasurableSet (ξ.lt_top_of_bounded Metric.isBounded_closedBall).ne]
    exact tsub_eq_zero_of_le hle
  refine ⟨r, hpos, ?_, fun j => Metric.ball_subset_closedBall
    (Metric.ball_subset_ball ((le_max_left R 0).trans hr.le) (hR ⟨j, rfl⟩))⟩
  rw [frontier_closedBall (0 : ℂ) hpos.ne']
  apply measure_mono_null _ hnull
  intro z hz
  exact ⟨Metric.sphere_subset_closedBall hz, fun hs => hr.not_ge
    ((Metric.mem_sphere.1 hz) ▸ Metric.mem_closedBall.1 hs)⟩

/-- Open position tests give open hits, including at configurations with multiple atoms. -/
theorem isOpen_hit {k : ℕ} {A : Set (Fin k → ℂ)} (hA : IsOpen A) : IsOpen (hit A) := by
  classical
  apply isOpen_iff_mem_nhds.2
  rintro ξ ⟨e, he⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds he)
  obtain ⟨r, hr, hboundary, hinside⟩ := exists_matching_ball ξ (tuple ξ e)
  obtain ⟨n, a, ha, haIn, hmatch⟩ :=
    window_matching (ξs := id) tendsto_id 0 hr.ne' hboundary
  obtain ⟨E, hE⟩ := windowEnumeration Metric.isClosed_closedBall.measurableSet ha
    (fun j => Metric.ball_subset_closedBall (haIn j))
  let localMarks : Fin k ↪ {u : Occ ξ // u.1 ∈ Metric.closedBall 0 r} :=
    ⟨fun j => ⟨e j, hinside j⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  let slots := localMarks.trans E.symm.toEmbedding
  have hslots (j : Fin k) : a (slots j) = tuple ξ e j := by
    rw [← hE]
    change (E (E.symm (localMarks j))).1.1 = _
    rw [E.apply_symm_apply]
    rfl
  filter_upwards [hmatch ε hε] with η ⟨b, hb, hbIn, hdist⟩
  obtain ⟨E', hE'⟩ := windowEnumeration Metric.isClosed_closedBall.measurableSet hb hbIn
  let e' := (slots.trans E'.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨e', hball (Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun j => ?_))⟩
  change dist (E' (slots j)).1.1 (tuple ξ e j) < ε
  rw [hE', ← hslots]
  exact hdist (slots j)

end Ginibre.ConfSpace.OccurrenceHit
