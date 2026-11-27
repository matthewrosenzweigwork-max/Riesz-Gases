import Ginibre.Limit.JointWeight
import Ginibre.Limit.Abstract
import Ginibre.Limit.Simple
import Ginibre.Conf.OccurrenceHit
import Ginibre.Rotation.Basic





















namespace GinibreLimit.HStat

open MeasureTheory Filter Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Rotation
open GinibreLimit.BoundedMark GinibreLimit.JointWeight
open Ginibre.ConfSpace.OccurrenceHit (hit measurableSet_hit isOpen_hit)
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-! ## The statistic `H` -/

/-- The candidate separation distances of `ξ` at scale `L` about `a`: for every ordered injection
of three occurrences in `B(a,2L)` and every angle `s ∈ [0,α]`, the distances between distinct
rotated marks, and the distances from every other occurrence in `B(a,12L)` to each rotated mark. -/
def sepVals (L : ℝ) (a : ℂ) (ξ : Conf) : Set ℝ :=
  {d | ∃ ι : Fin 3 ↪ Occ ξ, (∀ j, tuple ξ ι j ∈ Metric.ball a (2 * L)) ∧
    ∃ s ∈ Icc (0 : ℝ) alpha,
      (∃ j j' : Fin 3, j ≠ j' ∧ d = ‖rot s (tuple ξ ι) j - rot s (tuple ξ ι) j'‖) ∨
      (∃ u : Occ ξ, u ∉ range ι ∧ u.1 ∈ Metric.ball a (12 * L) ∧
        ∃ j : Fin 3, d = ‖u.1 - rot s (tuple ξ ι) j‖)}

/-- The separation statistic: the infimum of `1` and all candidate distances (`1` if none). -/
def H (L : ℝ) (a : ℂ) (ξ : Conf) : ℝ := sInf (insert 1 (sepVals L a ξ))

lemma sepVals_nonneg {L : ℝ} {a : ℂ} {ξ : Conf} {d : ℝ} (hd : d ∈ sepVals L a ξ) : 0 ≤ d := by
  obtain ⟨ι, -, s, -, ⟨j, j', -, rfl⟩ | ⟨u, -, -, j, rfl⟩⟩ := hd <;> exact norm_nonneg _

lemma bddBelow_H (L : ℝ) (a : ℂ) (ξ : Conf) : BddBelow (insert 1 (sepVals L a ξ)) :=
  ⟨0, by
    rintro d (rfl | hd)
    · exact zero_le_one
    · exact sepVals_nonneg hd⟩

theorem H_le_one (L : ℝ) (a : ℂ) (ξ : Conf) : H L a ξ ≤ 1 :=
  csInf_le (bddBelow_H L a ξ) (mem_insert _ _)

theorem H_nonneg (L : ℝ) (a : ℂ) (ξ : Conf) : 0 ≤ H L a ξ :=
  le_csInf (insert_nonempty _ _) (by
    rintro d (rfl | hd)
    · exact zero_le_one
    · exact sepVals_nonneg hd)

theorem H_le_of_mem {L : ℝ} {a : ℂ} {ξ : Conf} {d : ℝ} (hd : d ∈ sepVals L a ξ) :
    H L a ξ ≤ d :=
  csInf_le (bddBelow_H L a ξ) (mem_insert_of_mem _ hd)

theorem le_H_iff {L : ℝ} {a : ℂ} {ξ : Conf} {t : ℝ} :
    t ≤ H L a ξ ↔ t ≤ 1 ∧ ∀ d ∈ sepVals L a ξ, t ≤ d := by
  rw [H, le_csInf_iff (bddBelow_H L a ξ) (insert_nonempty _ _)]
  simp

theorem H_lt_iff {L : ℝ} {a : ℂ} {ξ : Conf} {t : ℝ} :
    H L a ξ < t ↔ 1 < t ∨ ∃ d ∈ sepVals L a ξ, d < t := by
  rw [H, csInf_lt_iff (bddBelow_H L a ξ) (insert_nonempty _ _)]
  simp

/-! ## Rotation estimates -/

lemma abs_c_le_one (s : ℝ) : |c0 s| ≤ 1 ∧ |cp s| ≤ 1 ∧ |cm s| ≤ 1 := by
  have h := c_sq s
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (c0 s), sq_nonneg (cp s), sq_nonneg (cm s), sq_nonneg (c0 s - 1),
      sq_nonneg (c0 s + 1), sq_nonneg (cp s - 1), sq_nonneg (cp s + 1), sq_nonneg (cm s - 1),
      sq_nonneg (cm s + 1)]

theorem continuous_rot_apply (s : ℝ) (j : Fin 3) : Continuous fun p : Fin 3 → ℂ => rot s p j := by
  simp_rw [rot_apply]
  fun_prop

/-- Each rotated coordinate moves by at most three times the coordinate displacement. -/
theorem norm_rot_sub_le (s : ℝ) {p q : Fin 3 → ℂ} {ε : ℝ} (h : ∀ i, ‖p i - q i‖ ≤ ε) (j : Fin 3) :
    ‖rot s p j - rot s q j‖ ≤ 3 * ε := by
  obtain ⟨h0, hp, hm⟩ := abs_c_le_one s
  have e : rot s p j - rot s q j =
      (c0 s : ℂ) * (p j - q j) + (cp s : ℂ) * (p (j + 1) - q (j + 1)) +
        (cm s : ℂ) * (p (j + 2) - q (j + 2)) := by
    rw [rot_apply, rot_apply]; ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  have b (c : ℝ) (hc : |c| ≤ 1) (i : Fin 3) : ‖(c : ℂ) * (p i - q i)‖ ≤ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c| * ‖p i - q i‖ ≤ 1 * ε := mul_le_mul hc (h i) (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  rw [e]
  calc _ ≤ ‖(c0 s : ℂ) * (p j - q j) + (cp s : ℂ) * (p (j + 1) - q (j + 1))‖ +
        ‖(cm s : ℂ) * (p (j + 2) - q (j + 2))‖ := norm_add_le _ _
    _ ≤ (‖(c0 s : ℂ) * (p j - q j)‖ + ‖(cp s : ℂ) * (p (j + 1) - q (j + 1))‖) +
        ‖(cm s : ℂ) * (p (j + 2) - q (j + 2))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (ε + ε) + ε := by gcongr <;> exact b _ ‹_› _
    _ = 3 * ε := by ring

/-! ## Open witness sets and upper semicontinuity -/

/-- Triples in `B(a,2L)` whose rotation brings two marks closer than `t` at some angle. -/
def pairWit (L : ℝ) (a : ℂ) (t : ℝ) : Set (Fin 3 → ℂ) :=
  {p | (∀ j, p j ∈ Metric.ball a (2 * L)) ∧ ∃ s ∈ Icc (0 : ℝ) alpha,
    ∃ j j' : Fin 3, j ≠ j' ∧ ‖rot s p j - rot s p j'‖ < t}

/-- Quadruples: a triple in `B(a,2L)` (coordinates `1,2,3`) and a further point in `B(a,12L)`
(coordinate `0`) closer than `t` to a rotated mark at some angle. -/
def otherWit (L : ℝ) (a : ℂ) (t : ℝ) : Set (Fin 4 → ℂ) :=
  {p | (∀ j : Fin 3, p j.succ ∈ Metric.ball a (2 * L)) ∧ p 0 ∈ Metric.ball a (12 * L) ∧
    ∃ s ∈ Icc (0 : ℝ) alpha, ∃ j : Fin 3, ‖p 0 - rot s (fun i => p i.succ) j‖ < t}

theorem isOpen_pairWit (L : ℝ) (a : ℂ) (t : ℝ) : IsOpen (pairWit L a t) := by
  have e : pairWit L a t = (⋂ j : Fin 3, (fun p : Fin 3 → ℂ => p j) ⁻¹' Metric.ball a (2 * L)) ∩
      ⋃ s ∈ Icc (0 : ℝ) alpha, ⋃ j : Fin 3, ⋃ j' : Fin 3, ⋃ (_ : j ≠ j'),
        {p : Fin 3 → ℂ | ‖rot s p j - rot s p j'‖ < t} := by
    ext p; simp [pairWit]
  rw [e]
  refine (isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (continuous_apply j)).inter
    (isOpen_biUnion fun s _ => isOpen_iUnion fun j => isOpen_iUnion fun j' =>
      isOpen_iUnion fun _ => isOpen_lt ?_ continuous_const)
  exact ((continuous_rot_apply s j).sub (continuous_rot_apply s j')).norm

theorem isOpen_otherWit (L : ℝ) (a : ℂ) (t : ℝ) : IsOpen (otherWit L a t) := by
  have hc : Continuous fun p : Fin 4 → ℂ => fun i : Fin 3 => p i.succ :=
    continuous_pi fun i => continuous_apply _
  have e : otherWit L a t =
      (⋂ j : Fin 3, (fun p : Fin 4 → ℂ => p j.succ) ⁻¹' Metric.ball a (2 * L)) ∩
      ((fun p : Fin 4 → ℂ => p 0) ⁻¹' Metric.ball a (12 * L)) ∩
      ⋃ s ∈ Icc (0 : ℝ) alpha, ⋃ j : Fin 3,
        {p : Fin 4 → ℂ | ‖p 0 - rot s (fun i => p i.succ) j‖ < t} := by
    ext p; simp [otherWit, and_assoc]
  rw [e]
  refine ((isOpen_iInter_of_finite fun j : Fin 3 =>
    Metric.isOpen_ball.preimage (continuous_apply (A := fun _ : Fin 4 => ℂ) j.succ)).inter
    (Metric.isOpen_ball.preimage (continuous_apply (A := fun _ : Fin 4 => ℂ) 0))).inter ?_
  refine isOpen_biUnion fun s _ => isOpen_iUnion fun j => ?_
  exact isOpen_lt ((continuous_apply 0).sub ((continuous_rot_apply s j).comp hc)).norm
    continuous_const

/-- Prepend an occurrence outside the range of an injection. -/
def consEmb {ξ : Conf} (ι : Fin 3 ↪ Occ ξ) (u : Occ ξ) (hu : u ∉ range ι) : Fin 4 ↪ Occ ξ :=
  ⟨fun i => Fin.cases u (fun j => ι j) i, by
    intro i i' h
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd ⟨j', h.symm⟩ hu
    | succ j =>
      induction i' using Fin.cases with
      | zero => exact absurd ⟨j, h⟩ hu
      | succ j' => simp only [Fin.cases_succ] at h; rw [ι.injective h]⟩

theorem H_lt_iff_hit {L : ℝ} {a : ℂ} {ξ : Conf} {t : ℝ} :
    H L a ξ < t ↔ 1 < t ∨ ξ ∈ hit (pairWit L a t) ∨ ξ ∈ hit (otherWit L a t) := by
  rw [H_lt_iff]
  apply or_congr_right
  constructor
  · rintro ⟨d, ⟨ι, hι, s, hs, ⟨j, j', hjj, rfl⟩ | ⟨u, hu, hu12, j, rfl⟩⟩, hdt⟩
    · exact Or.inl ⟨ι, hι, s, hs, j, j', hjj, hdt⟩
    · refine Or.inr ⟨consEmb ι u hu, fun j => ?_, hu12, s, hs, j, ?_⟩
      · exact hι j
      · exact hdt
  · rintro (⟨ι, hι, s, hs, j, j', hjj, hdt⟩ | ⟨e, he2, he12, s, hs, j, hdt⟩)
    · exact ⟨_, ⟨ι, hι, s, hs, Or.inl ⟨j, j', hjj, rfl⟩⟩, hdt⟩
    · let ι : Fin 3 ↪ Occ ξ := (Fin.succEmb 3).trans e
      have hu : e 0 ∉ range ι := by
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j (e.injective hj)
      exact ⟨_, ⟨ι, he2, s, hs, Or.inr ⟨e 0, hu, he12, j, rfl⟩⟩, hdt⟩

/-- `{H < t}` is open: `H` is upper semicontinuous. -/
theorem isOpen_H_lt (L : ℝ) (a : ℂ) (t : ℝ) : IsOpen {ξ : Conf | H L a ξ < t} := by
  have e : {ξ : Conf | H L a ξ < t} =
      {_ξ : Conf | 1 < t} ∪ (hit (pairWit L a t) ∪ hit (otherWit L a t)) := by
    ext ξ; exact H_lt_iff_hit
  rw [e]
  exact (isOpen_const).union ((isOpen_hit (isOpen_pairWit L a t)).union
    (isOpen_hit (isOpen_otherWit L a t)))

theorem upperSemicontinuous_H (L : ℝ) (a : ℂ) : UpperSemicontinuous (H L a) :=
  fun _ t ht => (isOpen_H_lt L a t).mem_nhds ht

/-- **`measurable_H`** (spec §3). -/
theorem measurable_H {L : ℝ} (_hL : 1 ≤ L) (a : ℂ) : Measurable (H L a) :=
  measurable_of_Iio fun t => (isOpen_H_lt L a t).measurableSet

/-! ## Lower semicontinuity at configurations with empty `2L`- and `12L`-circles -/

/-- Enumerate exactly the occurrences in a window represented by a finite tuple (restated from the
private `OccurrenceHit.windowEnumeration`). -/
theorem windowEnum {ξ : Conf} {D : Set ℂ} {N : ℕ} {x : Fin N → ℂ}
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

lemma norm_sub_le_three (u v w z : ℂ) : ‖u - z‖ ≤ ‖u - v‖ + ‖v - w‖ + ‖w - z‖ := by
  calc ‖u - z‖ = ‖(u - v) + (v - w) + (w - z)‖ := by ring_nf
    _ ≤ ‖(u - v) + (v - w)‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ _ := by gcongr; exact norm_add_le _ _

/-- **Deterministic transfer.**  Let the `12L`-windows of `ξ` and `η` be represented by tuples `x`
and `y` with the same index set, `‖y_i − x_i‖ ≤ ε`, and suppose an index in `B(a,2L)` for `y` is
in `B(a,2L)` for `x`.  Then every candidate distance of `η` is at least `H ξ − 6ε`. -/
theorem H_sub_le_of_window {L : ℝ} (hL : 0 ≤ L) {a : ℂ} {ξ η : Conf} {k : ℕ}
    {x y : Fin k → ℂ}
    (hx : ξ.toMeasure.restrict (Metric.closedBall a (12 * L)) = Ginibre.Finite.conf x)
    (hxin : ∀ i, x i ∈ Metric.ball a (12 * L))
    (hy : η.toMeasure.restrict (Metric.closedBall a (12 * L)) = Ginibre.Finite.conf y)
    (hyin : ∀ i, y i ∈ Metric.closedBall a (12 * L))
    {ε : ℝ} (hε : ∀ i, ‖y i - x i‖ ≤ ε)
    (h2 : ∀ i, y i ∈ Metric.ball a (2 * L) → x i ∈ Metric.ball a (2 * L)) :
    ∀ d ∈ sepVals L a η, H L a ξ - 6 * ε ≤ d := by
  have hD : MeasurableSet (Metric.closedBall a (12 * L)) := Metric.isClosed_closedBall.measurableSet
  obtain ⟨E0, hE0⟩ := windowEnum hD hx fun i => Metric.ball_subset_closedBall (hxin i)
  obtain ⟨E, hE⟩ := windowEnum hD hy hyin
  have hsub : Metric.ball a (2 * L) ⊆ Metric.closedBall a (12 * L) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  rintro d ⟨ι, hι, s, hs, hcase⟩
  let idx : Fin 3 → Fin k := fun j => E.symm ⟨ι j, hsub (hι j)⟩
  have hidx : Function.Injective idx := by
    intro j j' h
    have := congrArg (fun v => (v : {u : Occ η // u.1 ∈ Metric.closedBall a (12 * L)}).1)
      (E.symm.injective h)
    exact ι.injective this
  have hy_idx (j : Fin 3) : y (idx j) = tuple η ι j := by
    rw [← hE (idx j)]
    simp [idx, tuple]
  let ι0 : Fin 3 ↪ Occ ξ := ⟨fun j => (E0 (idx j)).1, by
    intro j j' h
    exact hidx (E0.injective (Subtype.ext h))⟩
  have hx_idx (j : Fin 3) : tuple ξ ι0 j = x (idx j) := hE0 (idx j)
  have hι0 : ∀ j, tuple ξ ι0 j ∈ Metric.ball a (2 * L) := fun j => by
    rw [hx_idx]
    exact h2 _ (by rw [hy_idx]; exact hι j)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε (idx 0))
  have hclose : ∀ i, ‖tuple η ι i - tuple ξ ι0 i‖ ≤ ε := fun i => by
    rw [← hy_idx, hx_idx]; exact hε _
  have hrot (j : Fin 3) : ‖rot s (tuple η ι) j - rot s (tuple ξ ι0) j‖ ≤ 3 * ε :=
    norm_rot_sub_le s hclose j
  rcases hcase with ⟨j, j', hjj, rfl⟩ | ⟨u, hu, hu12, j, rfl⟩
  · have hmem : ‖rot s (tuple ξ ι0) j - rot s (tuple ξ ι0) j'‖ ∈ sepVals L a ξ :=
      ⟨ι0, hι0, s, hs, Or.inl ⟨j, j', hjj, rfl⟩⟩
    have h1 := H_le_of_mem hmem
    have h3 := norm_sub_le_three (rot s (tuple ξ ι0) j) (rot s (tuple η ι) j)
      (rot s (tuple η ι) j') (rot s (tuple ξ ι0) j')
    have h4 := norm_sub_rev (rot s (tuple ξ ι0) j) (rot s (tuple η ι) j)
    linarith [hrot j, hrot j']
  · let m : Fin k := E.symm ⟨u, Metric.ball_subset_closedBall
      ((Metric.ball_subset_ball (by linarith)) hu12)⟩
    have hym : y m = u.1 := by rw [← hE m]; simp [m]
    have hu0 : (E0 m).1 ∉ range ι0 := by
      rintro ⟨j', hj'⟩
      have h1 : idx j' = m := E0.injective (Subtype.ext hj')
      have h2' := congrArg (fun v => (E v).1) h1
      simp only [idx, m, Equiv.apply_symm_apply] at h2'
      exact hu ⟨j', h2'⟩
    have hx12 : (E0 m).1.1 ∈ Metric.ball a (12 * L) := by rw [hE0 m]; exact hxin m
    have hmem : ‖(E0 m).1.1 - rot s (tuple ξ ι0) j‖ ∈ sepVals L a ξ :=
      ⟨ι0, hι0, s, hs, Or.inr ⟨(E0 m).1, hu0, hx12, j, rfl⟩⟩
    have h1 := H_le_of_mem hmem
    rw [hE0 m] at h1
    have h3 := norm_sub_le_three (x m) u.1 (rot s (tuple η ι) j) (rot s (tuple ξ ι0) j)
    have h4 : ‖x m - u.1‖ ≤ ε := by rw [← hym, norm_sub_rev]; exact hε m
    linarith [hrot j]

/-- An atom of a window tuple is charged by `ξ`. -/
lemma atom_pos_of_window {ξ : Conf} {c : ℂ} {r : ℝ} {k : ℕ} {x : Fin k → ℂ}
    (hx : ξ.toMeasure.restrict (Metric.closedBall c r) = Ginibre.Finite.conf x)
    (hin : ∀ i, x i ∈ Metric.ball c r) (i : Fin k) : ξ.toMeasure {x i} ≠ 0 := by
  classical
  rw [measure_singleton_eq_card ξ Metric.isClosed_closedBall.measurableSet hx
    (Metric.ball_subset_closedBall (hin i))]
  exact_mod_cast (Finset.card_pos.2 ⟨i, by simp⟩).ne'

/-- **Continuity of `H`** without simplicity: it suffices that `ξ` charges neither the `2L`- nor
the `12L`-circle. -/
theorem continuousAt_H_of_spheres {L : ℝ} (hL : 0 < L) {a : ℂ} {ξ : Conf}
    (h2 : ξ.toMeasure (Metric.sphere a (2 * L)) = 0)
    (h12 : ξ.toMeasure (Metric.sphere a (12 * L)) = 0) : ContinuousAt (H L a) ξ := by
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun t ht => ?_, fun t ht => (isOpen_H_lt L a t).mem_nhds ht⟩
  have h12L : (12 * L) ≠ 0 := by positivity
  obtain ⟨k, x, hx, hxin, hmatch⟩ := window_matching (ξs := id) tendsto_id a h12L
    (by rw [frontier_closedBall a h12L]; exact h12)
  have hgap : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 < |‖x i - a‖ - 2 * L| := by
    intro i _
    refine abs_pos.2 (sub_ne_zero.2 fun he => atom_pos_of_window hx hxin i ?_)
    refine measure_mono_null (Set.singleton_subset_iff.2 ?_) h2
    rw [mem_sphere_iff_norm]; exact he
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_finset Finset.univ _ hgap
  set ε := min (ρ / 2) ((H L a ξ - t) / 12) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  filter_upwards [hmatch ε hε] with η ⟨y, hy, hyin, hd⟩
  have hd' : ∀ i, ‖y i - x i‖ ≤ ε := fun i => by rw [← dist_eq_norm]; exact (hd i).le
  have hcls : ∀ i, y i ∈ Metric.ball a (2 * L) → x i ∈ Metric.ball a (2 * L) := by
    intro i hyi
    rw [mem_ball_iff_norm] at hyi ⊢
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have hg := hρle i (Finset.mem_univ i)
    rw [abs_of_nonneg (by linarith)] at hg
    have h1 : ‖x i - a‖ ≤ ‖x i - y i‖ + ‖y i - a‖ := by
      calc ‖x i - a‖ = ‖(x i - y i) + (y i - a)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖x i - y i‖ < ρ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hd i).trans_le ((min_le_left _ _).trans (by linarith))
    linarith
  have key := H_sub_le_of_window hL.le hx hxin hy hyin hd' hcls
  have h6 : 6 * ε ≤ (H L a ξ - t) / 2 := by
    have := min_le_right (ρ / 2) ((H L a ξ - t) / 12); linarith
  have hlow : (H L a ξ + t) / 2 ≤ H L a η := by
    rw [le_H_iff]
    refine ⟨by linarith [H_le_one L a ξ], fun d hd => ?_⟩
    linarith [key d hd]
  change t < H L a η
  linarith



theorem continuousAt_H {L : ℝ} {a : ℂ} {ξ : Conf} (hL : 1 ≤ L) (_hs : Simple.simple ξ)
    (h2 : ξ.toMeasure (Metric.sphere a (2 * L)) = 0)
    (h12 : ξ.toMeasure (Metric.sphere a (12 * L)) = 0) : ContinuousAt (H L a) ξ :=
  continuousAt_H_of_spheres (by linarith) h2 h12

/-! ## Disk occupancy and local constancy of counts -/

/-- The three occupancy centres `a`, `a + L`, `a + L·i`. -/
def occC (L : ℝ) (a : ℂ) : Fin 3 → ℂ := ![a, a + L, a + L * Complex.I]

/-- `occ3 L a ξ`: each open disk of radius `L/5` about `a`, `a + L`, `a + L·i` carries a point. -/
def occ3 (L : ℝ) (a : ℂ) (ξ : Conf) : Prop :=
  ∀ i : Fin 3, 0 < ξ.toMeasure (Metric.ball (occC L a i) (L / 5))

theorem occ3_iff {L : ℝ} {a : ℂ} {ξ : Conf} :
    occ3 L a ξ ↔ ∀ c ∈ ({a, a + L, a + L * Complex.I} : Set ℂ),
      0 < ξ.toMeasure (Metric.ball c (L / 5)) := by
  simp [occ3, occC, Fin.forall_fin_succ]

theorem measurableSet_occ3 (L : ℝ) (a : ℂ) : MeasurableSet {ξ : Conf | occ3 L a ξ} := by
  simp only [occ3, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_count Metric.isOpen_ball.measurableSet)

/-- Open-ball counts are locally constant at `ξ` when `ξ` does not charge the circle. -/
theorem eventually_count_ball_eq {ξ : Conf} {c : ℂ} {r : ℝ}
    (hS : ξ.toMeasure (Metric.sphere c r) = 0) :
    ∀ᶠ η in 𝓝 ξ, η.toMeasure (Metric.ball c r) = ξ.toMeasure (Metric.ball c r) :=
  eventually_count_eq ξ subset_rfl Metric.ball_subset_closedBall
    Metric.isOpen_ball.measurableSet hS

/-- **Occupancy continuity.**  If the three occupancy circles are not charged, `occ3` is locally
constant at `ξ`. -/
theorem eventually_occ3_iff {L : ℝ} {a : ℂ} {ξ : Conf}
    (hS : ∀ i : Fin 3, ξ.toMeasure (Metric.sphere (occC L a i) (L / 5)) = 0) :
    ∀ᶠ η in 𝓝 ξ, (occ3 L a η ↔ occ3 L a ξ) := by
  have h := (Filter.eventually_all (ι := Fin 3)).2 fun i => eventually_count_ball_eq (hS i)
  filter_upwards [h] with η hη
  simp only [occ3, hη]

/-- The occupancy indicator is continuous at such `ξ`. -/
theorem continuousAt_indicator_occ3 {L : ℝ} {a : ℂ} {ξ : Conf}
    (hS : ∀ i : Fin 3, ξ.toMeasure (Metric.sphere (occC L a i) (L / 5)) = 0) :
    ContinuousAt ({η : Conf | occ3 L a η}.indicator (1 : Conf → ℝ)) ξ := by
  by_cases hξ : occ3 L a ξ
  · refine (continuousAt_const (y := (1 : ℝ))).congr
      ((eventually_occ3_iff hS).mono fun η hη => ?_)
    simp [Set.indicator, hη.2 hξ]
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_occ3_iff hS).mono fun η hη => ?_)
    simp [Set.indicator, show ¬ occ3 L a η from fun h => hξ (hη.1 h)]

/-- The `4L` count is locally constant (hence continuous) where its circle is not charged. -/
theorem continuousAt_count_ball4 {L : ℝ} {a : ℂ} {ξ : Conf}
    (hS : ξ.toMeasure (Metric.sphere a (4 * L)) = 0) :
    ContinuousAt (fun η : Conf => η.toMeasure (Metric.ball a (4 * L))) ξ :=
  tendsto_const_nhds.congr' ((eventually_count_ball_eq hS).mono fun _ h => h.symm)

/-! ## Circle null sets and their transfer to the marked laws -/

/-- **`circle_null`** (spec §3). -/
theorem circle_null (κ : Option ℕ) (c : ℂ) (t : ℝ) :
    ∀ᵐ ξ ∂(law κ : Measure Conf), ξ.toMeasure (Metric.sphere c t) = 0 := by
  cases κ with
  | none => exact Moments.ae_sphere_null_of_tendsto (s := id) unmarked_tendsto c t
  | some N =>
    exact Moments.ae_sphere_null_of_tendsto (s := fun _ => N) (μ := gin N)
      tendsto_const_nhds c t

lemma measurableSet_sphere_null (c : ℂ) (t : ℝ) :
    MeasurableSet {ξ : Conf | ξ.toMeasure (Metric.sphere c t) = 0} :=
  measurable_count Metric.isClosed_sphere.measurableSet (measurableSet_singleton 0)

/-- **Null-set transfer.**  A `law κ`-a.s. measurable property holds `beta κ a r`-a.e. for the
reinserted configuration `Q y`. -/
theorem beta_ae_of_law_ae (κ : Option ℕ) (a : ℂ) (r : ℝ) {S : Set Conf} (hS : MeasurableSet S)
    (h : ∀ᵐ ξ ∂(law κ : Measure Conf), ξ ∈ S) :
    ∀ᵐ y ∂(beta κ a r : Measure MarkedThree), Q y ∈ S := by
  rw [beta_coe]
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hm : MeasurableSet {y : MarkedThree | ¬ Q y ∈ S} := (measurable_Q hS).compl
  rw [← lintegral_indicator_one hm, lintegral_Gamma _ 3 _ (measurable_one.indicator hm)]
  calc ∫⁻ ξ, ∑' ι : Fin 3 ↪ Occ ξ,
        {y : MarkedThree | ¬ Q y ∈ S}.indicator 1 (tuple ξ ι, erase ξ ι) ∂(law κ : Measure Conf)
      = ∫⁻ _ξ, 0 ∂(law κ : Measure Conf) := by
        refine lintegral_congr_ae (h.mono fun ξ hξ => ?_)
        simp [Set.indicator, Q_tuple_erase, hξ]
    _ = 0 := lintegral_zero

/-- The five source circles (`2L`, `12L` and the three occupancy circles) are not charged. -/
def circNull (L : ℝ) (a : ℂ) : Set Conf :=
  {ξ | ξ.toMeasure (Metric.sphere a (2 * L)) = 0 ∧ ξ.toMeasure (Metric.sphere a (12 * L)) = 0 ∧
    ∀ i : Fin 3, ξ.toMeasure (Metric.sphere (occC L a i) (L / 5)) = 0}

theorem measurableSet_circNull (L : ℝ) (a : ℂ) : MeasurableSet (circNull L a) := by
  have h3 : MeasurableSet {ξ : Conf | ∀ i : Fin 3,
      ξ.toMeasure (Metric.sphere (occC L a i) (L / 5)) = 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_sphere_null _ _
  exact (measurableSet_sphere_null a (2 * L)).inter ((measurableSet_sphere_null a (12 * L)).inter h3)

theorem ae_circNull (κ : Option ℕ) (L : ℝ) (a : ℂ) :
    ∀ᵐ ξ ∂(law κ : Measure Conf), ξ ∈ circNull L a := by
  have h3 : ∀ᵐ ξ ∂(law κ : Measure Conf), ∀ i : Fin 3,
      ξ.toMeasure (Metric.sphere (occC L a i) (L / 5)) = 0 :=
    ae_all_iff.2 fun i => circle_null κ _ _
  filter_upwards [circle_null κ a (2 * L), circle_null κ a (12 * L), h3] with ξ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## Continuity levels -/

/-- `M` and `δ` are continuity levels of `W` and `H` under the infinite-volume law. -/
def GoodLevels (L : ℝ) (a : ℂ) (M δ : ℝ) : Prop :=
  (ginInf : Measure Conf) {ξ | W L a ξ = M} = 0 ∧ (ginInf : Measure Conf) {ξ | H L a ξ = δ} = 0

theorem measurable_W (L : ℝ) (a : ℂ) : Measurable (W L a) :=
  (measurable_WInf L a).ennreal_toReal

/-- At most countably many weight levels carry positive `ginInf` mass. -/
theorem countable_badLevels_W (L : ℝ) (a : ℂ) :
    {M : ℝ | 0 < (ginInf : Measure Conf) {ξ | W L a ξ = M}}.Countable :=
  Measure.countable_meas_level_set_pos (measurable_W L a)

/-- At most countably many separation levels carry positive `ginInf` mass. -/
theorem countable_badLevels_H {L : ℝ} (hL : 1 ≤ L) (a : ℂ) :
    {δ : ℝ | 0 < (ginInf : Measure Conf) {ξ | H L a ξ = δ}}.Countable :=
  Measure.countable_meas_level_set_pos (measurable_H hL a)

theorem goodLevels_of_notMem {L : ℝ} {a : ℂ} {M δ : ℝ}
    (hM : M ∉ {M : ℝ | 0 < (ginInf : Measure Conf) {ξ | W L a ξ = M}})
    (hδ : δ ∉ {δ : ℝ | 0 < (ginInf : Measure Conf) {ξ | H L a ξ = δ}}) :
    GoodLevels L a M δ :=
  ⟨nonpos_iff_eq_zero.1 (not_lt.1 hM), nonpos_iff_eq_zero.1 (not_lt.1 hδ)⟩

/-- A countable set of reals misses a point of every nonempty open interval. -/
theorem exists_mem_Ioo_notMem {s : Set ℝ} (hs : s.Countable) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, z ∉ s := by
  by_contra hno
  push Not at hno
  have h0 : volume (Ioo x y) = 0 := measure_mono_null hno (hs.measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- **GoodLevels for all but countably many levels**, simultaneously for countably many centres
(e.g. all lattice sites at fixed `L`): every pair of nonempty open intervals contains admissible
levels. -/
theorem exists_goodLevels {L : ℝ} (hL : 1 ≤ L) {ι : Type*} [Countable ι] (a : ι → ℂ)
    {x y u v : ℝ} (hxy : x < y) (huv : u < v) :
    ∃ M ∈ Ioo x y, ∃ δ ∈ Ioo u v, ∀ i, GoodLevels L (a i) M δ := by
  obtain ⟨M, hM, hMs⟩ := exists_mem_Ioo_notMem
    (Set.countable_iUnion fun i => countable_badLevels_W L (a i)) hxy
  obtain ⟨δ, hδ, hδs⟩ := exists_mem_Ioo_notMem
    (Set.countable_iUnion fun i => countable_badLevels_H hL (a i)) huv
  refine ⟨M, hM, δ, hδ, fun i => goodLevels_of_notMem ?_ ?_⟩
  · exact fun h => hMs (Set.mem_iUnion.2 ⟨i, h⟩)
  · exact fun h => hδs (Set.mem_iUnion.2 ⟨i, h⟩)

/-! ## Restricted measures -/

/-- The source event: occupancy, weight at most `M`, separation above `δ`. -/
def srcSet (L : ℝ) (a : ℂ) (M δ : ℝ) : Set MarkedThree :=
  {y | occ3 L a (Q y) ∧ WInf L a (Q y) ≤ ENNReal.ofReal M ∧ δ < H L a (Q y)}

/-- The target event: at most `m` points of `Q y` in the open `B(a,4L)`. -/
def tgtSet (L : ℝ) (a : ℂ) (m : ℕ) : Set MarkedThree :=
  {y | (Q y).toMeasure (Metric.ball a (4 * L)) ≤ m}

/-- `σ κ L a M δ`: `β κ a (2L)` restricted to the source event. -/
def sigma (κ : Option ℕ) (L : ℝ) (a : ℂ) (M δ : ℝ) : FiniteMeasure MarkedThree :=
  (beta κ a (2 * L)).restrict (srcSet L a M δ)

/-- `τ κ L a m`: `β κ a (4L)` restricted to the target count event. -/
def tau (κ : Option ℕ) (L : ℝ) (a : ℂ) (m : ℕ) : FiniteMeasure MarkedThree :=
  (beta κ a (4 * L)).restrict (tgtSet L a m)

@[simp] theorem sigma_coe (κ : Option ℕ) (L : ℝ) (a : ℂ) (M δ : ℝ) :
    (sigma κ L a M δ : Measure MarkedThree) =
      (beta κ a (2 * L) : Measure MarkedThree).restrict (srcSet L a M δ) := rfl

@[simp] theorem tau_coe (κ : Option ℕ) (L : ℝ) (a : ℂ) (m : ℕ) :
    (tau κ L a m : Measure MarkedThree) =
      (beta κ a (4 * L) : Measure MarkedThree).restrict (tgtSet L a m) := rfl

theorem measurableSet_srcSet {L : ℝ} (hL : 1 ≤ L) (a : ℂ) (M δ : ℝ) :
    MeasurableSet (srcSet L a M δ) :=
  (measurable_Q (measurableSet_occ3 L a)).inter
    ((measurableSet_le ((measurable_WInf L a).comp measurable_Q) measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_H hL a).comp measurable_Q)))

theorem measurableSet_tgtSet (L : ℝ) (a : ℂ) (m : ℕ) : MeasurableSet (tgtSet L a m) :=
  measurableSet_le ((measurable_count Metric.isOpen_ball.measurableSet).comp measurable_Q)
    measurable_const

/-- **Restriction to an a.e.-locally-constant event preserves weak convergence.** -/
theorem tendsto_restrict_of_ae {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {σs : ℕ → FiniteMeasure X} {σ : FiniteMeasure X} (hσ : Tendsto σs atTop (𝓝 σ))
    {S : Set X} (hS : MeasurableSet S)
    (hloc : ∀ᵐ x ∂(σ : Measure X), ∀ᶠ x' in 𝓝 x, (x' ∈ S ↔ x ∈ S)) :
    Tendsto (fun n => (σs n).restrict S) atTop (𝓝 (σ.restrict S)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
  simp only [FiniteMeasure.restrict_measure_eq]
  simp_rw [← integral_indicator hS]
  refine tendsto_integral_of_ae_continuous hσ (F.continuous.measurable.indicator hS)
    (C := ‖F‖) (fun x => ?_) (hloc.mono fun x hx => ?_)
  · by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, ← Real.norm_eq_abs]; exact F.norm_coe_le_norm x
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact norm_nonneg _
  · by_cases hxS : x ∈ S
    · exact F.continuous.continuousAt.congr (hx.mono fun x' h =>
        (Set.indicator_of_mem (h.2 hxS) _).symm)
    · exact continuousAt_const.congr (hx.mono fun x' h =>
        (Set.indicator_of_notMem (fun h' => hxS (h.1 h')) _).symm)

/-- **`target_tendsto`** (spec §3): no level condition is needed. -/
theorem target_tendsto {L : ℝ} (hL : 1 ≤ L) (a : ℂ) (m : ℕ) :
    Tendsto (fun N => tau (some N) L a m) atTop (𝓝 (tau none L a m)) := by
  refine tendsto_restrict_of_ae (bounded_mark_tendsto a (by linarith)) (measurableSet_tgtSet L a m) ?_
  filter_upwards [beta_ae_of_law_ae none a (4 * L) (measurableSet_sphere_null a (4 * L))
    (circle_null none a (4 * L))] with y hy
  filter_upwards [continuous_Q.continuousAt.eventually (eventually_count_ball_eq hy)] with y' hy'
  simp only [tgtSet, Set.mem_ofPred_eq, hy']

/-- The joint event on marks, remainder and the real weight coordinate. -/
def srcSetW (L : ℝ) (a : ℂ) (M δ : ℝ) : Set (MarkedThree × ℝ) :=
  {p | occ3 L a (Q p.1) ∧ p.2 ≤ M ∧ δ < H L a (Q p.1)}

theorem measurableSet_srcSetW {L : ℝ} (hL : 1 ≤ L) (a : ℂ) (M δ : ℝ) :
    MeasurableSet (srcSetW L a M δ) :=
  ((measurable_Q.comp measurable_fst) (measurableSet_occ3 L a)).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_H hL a).comp (measurable_Q.comp measurable_fst))))

/-- `σ` is the first-coordinate image of the restricted joint law. -/
theorem sigma_eq_map {L : ℝ} (hL : 1 ≤ L) {M : ℝ} (hM : 0 ≤ M) (κ : Option ℕ) (a : ℂ) (δ : ℝ) :
    sigma κ L a M δ =
      (((beta κ a (2 * L)).map (liftW L a)).restrict (srcSetW L a M δ)).map Prod.fst := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.restrict_measure_eq, FiniteMeasure.toMeasure_map,
    Measure.restrict_map (measurable_liftW L a) (measurableSet_srcSetW hL a M δ),
    Measure.map_map measurable_fst (measurable_liftW L a)]
  have hid : (Prod.fst ∘ liftW L a) = id := rfl
  rw [hid, Measure.map_id, sigma_coe]
  refine Measure.restrict_congr_set ?_
  filter_upwards [beta_ae_WInf_lt_top κ (by linarith : (0 : ℝ) < L) a (2 * L)] with y hy
  apply propext
  simp only [srcSet, srcSetW, liftW, Set.mem_preimage, Set.mem_ofPred_eq, W]
  rw [ENNReal.le_ofReal_iff_toReal_le hy.ne hM]

/-- **`source_tendsto`** (spec §3), at continuity levels. -/
theorem source_tendsto {L : ℝ} (hL : 1 ≤ L) (a : ℂ) {M δ : ℝ} (hM : 0 ≤ M) (_hδ : 0 < δ)
    (_hδ1 : δ < 1) (h : GoodLevels L a M δ) :
    Tendsto (fun N => sigma (some N) L a M δ) atTop (𝓝 (sigma none L a M δ)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  simp_rw [sigma_eq_map hL hM]
  refine FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ ?_ continuous_fst
  refine tendsto_restrict_of_ae (joint_weight_tendsto hL (by linarith) a)
    (measurableSet_srcSetW hL a M δ) ?_
  -- the good set of the joint law
  have hQf : Measurable fun p : MarkedThree × ℝ => Q p.1 := measurable_Q.comp measurable_fst
  have hT : MeasurableSet
      {p : MarkedThree × ℝ | Q p.1 ∈ circNull L a ∧ p.2 ≠ M ∧ H L a (Q p.1) ≠ δ} :=
    (hQf (measurableSet_circNull L a)).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun ((measurable_H hL a).comp hQf) measurable_const).compl)
  have hlawT : ∀ᵐ ξ ∂(law none : Measure Conf),
      ξ ∈ {ξ : Conf | ξ ∈ circNull L a ∧ W L a ξ ≠ M ∧ H L a ξ ≠ δ} := by
    have h1 : (law none : Measure Conf) {ξ | W L a ξ = M} = 0 := h.1
    have h2 : (law none : Measure Conf) {ξ | H L a ξ = δ} = 0 := h.2
    have hW : ∀ᵐ ξ ∂(law none : Measure Conf), W L a ξ ≠ M := ae_iff.2 (by simpa using h1)
    have hH : ∀ᵐ ξ ∂(law none : Measure Conf), H L a ξ ≠ δ := ae_iff.2 (by simpa using h2)
    filter_upwards [ae_circNull none L a, hW, hH] with ξ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hmeasS : MeasurableSet {ξ : Conf | ξ ∈ circNull L a ∧ W L a ξ ≠ M ∧ H L a ξ ≠ δ} :=
    (measurableSet_circNull L a).inter
      ((measurableSet_eq_fun (measurable_W L a) measurable_const).compl.inter
        (measurableSet_eq_fun (measurable_H hL a) measurable_const).compl)
  have hbT : ∀ᵐ p ∂((beta none a (2 * L)).map (liftW L a) : Measure (MarkedThree × ℝ)),
      Q p.1 ∈ circNull L a ∧ p.2 ≠ M ∧ H L a (Q p.1) ≠ δ := by
    rw [FiniteMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_liftW L a).aemeasurable hT).2
      (beta_ae_of_law_ae none a (2 * L) hmeasS hlawT)
  filter_upwards [hbT] with p ⟨⟨h2, h12, hocc⟩, hw, hH⟩
  have hQc : ContinuousAt (fun p : MarkedThree × ℝ => Q p.1) p :=
    (continuous_Q.comp continuous_fst).continuousAt
  have hO := hQc.eventually (eventually_occ3_iff hocc)
  have hHc : ContinuousAt (fun p : MarkedThree × ℝ => H L a (Q p.1)) p :=
    ContinuousAt.comp (f := fun p : MarkedThree × ℝ => Q p.1) (g := H L a)
      (continuousAt_H_of_spheres hL0 h2 h12) hQc
  have hWev : ∀ᶠ p' in 𝓝 p, (p'.2 ≤ M ↔ p.2 ≤ M) := by
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hlt)] with p' hp'
      exact ⟨fun _ => hlt.le, fun _ => hp'.le⟩
    · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hgt)] with p' hp'
      exact ⟨fun h' => absurd h' (not_le.2 hp'), fun h' => absurd h' (not_le.2 hgt)⟩
  have hHev : ∀ᶠ p' in 𝓝 p, (δ < H L a (Q p'.1) ↔ δ < H L a (Q p.1)) := by
    rcases lt_or_gt_of_ne hH with hlt | hgt
    · filter_upwards [hHc.eventually (gt_mem_nhds hlt)] with p' hp'
      exact ⟨fun h' => absurd h' (not_lt.2 hp'.le), fun h' => absurd h' (not_lt.2 hlt.le)⟩
    · filter_upwards [hHc.eventually (lt_mem_nhds hgt)] with p' hp'
      exact ⟨fun _ => hgt, fun _ => hp'⟩
  filter_upwards [hO, hWev, hHev] with p' h1 h2' h3
  simp only [srcSetW, Set.mem_ofPred_eq]
  exact and_congr h1 (and_congr h2' h3)

end

end GinibreLimit.HStat
