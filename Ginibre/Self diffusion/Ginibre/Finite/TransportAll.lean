import Ginibre.Finite.Transport


















namespace Ginibre.Finite

open MeasureTheory Finset Ginibre.Rotation Topology
open scoped ENNReal

noncomputable section

/-! ## 1. The cyclic reduction -/

lemma alpha_pos : 0 < alpha := by unfold alpha; positivity

/-- `O_{-α}` is the inverse cyclic shift. -/
lemma rot_neg_alpha (p : Fin 3 → ℂ) : rot (-alpha) p = fun j => p (j + 2) := by
  have h : cyc (rot (-alpha) p) = p := by
    rw [← rot_alpha, ← rot_add, add_neg_cancel, rot_zero]
  funext j
  have := congrFun h (j + 2)
  simp only [cyc, fin3_add_two_add_one] at this
  exact this

/-- **`O_{kα}` permutes the labels**, for every integer `k`. -/
theorem rot_int_mul_alpha (k : ℤ) :
    ∃ e : Equiv.Perm (Fin 3), ∀ p : Fin 3 → ℂ, rot (k * alpha) p = p ∘ e := by
  induction k using Int.induction_on with
  | zero => exact ⟨1, fun p => by simp [rot_zero]⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    simp only [Int.cast_natCast] at he
    refine ⟨e.trans (Equiv.addRight 1), fun p => ?_⟩
    have : ((k + 1 : ℤ) : ℝ) * alpha = k * alpha + alpha := by push_cast; ring
    rw [this, rot_add, rot_alpha, he]
    rfl
  | pred k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (Equiv.addRight 2), fun p => ?_⟩
    have : ((-(k : ℤ) - 1 : ℤ) : ℝ) * alpha = (-(k : ℤ) : ℤ) * alpha + -alpha := by push_cast; ring
    rw [this, rot_add, rot_neg_alpha, he]
    rfl

/-- Every real angle is `kα + t` with `k ∈ ℤ` and `t ∈ [0, α]`. -/
lemma exists_int_mul_alpha_add (s : ℝ) :
    ∃ (k : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) alpha ∧ s = t + k * alpha := by
  refine ⟨⌊s / alpha⌋, s - ⌊s / alpha⌋ * alpha, ⟨?_, ?_⟩, by ring⟩
  · have h := Int.floor_le (s / alpha)
    have := (le_div_iff₀ alpha_pos).1 h
    linarith
  · have h := Int.lt_floor_add_one (s / alpha)
    have := (div_lt_iff₀ alpha_pos).1 h
    linarith


theorem goodP0A_subset_goodAt_all (n : ℕ) (L δ M : ℝ) (a : ℂ) (s : ℝ) :
    goodP0A n L δ M a ⊆ goodAt n L δ M a s := by
  rintro q ⟨⟨⟨hpos, hW⟩, -⟩, hsep⟩
  refine ⟨⟨hpos, hW⟩, ?_⟩
  obtain ⟨k, t, ht, rfl⟩ := exists_int_mul_alpha_add s
  obtain ⟨e, he⟩ := rot_int_mul_alpha k
  set ι₀ := Fin.castLEEmb (Nat.le_add_right 3 n)
  set ι : Fin 3 ↪ Fin (3 + n) := e.toEmbedding.trans ι₀
  have hcomp0 : Fin.append q.1 q.2 ∘ ι₀ = q.1 := append_comp_castLEEmb q.1 q.2
  have hcomp : Fin.append q.1 q.2 ∘ ι = q.1 ∘ e := by
    funext j
    have := congrFun hcomp0 (e j)
    simpa [ι] using this
  have hrot : rot (t + k * alpha) q.1 = rot t (Fin.append q.1 q.2 ∘ ι) := by
    rw [rot_add, he, hcomp]
  have hι : ∀ j, ‖Fin.append q.1 q.2 (ι j) - a‖ < 2 * L := fun j => by
    have := congrFun hcomp j
    simp only [Function.comp_apply] at this
    rw [this]; exact hpos (e j)
  obtain ⟨h1, h2⟩ := hsep ι hι t ht
  refine ⟨fun j j' hjj' => ?_, fun m j hm => ?_⟩
  · rw [hrot]; exact h1 j j' hjj'
  · have hnot : Fin.natAdd 3 m ∉ Set.range ι := by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp [ι, ι₀] at this
      omega
    have := h2 (Fin.natAdd 3 m) hnot (by simpa using hm) j
    rw [hrot]
    simpa using this


theorem transport_le_P0A_all (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ) (s : ℝ) :
    Measure.map (Phi n s) ((campbell3 n).restrict (goodP0A n L δ M a)) ≤
      ENNReal.ofReal (R0 L δ M) • (campbell3 n).restrict (retSet n L M a) :=
  (Measure.map_mono (Measure.restrict_mono_set _ (goodP0A_subset_goodAt_all n L δ M a s))
    (measurable_Phi n s)).trans (transport_le n hL hδ a s)



/-- Tube lemma form: for compact `K` and jointly continuous `h`, `{x | ∀ y ∈ K, δ < h x y}` is
open. -/
lemma isOpen_setOf_forall_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {h : X → Y → ℝ}
    (hh : Continuous fun z : X × Y => h z.1 z.2) (δ : ℝ) :
    IsOpen {x | ∀ y ∈ K, δ < h x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hU : IsOpen {z : X × Y | δ < h z.1 z.2} := isOpen_lt continuous_const hh
  exact hK.eventually_forall_of_forall_eventually fun y hy => hU.mem_nhds (hx₀ y hy)

lemma continuous_rot_apply (j : Fin 3) :
    Continuous fun z : ℝ × (Fin 3 → ℂ) => rot z.1 z.2 j := by
  simp_rw [rot_apply]
  unfold c0 cp cm
  fun_prop

lemma continuous_append_apply (n : ℕ) (m : Fin (3 + n)) :
    Continuous fun q : P3 n => Fin.append q.1 q.2 m := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) m
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

lemma Continuous.rot_apply' {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Fin 3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (j : Fin 3) :
    Continuous fun x => rot (f x) (g x) j := by
  simp_rw [rot_apply]
  have hgj : ∀ i, Continuous fun x => g x i := fun i => (continuous_apply i).comp hg
  unfold c0 cp cm
  fun_prop

lemma continuous_rot_comp (n : ℕ) (ι : Fin 3 ↪ Fin (3 + n)) (j : Fin 3) :
    Continuous fun z : P3 n × ℝ => rot z.2 (Fin.append z.1.1 z.1.2 ∘ ι) j :=
  Continuous.rot_apply' (f := fun z : P3 n × ℝ => z.2)
    (g := fun z : P3 n × ℝ => Fin.append z.1.1 z.1.2 ∘ ι) continuous_snd
    (continuous_pi fun i => (continuous_append_apply n (ι i)).comp continuous_fst) j

lemma measurable_forall_Icc (n : ℕ) {h : P3 n → ℝ → ℝ}
    (hh : Continuous fun z : P3 n × ℝ => h z.1 z.2) (δ : ℝ) :
    Measurable fun q : P3 n => ∀ t ∈ Set.Icc (0 : ℝ) alpha, δ < h q t :=
  measurableSet_setOfPred.1
    (isOpen_setOf_forall_lt isCompact_Icc hh δ).measurableSet

/-- Quantifier swap: the angle quantifier is pushed inside the label quantifiers. -/
lemma sepAll_iff (n : ℕ) (L δ : ℝ) (a : ℂ) (q : P3 n) (ι : Fin 3 ↪ Fin (3 + n)) :
    (∀ t ∈ Set.Icc (0 : ℝ) alpha,
      (∀ j j' : Fin 3, j ≠ j' →
        δ < ‖rot t (Fin.append q.1 q.2 ∘ ι) j - rot t (Fin.append q.1 q.2 ∘ ι) j'‖) ∧
      ∀ m : Fin (3 + n), m ∉ Set.range ι → ‖Fin.append q.1 q.2 m - a‖ < 12 * L →
        ∀ j, δ < ‖Fin.append q.1 q.2 m - rot t (Fin.append q.1 q.2 ∘ ι) j‖) ↔
    (∀ j j' : Fin 3, j ≠ j' → ∀ t ∈ Set.Icc (0 : ℝ) alpha,
        δ < ‖rot t (Fin.append q.1 q.2 ∘ ι) j - rot t (Fin.append q.1 q.2 ∘ ι) j'‖) ∧
      ∀ m : Fin (3 + n), m ∉ Set.range ι → ‖Fin.append q.1 q.2 m - a‖ < 12 * L →
        ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) alpha,
          δ < ‖Fin.append q.1 q.2 m - rot t (Fin.append q.1 q.2 ∘ ι) j‖ := by
  constructor
  · intro h
    exact ⟨fun j j' hjj' t ht => (h t ht).1 j j' hjj',
      fun m hm hm' j t ht => (h t ht).2 m hm hm' j⟩
  · rintro ⟨h1, h2⟩ t ht
    exact ⟨fun j j' hjj' => h1 j j' hjj' t ht, fun m hm hm' j => h2 m hm hm' j t ht⟩

theorem measurableSet_sepAllSet (n : ℕ) (L δ : ℝ) (a : ℂ) :
    MeasurableSet (sepAllSet n L δ a) := by
  have hset : sepAllSet n L δ a = {q | ∀ ι : Fin 3 ↪ Fin (3 + n),
      (∀ j, ‖Fin.append q.1 q.2 (ι j) - a‖ < 2 * L) →
      (∀ j j' : Fin 3, j ≠ j' → ∀ t ∈ Set.Icc (0 : ℝ) alpha,
          δ < ‖rot t (Fin.append q.1 q.2 ∘ ι) j - rot t (Fin.append q.1 q.2 ∘ ι) j'‖) ∧
        ∀ m : Fin (3 + n), m ∉ Set.range ι → ‖Fin.append q.1 q.2 m - a‖ < 12 * L →
          ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) alpha,
            δ < ‖Fin.append q.1 q.2 m - rot t (Fin.append q.1 q.2 ∘ ι) j‖} := by
    ext q
    simp only [sepAllSet, Set.mem_ofPred_eq]
    exact forall_congr' fun ι => imp_congr_right fun _ => sepAll_iff n L δ a q ι
  rw [hset]
  refine measurableSet_setOfPred.2 (Measurable.forall fun ι => Measurable.imp ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun j => measurable_lt_prop
      (((continuous_append_apply n (ι j)).sub continuous_const).norm.measurable) measurable_const
  · refine Measurable.forall fun j => Measurable.forall fun j' => Measurable.imp measurable_const ?_
    exact measurable_forall_Icc n
      (((continuous_rot_comp n ι j).sub (continuous_rot_comp n ι j')).norm) δ
  · refine Measurable.forall fun m => Measurable.imp measurable_const (Measurable.imp ?_ ?_)
    · exact measurable_lt_prop
        (((continuous_append_apply n m).sub continuous_const).norm.measurable) measurable_const
    · refine Measurable.forall fun j => measurable_forall_Icc n ?_ δ
      exact (((continuous_append_apply n m).comp continuous_fst).sub
        (continuous_rot_comp n ι j)).norm

theorem measurableSet_occSet (n : ℕ) (L : ℝ) (a : ℂ) : MeasurableSet (occSet n L a) := by
  have hset : occSet n L a = {q | (∃ j, ‖Fin.append q.1 q.2 j - a‖ < L / 5) ∧
      (∃ j, ‖Fin.append q.1 q.2 j - (a + L)‖ < L / 5) ∧
      ∃ j, ‖Fin.append q.1 q.2 j - (a + L * Complex.I)‖ < L / 5} := by
    ext q
    simp only [occSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
  rw [hset]
  have hm : ∀ c : ℂ, Measurable fun q : P3 n => ∃ j, ‖Fin.append q.1 q.2 j - c‖ < L / 5 :=
    fun c => Measurable.exists fun j => measurable_lt_prop
      (((continuous_append_apply n j).sub continuous_const).norm.measurable) measurable_const
  exact measurableSet_setOfPred.2 ((hm a).and ((hm _).and (hm _)))


theorem measurableSet_goodP0A (n : ℕ) (L δ M : ℝ) (a : ℂ) :
    MeasurableSet (goodP0A n L δ M a) :=
  (((measurableSet_posSet n a _).inter (measurableSet_weightSet n L M a)).inter
    (measurableSet_occSet n L a)).inter (measurableSet_sepAllSet n L δ a)

end

end Ginibre.Finite
