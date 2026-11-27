import Ginibre.Limit.Determine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniqueness from null-frontier windows

Bounded Borel sets with area-null frontier contain the open balls and are closed under
bounded finite Boolean refinements. Their exact count cylinders determine a configuration law.
-/

namespace Ginibre.Limit.NullFront

open MeasureTheory Set TopologicalSpace Function
open Ginibre.ConfSpace Ginibre.Limit.Determine
open scoped ENNReal

noncomputable section

private theorem nullFrontier_inter {S T : Set ℂ}
    (hS : volume (frontier S) = 0) (hT : volume (frontier T) = 0) :
    volume (frontier (S ∩ T)) = 0 :=
  measure_mono_null ((frontier_inter_subset S T).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hS hT)

private theorem nullFrontier_iUnion {ι : Type*} [Fintype ι] (B : ι → Set ℂ)
    (h : ∀ i, volume (frontier (B i)) = 0) :
    volume (frontier (⋃ i, B i)) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null h)
  simpa using (Finset.frontier_biUnion_subset Finset.univ B)

private theorem nullFrontier_iInter {ι : Type*} [Fintype ι] (B : ι → Set ℂ)
    (h : ∀ i, volume (frontier (B i)) = 0) :
    volume (frontier (⋂ i, B i)) = 0 := by
  rw [← frontier_compl (⋂ i, B i), compl_iInter]
  exact nullFrontier_iUnion (fun i => (B i)ᶜ) (fun i => by simpa only [frontier_compl] using h i)

private theorem nullFrontier_ball (c : ℂ) (r : ℝ) :
    volume (frontier (Metric.ball c r)) = 0 :=
  measure_mono_null Metric.frontier_ball_subset_sphere (Measure.addHaar_sphere volume c r)

private def windows : Set (Set ℂ) :=
  {B | MeasurableSet B ∧ Bornology.IsBounded B ∧ volume (frontier B) = 0}

private theorem ball_mem_windows (c : ℂ) (r : ℝ) : Metric.ball c r ∈ windows :=
  ⟨Metric.isOpen_ball.measurableSet, Metric.isBounded_ball, nullFrontier_ball c r⟩

private theorem inter_mem_windows {S T : Set ℂ} (hS : S ∈ windows) (hT : T ∈ windows) :
    S ∩ T ∈ windows :=
  ⟨hS.1.inter hT.1, hS.2.1.subset inter_subset_left, nullFrontier_inter hS.2.2 hT.2.2⟩

private theorem generateFrom_windows :
    (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom windows := by
  let balls : Set (Set ℂ) := {B | ∃ (c : ℂ) (r : ℝ), B = Metric.ball c r}
  have hBasis : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨c, r, rfl⟩
      exact Metric.isOpen_ball
    · intro x U hx hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := ℂ), hBasis.borel_eq_generateFrom]
    exact MeasurableSpace.generateFrom_mono (by
      rintro _ ⟨c, r, rfl⟩
      exact ball_mem_windows c r)
  · exact MeasurableSpace.generateFrom_le fun _ h => h.1

private theorem measurable_countVector {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (fun (ξ : Conf) i => countNat (B i) ξ) :=
  measurable_pi_iff.mpr fun i => measurable_countNat (hB i)

private theorem probability_jointCountLaw {m : ℕ} {P : Measure Conf} [IsProbabilityMeasure P]
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    IsProbabilityMeasure (jointCountLaw P B) :=
  ⟨by rw [jointCountLaw, Measure.map_apply (measurable_countVector hB) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private theorem jointCountLaw_eq_of_disjoint_windows {P Q : Measure Conf}
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, B i ∈ windows) → Pairwise (Disjoint on B) →
      jointCountLaw P B = jointCountLaw Q B)
    (m : ℕ) (B : Fin m → Set ℂ) (hW : ∀ i, B i ∈ windows) :
    jointCountLaw P B = jointCountLaw Q B := by
  classical
  have hB (i : Fin m) := (hW i).1
  have hb (i : Fin m) := (hW i).2.1
  let U := ⋃ i, B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hbU : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hb
  let pattern (x : ℂ) (i : Fin m) : Bool := decide (x ∈ B i)
  let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
  let A (j : Fin (Fintype.card (Fin m → Bool))) : Set ℂ := U ∩ pattern ⁻¹' {e j}
  have hA (j : Fin (Fintype.card (Fin m → Bool))) : A j ∈ windows := by
    let S (i : Fin m) := if e j i then B i else (B i)ᶜ
    have hset : pattern ⁻¹' {e j} = ⋂ i, S i := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, S]
      apply forall_congr'
      intro i
      cases e j i <;> simp [pattern]
    have hm (i : Fin m) : MeasurableSet (S i) := by
      cases hj : e j i
      · simpa [S, hj] using (hB i).compl
      · simpa [S, hj] using hB i
    have hf (i : Fin m) : volume (frontier (S i)) = 0 := by
      cases hj : e j i <;> simpa [S, hj, frontier_compl] using (hW i).2.2
    refine ⟨hU.inter ?_, hbU.subset inter_subset_left, ?_⟩
    · rw [hset]
      exact MeasurableSet.iInter hm
    · apply nullFrontier_inter (nullFrontier_iUnion B (fun i => (hW i).2.2))
      rw [hset]
      exact nullFrontier_iInter S hf
  have hDisj : Pairwise (Disjoint on A) := by
    intro j l hjl
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hjl (e.injective (hx.2.symm.trans hx'.2))
  let J (i : Fin m) := Finset.univ.filter fun j => e j i = true
  have hUnion (i : Fin m) : B i = ⋃ j ∈ J i, A j := by
    ext x
    constructor
    · intro hx
      have hpat : e (e.symm (pattern x)) = pattern x := e.apply_symm_apply _
      refine mem_iUnion.2 ⟨e.symm (pattern x), mem_iUnion.2 ⟨?_, ?_⟩⟩
      · simp [J, hpat, pattern, hx]
      · exact ⟨mem_iUnion.2 ⟨i, hx⟩, hpat.symm⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨hj, hx⟩ := mem_iUnion.1 hj
      have hpat : pattern x = e j := hx.2
      have he : e j i = true := (Finset.mem_filter.1 hj).2
      simpa [pattern] using (congrFun hpat i).trans he
  let combine (y : Fin (Fintype.card (Fin m → Bool)) → ℕ) (i : Fin m) := ∑ j ∈ J i, y j
  have hcombine : Measurable combine := measurable_of_countable _
  have hcompose : combine ∘ (fun (ξ : Conf) j => countNat (A j) ξ) =
      (fun ξ i => countNat (B i) ξ) := by
    funext ξ i
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [Function.comp_apply, countNat_cast (hB i) (hb i), Nat.cast_sum]
    simp_rw [countNat_cast (hA _).1 (hA _).2.1]
    rw [hUnion i, measure_biUnion_finset (fun j _ l _ hjl => hDisj hjl) (fun j _ => (hA j).1)]
  have heq := congrArg (Measure.map combine) (h _ A hA hDisj)
  simpa only [jointCountLaw, Measure.map_map hcombine (measurable_countVector (fun j => (hA j).1)), hcompose]
    using heq

private def countCylinders : Set (Set Conf) :=
  {S | ∃ (m : ℕ) (B : Fin m → Set ℂ) (a : Fin m → ℕ),
    (∀ i, B i ∈ windows) ∧
      S = {ξ | (fun i => countNat (B i) ξ) = a}}

private theorem countCylinders_pi : IsPiSystem countCylinders := by
  rintro S ⟨m, B, a, hB, rfl⟩ T ⟨n, C, c, hC, rfl⟩ _
  refine ⟨m + n, Fin.append B C, Fin.append a c, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hB j
    · simpa using hC j
  · ext ξ
    constructor
    · rintro ⟨h₁, h₂⟩
      apply funext
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using congrFun h₁ j
      · simpa using congrFun h₂ j
    · intro h
      exact ⟨funext fun j => by simpa using congrFun h (Fin.castAdd n j),
        funext fun j => by simpa using congrFun h (Fin.natAdd m j)⟩

private theorem univ_mem_countCylinders : univ ∈ countCylinders := by
  refine ⟨0, Fin.elim0, Fin.elim0, (fun i => i.elim0), ?_⟩
  ext ξ
  exact iff_of_true trivial (Subsingleton.elim _ _)

private theorem generateFrom_countCylinders :
    (inferInstance : MeasurableSpace Conf) = MeasurableSpace.generateFrom countCylinders := by
  apply le_antisymm
  · let mC : MeasurableSpace Conf := MeasurableSpace.generateFrom countCylinders
    have hcount (B : Set ℂ) (hB : B ∈ windows) : Measurable (fun ξ : Conf => ξ.toMeasure B) := by
      have hm : Measurable (countNat B) := by
        apply measurable_to_countable'
        intro n
        apply MeasurableSpace.measurableSet_generateFrom
        refine ⟨1, (fun _ => B), (fun _ => n), (fun _ => hB), ?_⟩
        ext ξ
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩
      simpa only [Function.comp_def, countNat_cast hB.1 hB.2.1] using
        (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hm
    have htrunc (r : ℕ) (B : Set ℂ) (hB : MeasurableSet B) :
        Measurable (fun ξ : Conf => ξ.toMeasure (B ∩ Metric.ball 0 r)) := by
      let V := Metric.ball (0 : ℂ) r
      have hV : V ∈ windows := ball_mem_windows 0 r
      refine MeasurableSpace.induction_on_inter (C := fun S _ =>
        Measurable (fun ξ : Conf => ξ.toMeasure (S ∩ V))) generateFrom_windows
        (fun _ hS _ hT _ => inter_mem_windows hS hT) ?_ ?_ ?_ ?_ B hB
      · simp
      · exact fun S hS => hcount _ (inter_mem_windows hS hV)
      · intro S hS ih
        have he (ξ : Conf) : ξ.toMeasure (Sᶜ ∩ V) = ξ.toMeasure V - ξ.toMeasure (S ∩ V) := by
          have hs : Sᶜ ∩ V = V \ (S ∩ V) := by ext x; simp [and_comm]
          rw [hs, measure_sdiff inter_subset_right (hS.inter hV.1).nullMeasurableSet
            (ξ.lt_top_of_bounded (hV.2.1.subset inter_subset_right)).ne]
        simp_rw [he]
        exact (hcount V hV).sub ih
      · intro f hd hf ih
        have he (ξ : Conf) : ξ.toMeasure ((⋃ i, f i) ∩ V) =
            ∑' i, ξ.toMeasure (f i ∩ V) := by
          rw [Set.iUnion_inter]
          exact measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
            (fun i => (hf i).inter hV.1)
        simp_rw [he]
        exact Measurable.tsum ih
    have hall (B : Set ℂ) (hB : MeasurableSet B) : Measurable fun ξ : Conf => ξ.toMeasure B := by
      have he (ξ : Conf) : ξ.toMeasure B = ⨆ r : ℕ, ξ.toMeasure (B ∩ Metric.ball 0 r) := by
        have hu : ⋃ r : ℕ, B ∩ Metric.ball (0 : ℂ) r = B := by
          rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
        conv_lhs => rw [← hu]
        exact Monotone.measure_iUnion fun i j hij =>
          inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hij))
      simp_rw [he]
      exact Measurable.iSup fun r => htrunc r B hB
    exact measurable_iff_comap_le.mp (Measure.measurable_of_measurable_coe _ hall)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨m, B, a, hB, rfl⟩
    exact (measurable_countVector (fun i => (hB i).1)) (measurableSet_singleton a)

/-- The joint count laws on disjoint bounded Borel windows with area-null frontiers
determine the configuration law. -/
theorem confLaw_eq_of_nullFrontier_countLaws {P Q : Measure Conf}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → (∀ i, volume (frontier (B i)) = 0) →
      Pairwise (Disjoint on B) → jointCountLaw P B = jointCountLaw Q B) : P = Q := by
  refine Measure.ext_of_generateFrom_of_iUnion countCylinders (fun _ => univ)
    generateFrom_countCylinders countCylinders_pi (Set.iUnion_const _) (fun _ => univ_mem_countCylinders)
    (fun _ => measure_ne_top P univ) ?_
  rintro _ ⟨m, B, a, hB, rfl⟩
  have he := congrArg (fun μ : Measure (Fin m → ℕ) => μ {a})
    (jointCountLaw_eq_of_disjoint_windows
      (fun n A hA => h n A (fun i => (hA i).1) (fun i => (hA i).2.1) (fun i => (hA i).2.2))
      m B hB)
  have hs : (fun (ξ : Conf) i => countNat (B i) ξ) ⁻¹' {a} =
      {ξ : Conf | (fun i => countNat (B i) ξ) = a} := by
    ext ξ
    simp
  simpa only [jointCountLaw,
    Measure.map_apply (measurable_countVector (fun i => (hB i).1)) (measurableSet_singleton a),
    hs] using he

/-- The Ginibre rectangular factorial identities on disjoint continuity windows
determine at most one probability law. -/
theorem confLaw_eq_of_nullFrontier_determinantBoxMoments {P Q : Measure Conf}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → (∀ i, volume (frontier (B i)) = 0) →
      Pairwise (Disjoint on B) → ∀ k : Fin m → ℕ,
        factorialMoment (jointCountLaw P B) k = determinantBoxMoment B k ∧
        factorialMoment (jointCountLaw Q B) k = determinantBoxMoment B k) : P = Q := by
  apply confLaw_eq_of_nullFrontier_countLaws
  intro m B hB hb hfront hd
  have := probability_jointCountLaw (P := P) hB
  have := probability_jointCountLaw (P := Q) hB
  have hm := h m B hB hb hfront hd
  refine countLaw_eq_of_factorialMoments (fun k => (hm k).1.trans (hm k).2.symm)
    (fun i => Real.pi⁻¹ * (volume (B i)).toReal)
    (fun _ => mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ENNReal.toReal_nonneg) ?_
  intro k
  exact (hm k).1.le.trans (determinantBoxMoment_le B hb k)

end
end Ginibre.Limit.NullFront
