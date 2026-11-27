import Ginibre.Dyn.UnmarkedDiffusion
import Mathlib.Data.NNRat.Encodable

/-! Positive-time shifts of equilibrium-null path events are polar at the level of starts. -/

noncomputable section

namespace Ginibre.Dyn.PolarPathEvent

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal NNRat
open Ginibre.Dirichlet
open Ginibre.Dirichlet.ClosedForm (act QuasiContinuous)
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev shift pt past good competitor CanRefineGood)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} (G : ClosedForm (Lp ℝ 2 m) D)

section Rows

omit G

def rowEvent (P : Kernel X (Path X)) (A : Set (Path X)) (x : X) : ℝ :=
  (P x A).toReal

omit [BorelSpace X] in
theorem measurable_rowEvent (P : Kernel X (Path X)) {A : Set (Path X)}
    (hA : MeasurableSet A) : Measurable (rowEvent P A) :=
  (P.measurable_coe hA).ennreal_toReal

omit [BorelSpace X] in
theorem rowEvent_mem_unit (P : Kernel X (Path X)) [IsMarkovKernel P]
    (A : Set (Path X)) (x : X) : rowEvent P A x ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

omit [BorelSpace X] in
theorem ofReal_rowEvent (P : Kernel X (Path X)) [IsMarkovKernel P]
    (A : Set (Path X)) (x : X) : ENNReal.ofReal (rowEvent P A x) = P x A :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

omit [BorelSpace X] in
private theorem rowEvent_memLp (P : Kernel X (Path X)) [IsMarkovKernel P]
    {A : Set (Path X)} (hA : MeasurableSet A) (ν : Measure X) [IsFiniteMeasure ν] :
    MemLp (rowEvent P A) 2 ν :=
  memLp_of_bounded (Eventually.of_forall (rowEvent_mem_unit P A))
    (measurable_rowEvent P hA).aestronglyMeasurable 2

/-- The real integral represents the shifted event probability wherever the
deterministic whole-future identity holds. Row finiteness justifies both coercions. -/
theorem shift_row_eq_ofReal_integral (P : Kernel X (Path X)) [IsMarkovKernel P]
    {A : Set (Path X)} (hA : MeasurableSet A) (q : ℝ≥0) (x : X)
    (hfuture : P x (shift q ⁻¹' A) = ∫⁻ w, P (ev q w) A ∂(P x)) :
    P x (shift q ⁻¹' A) = ENNReal.ofReal (∫ y, rowEvent P A y ∂(pt P q x)) := by
  have hev : Measurable (ev (X := X) q) := ContinuousMap.measurable_eval q
  let : IsMarkovKernel (pt P q) := Kernel.IsMarkovKernel.map P hev
  rw [ofReal_integral_eq_lintegral_ofReal
    ((rowEvent_memLp P hA (pt P q x)).integrable (by norm_num))
    (Eventually.of_forall fun y => (rowEvent_mem_unit P A y).1)]
  simp_rw [ofReal_rowEvent P A]
  rw [pt, Kernel.map_apply _ hev, lintegral_map (P.measurable_coe hA) hev]
  exact hfuture

theorem shift_row_toReal_eq_integral (P : Kernel X (Path X)) [IsMarkovKernel P]
    {A : Set (Path X)} (hA : MeasurableSet A) (q : ℝ≥0) (x : X)
    (hfuture : P x (shift q ⁻¹' A) = ∫⁻ w, P (ev q w) A ∂(P x)) :
    (P x (shift q ⁻¹' A)).toReal = ∫ y, rowEvent P A y ∂(pt P q x) := by
  rw [shift_row_eq_ofReal_integral P hA q x hfuture, ENNReal.toReal_ofReal]
  exact integral_nonneg fun y => (rowEvent_mem_unit P A y).1

end Rows

/-- A bounded null-event row gives zero in L². At positive times its
semigroup representative is zero outside a polar set. The competitor's
whole-future identity is used only on its defining co-polar set. -/
theorem cap_shift_pos_eq_zero {P : Kernel X (Path X)} (hD : G.IsDirichlet)
    (hP : competitor G P) {A : Set (Path X)} (hA : MeasurableSet A)
    (hnull : (m.bind P) A = 0) {q : ℝ≥0} (hq : 0 < q) :
    G.cap {x | 0 < P x (shift q ⁻¹' A)} = 0 := by
  obtain ⟨hMarkov, Y, hY, hrep, hfuture⟩ := hP
  let : IsMarkovKernel P := hMarkov
  have h0 : rowEvent P A =ᵐ[m] (0 : X → ℝ) := by
    rw [Measure.bind_apply hA P.aemeasurable] at hnull
    exact ((lintegral_eq_zero_iff (P.measurable_coe hA)).mp hnull).mono
      fun x hx => by simp [rowEvent, show P x A = 0 from hx]
  have hLp : MemLp (rowEvent P A) 2 m := MemLp.ae_eq h0.symm MemLp.zero
  have hLp0 : hLp.toLp (rowEvent P A) = 0 :=
    Lp.ext (hLp.coeFn_toLp.trans (h0.trans (Lp.coeFn_zero ℝ 2 m).symm))
  have hqc := hrep q hq (rowEvent P A) (measurable_rowEvent P hA)
    ⟨1, fun x => by
      rw [abs_of_nonneg (rowEvent_mem_unit P A x).1]
      exact (rowEvent_mem_unit P A x).2⟩ hLp
  have hval := hqc.2.2.symm
  rw [hLp0, map_zero] at hval
  have hpolar := G.quasiContinuous_unique hD hqc.2.1 (QuasiContinuous.const G 0)
    (hval.trans (Lp.coeFn_zero ℝ 2 m))
  let N : Set X := {x | act (pt P q) (rowEvent P A) x ≠ 0}
  have hN : G.cap N = 0 := hpolar
  have hsub : {x | 0 < P x (shift q ⁻¹' A)} ⊆ Yᶜ ∪ N := by
    intro x hx
    by_cases hxY : x ∈ Y
    · apply Or.inr
      have he := hfuture x hxY q univ MeasurableSet.univ A hA
      rw [univ_inter, Measure.restrict_univ] at he
      have heq := shift_row_eq_ofReal_integral P hA q x he
      change act (pt P q) (rowEvent P A) x ≠ 0
      intro hzero
      change P x (shift q ⁻¹' A) = ENNReal.ofReal (act (pt P q) (rowEvent P A) x) at heq
      rw [hzero, ENNReal.ofReal_zero] at heq
      exact (ne_of_gt hx) heq
    · exact Or.inl hxY
  apply le_antisymm ((G.cap_mono hsub).trans ((G.cap_union_le hD _ _).trans ?_)) zero_le
  rw [hY.2.1, hN, zero_add]

abbrev PosRat := {q : ℚ≥0 // 0 < q}

def rationalException (P : Kernel X (Path X)) (A : Set (Path X)) : Set X :=
  ⋃ q : PosRat, {x | 0 < P x (shift (q.val : ℝ≥0) ⁻¹' A)}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem measurable_shift (q : ℝ≥0) : Measurable (shift (X := X) q) :=
  (ContinuousMap.continuous_precomp
    (⟨fun s => q + s, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable

omit [BorelSpace X] in
theorem measurableSet_rationalException (P : Kernel X (Path X)) {A : Set (Path X)}
    (hA : MeasurableSet A) : MeasurableSet (rationalException P A) := by
  unfold rationalException
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const (P.measurable_coe ((measurable_shift q.val) hA))

theorem cap_rationalException_eq_zero {P : Kernel X (Path X)} (hD : G.IsDirichlet)
    (hP : competitor G P) {A : Set (Path X)} (hA : MeasurableSet A)
    (hnull : (m.bind P) A = 0) : G.cap (rationalException P A) = 0 := by
  rw [← G.capacityOuterMeasure_apply hD]
  apply measure_iUnion_null
  intro q
  rw [G.capacityOuterMeasure_apply hD]
  exact cap_shift_pos_eq_zero G hD hP hA hnull (by exact_mod_cast q.property)

/-- Refine any Borel co-polar set by deleting the rational exceptions and
use the reference kernel's own pathwise invariance interface. -/
theorem exists_good_avoid_shift_rat {P : Kernel X (Path X)} (hD : G.IsDirichlet)
    (hP : competitor G P) (hrefine : CanRefineGood G P) {A : Set (Path X)}
    (hA : MeasurableSet A) (hnull : (m.bind P) A = 0) {B : Set X}
    (hB : MeasurableSet B) (hBcap : G.cap Bᶜ = 0) :
    ∃ Y : Set X, Y ⊆ B ∧ good G P Y ∧
      ∀ x ∈ Y, ∀ q : PosRat, P x (shift (q.val : ℝ≥0) ⁻¹' A) = 0 := by
  have hcap : G.cap (B ∩ (rationalException P A)ᶜ)ᶜ = 0 := by
    rw [compl_inter, compl_compl]
    apply le_antisymm ((G.cap_union_le hD _ _).trans ?_) zero_le
    rw [hBcap, cap_rationalException_eq_zero G hD hP hA hnull, zero_add]
  obtain ⟨Y, hsub, hgood⟩ :=
    hrefine _ (hB.inter (measurableSet_rationalException P hA).compl) hcap
  refine ⟨Y, hsub.trans inter_subset_left, hgood, fun x hx q => ?_⟩
  apply le_antisymm _ bot_le
  exact le_of_not_gt fun hp => (hsub hx).2 (mem_iUnion.mpr ⟨q, hp⟩)

section Ginibre

open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.GinConfKernel (P P_canRefineGood P_markov)
open Ginibre.Dyn.GinForm (ginForm ginForm_isDirichlet)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.UnmarkedDiffusion (ginInf_unmarked_competitor)

theorem gin_shift_row_eq_ofReal_integral {A : Set (Path Conf)} (hA : MeasurableSet A)
    (q : ℝ≥0) (x : Conf) :
    P x (shift q ⁻¹' A) = ENNReal.ofReal (∫ y, rowEvent P A y ∂(pt P q x)) := by
  apply shift_row_eq_ofReal_integral P hA q x
  simpa only [univ_inter, Measure.restrict_univ] using
    (P_markov x q (@MeasurableSet.univ _ (past q)) hA)

theorem gin_shift_row_toReal_eq_integral {A : Set (Path Conf)} (hA : MeasurableSet A)
    (q : ℝ≥0) (x : Conf) :
    (P x (shift q ⁻¹' A)).toReal = ∫ y, rowEvent P A y ∂(pt P q x) := by
  apply shift_row_toReal_eq_integral P hA q x
  simpa only [univ_inter, Measure.restrict_univ] using
    (P_markov x q (@MeasurableSet.univ _ (past q)) hA)

theorem gin_cap_shift_pos_eq_zero {A : Set (Path Conf)} (hA : MeasurableSet A)
    (hnull : (mu.bind P) A = 0) {q : ℝ≥0} (hq : 0 < q) :
    ginForm.cap {x | 0 < P x (shift q ⁻¹' A)} = 0 :=
  cap_shift_pos_eq_zero ginForm ginForm_isDirichlet ginInf_unmarked_competitor hA hnull hq

theorem gin_cap_rationalException_eq_zero {A : Set (Path Conf)} (hA : MeasurableSet A)
    (hnull : (mu.bind P) A = 0) : ginForm.cap (rationalException P A) = 0 :=
  cap_rationalException_eq_zero ginForm ginForm_isDirichlet ginInf_unmarked_competitor hA hnull

theorem gin_exists_good_avoid_shift_rat {A : Set (Path Conf)} (hA : MeasurableSet A)
    (hnull : (mu.bind P) A = 0) {B : Set Conf} (hB : MeasurableSet B)
    (hBcap : ginForm.cap Bᶜ = 0) :
    ∃ Y : Set Conf, Y ⊆ B ∧ good ginForm P Y ∧
      ∀ x ∈ Y, ∀ q : PosRat, P x (shift (q.val : ℝ≥0) ⁻¹' A) = 0 :=
  exists_good_avoid_shift_rat ginForm ginForm_isDirichlet ginInf_unmarked_competitor
    P_canRefineGood hA hnull hB hBcap

end Ginibre

end Ginibre.Dyn.PolarPathEvent
