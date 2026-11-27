import Ginibre.Limit.RecountInf
import Ginibre.Limit.HStat
import Ginibre.Finite.SmallFix
import Ginibre.Core.KinD

/-! # Infinite-volume edge adapters for reinsertion, recount and site placement -/

namespace Ginibre.Limit.EdgeInfAdapters

open MeasureTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite Ginibre.Graph
open Ginibre.Limit.RecountInf GinibreLimit GinibreLimit.BoundedMark
open GinibreLimit.HStat GinibreLimit.JointWeight GinibreLimit.Simple
open scoped ENNReal

noncomputable section

/-- Returning the cyclic endpoint's two non-tag marks leaves the single-erasure remainder. -/
theorem addTwo_erase_cyc (ξ : Conf) (ι : Fin 3 ↪ Occ ξ) :
    addTwo (erase ξ ι) (ι 2).1 (ι 0).1 = eraseAt ξ (ι 1).1 := by
  have hone : 1 ≤ ξ.toMeasure {(ι 1).1} := by
    have h : 1 ≤ mult ξ (ι 1).1 := by have := (ι 1).2.isLt; omega
    rw [← mult_cast]
    exact_mod_cast h
  have h := eraseAt_add ξ _ hone
  refine eq_of_add_conf (k := 1) (ξ := ξ) (fun _ => (ι 1).1) ?_ ?_
  · rw [erase_add_conf ξ ι, addTwo_toMeasure]
    simp only [Ginibre.Finite.conf, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul, tuple]
    abel
  · rw [h]; simp [Ginibre.Finite.conf]

/-- Reinserting the ordered marks recovers a simple configuration almost everywhere. -/
theorem ae_Gamma3_simpleQ :
    ∀ᵐ y ∂Gamma (ginInf : Measure Conf) 3, simple (Q y) := by
  rw [ae_iff]
  let S : Set MarkedThree := {y | ¬ simple (Q y)}
  have hs : MeasurableSet S := (measurable_Q measurableSet_simple).compl
  change Gamma (ginInf : Measure Conf) 3 S = 0
  rw [← lintegral_indicator_one hs,
    lintegral_Gamma _ 3 _ (measurable_one.indicator hs), ← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [ginibre_simple] with ξ hξ
  simp [S, Q_tuple_erase, hξ]

/-- A simple reinserted configuration realizes the labelled triple as distinct occurrences,
and every atom of the remainder is a different occurrence. -/
theorem occ_of_simpleQ {y : MarkedThree} (hs : simple (Q y)) :
    ∃ ι : Fin 3 ↪ Occ (Q y), tuple (Q y) ι = y.1 ∧ erase (Q y) ι = y.2 ∧
      ∀ z : ℂ, 0 < y.2.toMeasure {z} → ∃ u : Occ (Q y), u ∉ range ι ∧ u.1 = z := by
  classical
  have hQ (z : ℂ) : (Q y).toMeasure {z} = y.2.toMeasure {z} + Ginibre.Finite.conf y.1 {z} := by
    rw [Q_toMeasure, Measure.add_apply]
  have hsingle (z : ℂ) : (Q y).toMeasure {z} ≤ 1 := by
    rw [← mult_cast]
    exact_mod_cast hs z
  have hmarks (j : Fin 3) : 1 ≤ Ginibre.Finite.conf y.1 {y.1 j} := by
    rw [conf_apply_eq_card _ (measurableSet_singleton _)]
    have h : 0 < (Finset.univ.filter (fun k => y.1 k ∈ {y.1 j})).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_singleton _⟩⟩
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hinj : Function.Injective y.1 := by
    apply (Ginibre.Core.simple_ofTuple_iff y.1).mp
    intro z
    have hz : (ofTuple y.1).toMeasure {z} ≤ 1 := by
      rw [ofTuple_toMeasure]
      exact (le_add_of_nonneg_left (bot_le : 0 ≤ y.2.toMeasure {z})).trans
        ((hQ z).symm.le.trans (hsingle z))
    rw [← mult_cast] at hz
    exact_mod_cast hz
  have hpos (j : Fin 3) : 0 < mult (Q y) (y.1 j) := by
    have hz : 1 ≤ (Q y).toMeasure {y.1 j} := by
      rw [hQ]
      exact (hmarks j).trans (le_add_of_nonneg_left bot_le)
    rw [← mult_cast] at hz
    have h : 1 ≤ mult (Q y) (y.1 j) := by exact_mod_cast hz
    omega
  let ι : Fin 3 ↪ Occ (Q y) :=
    ⟨fun j => ⟨y.1 j, ⟨0, hpos j⟩⟩, fun _ _ h => hinj (congrArg Sigma.fst h)⟩
  have ht : tuple (Q y) ι = y.1 := rfl
  refine ⟨ι, ht, erase_eq_of_add ι (by rw [ht, Q_toMeasure]), ?_⟩
  intro z hz
  have hrest : 1 ≤ y.2.toMeasure {z} := by
    rw [← mult_cast] at hz ⊢
    have h : 0 < mult y.2 z := by exact_mod_cast hz
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hzQ : 1 ≤ (Q y).toMeasure {z} := by
    rw [hQ]
    exact hrest.trans (le_add_of_nonneg_right bot_le)
  rw [← mult_cast] at hzQ
  have hposQ : 0 < mult (Q y) z := by
    have h : 1 ≤ mult (Q y) z := by exact_mod_cast hzQ
    omega
  let u : Occ (Q y) := ⟨z, ⟨0, hposQ⟩⟩
  refine ⟨u, ?_, rfl⟩
  rintro ⟨j, hj⟩
  have hjz : y.1 j = z := congrArg Sigma.fst hj
  have hmass : (1 : ℝ≥0∞) + 1 ≤ (Q y).toMeasure {z} := by
    rw [hQ]
    exact add_le_add hrest (by simpa only [hjz] using hmarks j)
  exact (by norm_num : ¬ (1 : ℝ≥0∞) + 1 ≤ 1) (hmass.trans (hsingle z))

/-- The retained Campbell integral is bounded by the third recount test. -/
theorem tau_le_T3c (L M : ℝ) (a : ℂ) {f : ℂ × Conf → ℝ≥0∞} (_hf : Measurable f) :
    ∫⁻ y, f (markViewC y) ∂(tau none L a (K0 M + 3) : Measure MarkedThree) ≤
      ∫⁻ y, T3c L M a f y ∂Gamma (ginInf : Measure Conf) 3 := by
  classical
  let B := Metric.ball a (4 * L)
  let U := tgtSet L a (K0 M + 3)
  let V := marksIn 3 B
  have hB : MeasurableSet B := measurableSet_ball
  have hU : MeasurableSet U := measurableSet_tgtSet L a _
  have hV : MeasurableSet V := measurableSet_marksIn 3 hB
  rw [tau_coe, beta_coe]
  change (∫⁻ y, (f ∘ markViewC) y ∂((Gamma (ginInf : Measure Conf) 3).restrict V).restrict U) ≤ _
  rw [Measure.restrict_restrict hU, ← lintegral_indicator (hU.inter hV)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ U ∩ V
  · rw [indicator_of_mem hy]
    have hcap := hy.1
    change (Q y).toMeasure B ≤ ((K0 M + 3 : ℕ) : ℝ≥0∞) at hcap
    rw [Q_toMeasure, Measure.add_apply, conf_tuple_ball y.1 hB hy.2] at hcap
    have hrem : y.2.toMeasure (Metric.ball a (4 * L)) ≤ (K0 M : ℝ≥0∞) := by
      apply ENNReal.le_of_add_le_add_right (ENNReal.natCast_ne_top 3)
      simpa only [Nat.cast_add] using hcap
    have hmark : ∀ j, ‖y.1 j - a‖ < 4 * L := fun j => by
      simpa only [B, Metric.mem_ball, dist_eq_norm] using hy.2 j
    simp [T3c, hmark, hrem]
  · rw [indicator_of_notMem hy]
    exact bot_le

/-- The first recount test is the laboratory first-Campbell integral on its open window. -/
theorem T1c_eq_ginGamma (L : ℝ) (a : ℂ) {G : ℂ × Conf → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, T1c L a G y ∂Gamma (ginInf : Measure Conf) 1 =
      ∫⁻ q in Metric.ball a (4 * L) ×ˢ (univ : Set Conf), G q ∂GinInst.ginGamma := by
  classical
  let S := Metric.ball a (4 * L) ×ˢ (univ : Set Conf)
  have hS : MeasurableSet S := measurableSet_ball.prod MeasurableSet.univ
  have hm : Measurable fun y : (Fin 1 → ℂ) × Conf => (y.1 0, y.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  change _ = ∫⁻ q in S, G q ∂GinInst.ginGamma
  rw [← lintegral_indicator hS, GinInst.ginGamma, lintegral_map (hG.indicator hS) hm]
  refine lintegral_congr fun y => ?_
  have hmem : (y.1 0, y.2) ∈ S ↔ ‖y.1 0 - a‖ < 4 * L := by
    simp [S, Metric.mem_ball, dist_eq_norm]
  by_cases hy : ‖y.1 0 - a‖ < 4 * L
  · simp [T1c, hy, indicator_of_mem (hmem.mpr hy)]
  · simp [T1c, hy, indicator_of_notMem (fun h => hy (hmem.mp h))]

/-- The eastern neighbour's base disk is disk one of the current site. -/
theorem diskC_east (L : ℝ) (i : ℤ × ℤ) :
    BadFin.diskC L (i + (1, 0)) 0 = BadFin.diskC L i 1 :=
  (SmallFix.diskC_east L i).symm

/-- The northern neighbour's base disk is disk two of the current site. -/
theorem diskC_north (L : ℝ) (i : ℤ × ℤ) :
    BadFin.diskC L (i + (0, 1)) 0 = BadFin.diskC L i 2 :=
  (SmallFix.diskC_north L i).symm

/-- Centring the box preserves its east and north unit displacements. -/
theorem ιc_EN {n : ℕ} {ed : Box n × Box n} (hed : ed ∈ EN n) :
    Place.ιc n ed.2 = Place.ιc n ed.1 + (1, 0) ∨
      Place.ιc n ed.2 = Place.ιc n ed.1 + (0, 1) := by
  have h : isEN ed.1 ed.2 := (Finset.mem_filter.mp hed).2
  rcases h with ⟨he, hrow⟩ | ⟨hn, hcol⟩
  · left
    apply Prod.ext
    · change (ed.2.1.val : ℤ) - (n / 2 : ℕ) = (ed.1.1.val : ℤ) - (n / 2 : ℕ) + 1
      omega
    · simp [Place.ιc, hrow]
  · right
    apply Prod.ext
    · simp [Place.ιc, hcol]
    · change (ed.2.2.val : ℤ) - (n / 2 : ℕ) = (ed.1.2.val : ℤ) - (n / 2 : ℕ) + 1
      omega

end

end Ginibre.Limit.EdgeInfAdapters
