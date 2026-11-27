import Ginibre.Rotation.FarExterior
import Ginibre.Limit.GoodBridge
import Ginibre.Finite.SmallFix

/-! # The near-count bound and the site-level B7 node -/

namespace Ginibre.Limit.B7Count

open MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite Ginibre.Rotation
open Ginibre.Limit.BadEvents Ginibre.Limit.BadWeight Ginibre.Limit.RepSel
open GinibreLimit GinibreLimit.GoodBridge GinibreLimit.HStat
open scoped ENNReal

noncomputable section

/-- A bound on the full weight controls the count in the open near ball, with multiplicities. -/
theorem nearCount_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (a : ℂ) (ξ : Conf)
    (hW : wt L a ξ ≤ ENNReal.ofReal M) :
    ξ.toMeasure (Metric.ball a (12 * L)) ≤ (K0 M : ℝ≥0∞) := by
  classical
  let B := Metric.ball a (12 * L)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2197)
  have hsub : ∀ z : ℂ, B.indicator (fun _ => c) z ≤ ENNReal.ofReal (wa L a z) := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal
        (wa_gt_of_near L hL a z (by simpa [B, Metric.mem_ball, dist_eq_norm] using hz)).le
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hcount :
      (∑' o : Occ ξ, B.indicator (fun _ => c) o.1) = c * ξ.toMeasure B := by
    rw [← lintegral_eq_tsum_occ, lintegral_indicator hB, lintegral_const,
      Measure.restrict_apply_univ]
  have hweight : c * ξ.toMeasure B ≤ wt L a ξ := by
    rw [← hcount, FarExterior.wt_eq_tsum_occ]
    exact ENNReal.tsum_le_tsum fun o => hsub o.1
  obtain ⟨n, hn⟩ := ξ.count_nat B hB Metric.isBounded_ball
  have hbound := hweight.trans hW
  rw [hn] at hbound
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  dsimp only [c] at hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2197),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hM] at hr
  have hk : n ≤ K0 M := Nat.le_floor (by nlinarith only [hr])
  change ξ.toMeasure B ≤ _
  rw [hn]
  exact_mod_cast hk

/-- B7b at the physical lattice site, with the weight used by the bad event. -/
theorem site_nearCount_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (i : ℤ × ℤ) (ξ : Conf)
    (hW : wt L (BadFin.siteC L i) ξ ≤ ENNReal.ofReal M) :
    ξ.toMeasure (Metric.ball (BadFin.siteC L i) (12 * L)) ≤ (K0 M : ℝ≥0∞) :=
  nearCount_le hL hM (BadFin.siteC L i) ξ hW

/-- B7 at a site. The separation values test every ordered moving triple and every eligible
fourth occurrence throughout the exchange interval. On simple configurations, these are the
ordered distinct-atom tests of the manuscripts. -/
structure SiteFacts (L M δ : ℝ) (i : ℤ × ℤ) : Prop where
  disk_disjoint : ∀ j : ℤ × ℤ, i ≠ j → Disjoint (BadFin.disk L i 0) (BadFin.disk L j 0)
  disk_east : BadFin.disk L i 1 = BadFin.disk L (i + (1, 0)) 0
  disk_north : BadFin.disk L i 2 = BadFin.disk L (i + (0, 1)) 0
  weight_sum : ∀ ξ : Conf, wt L (BadFin.siteC L i) ξ =
    ∑' o : Occ ξ, ENNReal.ofReal (wa L (BadFin.siteC L i) o.1)
  exterior_separated : ∀ p : Fin 3 → ℂ, (∀ j, ‖p j - BadFin.siteC L i‖ < 2 * L) →
    ∀ z : ℂ, 12 * L ≤ ‖z - BadFin.siteC L i‖ → ∀ (s : ℝ) (j : Fin 3), δ < ‖z - rot s p j‖
  weight_integral : ∫ z, wa L (BadFin.siteC L i) z = Real.pi * L ^ 2
  mean_weight : (∫⁻ ξ, wt L (BadFin.siteC L i) ξ ∂(ginInf : Measure Conf)) =
    ENNReal.ofReal (L ^ 2)
  near_count : ∀ ξ : Conf, wt L (BadFin.siteC L i) ξ ≤ ENNReal.ofReal M →
    ξ.toMeasure (Metric.ball (BadFin.siteC L i) (12 * L)) ≤ (K0 M : ℝ≥0∞)
  good_iff : ∀ ξ : Conf, ξ ∉ bad L M δ i ↔
    (∀ t : Fin 3, 0 < ξ.toMeasure (BadFin.disk L i t)) ∧
    wt L (BadFin.siteC L i) ξ ≤ ENNReal.ofReal M ∧ ∀ d ∈ sepVals L (BadFin.siteC L i) ξ, δ < d
  measurable_good : MeasurableSet ((bad L M δ i)ᶜ)
  measurable_finite_good : ∀ n : ℕ, MeasurableSet (goodP0A n L δ M (BadFin.siteC L i))
  source_iff : ∀ (ξ : Conf) (ι : Fin 3 ↪ Occ ξ),
    (tuple ξ ι, erase ξ ι) ∈ srcSet L (BadFin.siteC L i) M δ ↔ ξ ∉ bad L M δ i
  measurable_rep : Measurable (siteRep L i)
  rep_spec : ∀ ξ : Conf, ξ.toMeasure (BadFin.disk L i 0) ≠ 0 →
    siteRep L i ξ ∈ atomsIn ξ (BadFin.disk L i 0) ∧
    ∀ z ∈ atomsIn ξ (BadFin.disk L i 0),
      dist (siteRep L i ξ) (BadFin.siteC L i) < dist z (BadFin.siteC L i) ∨
      (dist (siteRep L i ξ) (BadFin.siteC L i) = dist z (BadFin.siteC L i) ∧
        ((siteRep L i ξ).re < z.re ∨
          ((siteRep L i ξ).re = z.re ∧ (siteRep L i ξ).im ≤ z.im)))

/-- B7 for the manuscript parameter range. -/
theorem site_facts {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : δ < 1)
    (i : ℤ × ℤ) : SiteFacts L M δ i := by
  have hLpos : 0 < L := by linarith
  have hcentre (j : ℤ × ℤ) : BadFin.diskC L j 0 = BadFin.siteC L j := by
    simp [BadFin.diskC]
  refine {
    disk_disjoint := ?_
    disk_east := SmallFix.disk_east L i
    disk_north := SmallFix.disk_north L i
    weight_sum := fun ξ => FarExterior.wt_eq_tsum_occ L (BadFin.siteC L i) ξ
    exterior_separated := ?_
    weight_integral := BadFin.integral_wa L hLpos _
    mean_weight := lintegral_wt_ginInf hLpos _
    near_count := site_nearCount_le hLpos hM i
    good_iff := ?_
    measurable_good := (measurableSet_bad L M δ i).compl
    measurable_finite_good := fun n => measurableSet_goodP0A n L δ M _
    source_iff := fun _ ι => tuple_erase_mem_srcSet_iff ι hδ
    measurable_rep := measurable_siteRep L i
    rep_spec := ?_ }
  · intro j hij
    rw [BadFin.disk, BadFin.disk, hcentre, hcentre]
    exact Metric.ball_disjoint_ball (by linarith [BadFin.siteC_dist_ge L hLpos hij])
  · intro p hp z hz s j
    have hrot := rot_dist_le_four L hLpos.le (BadFin.siteC L i) p (fun k => (hp k).le) s j
    have hadd : z - BadFin.siteC L i =
        (z - rot s p j) + (rot s p j - BadFin.siteC L i) := by ring
    have htri := norm_add_le (z - rot s p j) (rot s p j - BadFin.siteC L i)
    rw [← hadd] at htri
    linarith
  · intro ξ
    have hocc : occ3 L (BadFin.siteC L i) ξ ↔
        ∀ t : Fin 3, 0 < ξ.toMeasure (BadFin.disk L i t) := by
      rw [← notMem_occBad_iff]
      simp [occBad, pos_iff_ne_zero]
    rw [notMem_bad_iff hδ, hocc, lt_H_iff]
    simp [hδ, BadWeight.wt, GinibreLimit.JointWeight.WInf]
  · intro ξ hξ
    have hs := RepSel.rep_spec ξ (BadFin.diskC L i 0) (L / 5) hξ
    simpa only [siteRep, BadFin.disk, hcentre] using hs

end

end Ginibre.Limit.B7Count
