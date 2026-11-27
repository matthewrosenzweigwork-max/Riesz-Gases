import Mathlib.GroupTheory.Perm.ViaEmbedding
import Ginibre.Fluct.T2UncutWindow

/-! Retained marks and cyclic comparisons for the ordinary Ginibre charts. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn Ginibre.Dyn.SectorLift
open Ginibre.Fluct.T2.Core
open scoped ENNReal Topology RealInnerProductSpace Convex ProbabilityTheory

/-- Remove the counted mark and use its location as the new origin. -/
def rootedAt (ξ : Conf) (z : ℂ) : Conf :=
  GinibrePalm.shift (-z) (eraseAt ξ z)

private theorem measurable_rootedAt : Measurable (fun p : Conf × ℂ => rootedAt p.1 p.2) :=
  Ginibre.Dyn.TagLift.measurable_centredRemainder

private def retainedCount (A : Set Conf) (S : Set ℂ) (ξ : Conf) : ℝ≥0∞ :=
  ∫⁻ z, (S ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (z, rootedAt ξ z) ∂ξ.toMeasure

/-- Configurations with an occurrence in the search set whose centered remainder lies in the target set. -/
def retainedEvent (A : Set Conf) (S : Set ℂ) : Set Conf :=
  {ξ | 0 < retainedCount A S ξ}

private theorem measurable_retainedCount {A : Set Conf} {S : Set ℂ} (hA : MeasurableSet A)
    (hS : MeasurableSet S) : Measurable (retainedCount A S) :=
  GinibrePalm.measurable_atomIntegral (measurable_const.indicator (hS.prod hA))

private theorem measurableSet_retainedEvent {A : Set Conf} (hA : MeasurableSet A)
    {S : Set ℂ} (hS : MeasurableSet S) : MeasurableSet (retainedEvent A S) :=
  measurableSet_lt measurable_const (measurable_retainedCount hA hS)

private theorem retainedEvent_iff {A : Set Conf} {S : Set ℂ} {ξ : Conf} :
    ξ ∈ retainedEvent A S ↔ ∃ o : Occ ξ, o.1 ∈ S ∧ rootedAt ξ o.1 ∈ A := by
  change 0 < retainedCount A S ξ ↔ _
  rw [retainedCount, lintegral_eq_tsum_occ]
  simp only [pos_iff_ne_zero, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  apply exists_congr
  intro o
  by_cases h : (o.1, rootedAt ξ o.1) ∈ S ×ˢ A
  · simp [show o.1 ∈ S from h.1, show rootedAt ξ o.1 ∈ A from h.2]
  · simp [show ¬ (o.1 ∈ S ∧ rootedAt ξ o.1 ∈ A) from h]

private theorem retainedEvent_mono {A : Set Conf} {S T : Set ℂ} (h : S ⊆ T) :
    retainedEvent A S ⊆ retainedEvent A T := by
  intro ξ hξ
  obtain ⟨o, ho, ha⟩ := retainedEvent_iff.mp hξ
  exact retainedEvent_iff.mpr ⟨o, h ho, ha⟩

private theorem retainedEvent_univ_pos {A : Set Conf} (hA : MeasurableSet A) (hν : 0 < ν A) :
    0 < μ (retainedEvent A univ) := by
  let S := Metric.ball (0 : ℂ) 1
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hcamp : (∫⁻ ξ, retainedCount A S ξ ∂μ) =
      ENNReal.ofReal Real.pi⁻¹ * (volume S * ν A) := by
    unfold retainedCount rootedAt
    rw [← GinibrePalm.lintegral_palmCampbell (F := (S ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator (hS.prod hA)),
      show (fun _ : ℂ × Conf => (1 : ℝ≥0∞)) = 1 from rfl,
      lintegral_indicator_one (hS.prod hA), GinibrePalm.palmCampbell_eq_prod,
      Measure.prod_prod, Measure.smul_apply, smul_eq_mul, mul_assoc]
  have hvol : 0 < volume S := by
    exact Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hp : 0 < ∫⁻ ξ, retainedCount A S ξ ∂μ := by
    rw [hcamp]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      (ENNReal.mul_pos hvol.ne' hν.ne').ne'
  have hb : 0 < μ (retainedEvent A S) := by
    by_contra! h
    have hnull : μ (retainedEvent A S) = 0 := le_antisymm h bot_le
    have hmiss : ∀ᵐ ξ ∂μ, ξ ∉ retainedEvent A S :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hae : ∀ᵐ ξ ∂μ, retainedCount A S ξ = 0 :=
      hmiss.mono fun ξ hξ => le_antisymm (le_of_not_gt hξ) bot_le
    exact hp.ne' ((lintegral_eq_zero_iff (measurable_retainedCount hA hS)).mpr hae)
  exact hb.trans_le (measure_mono (retainedEvent_mono (subset_univ S)))

private theorem rootedAt_shift (ξ : Conf) (z a : ℂ) :
    rootedAt (GinibrePalm.shift a ξ) (z + a) = rootedAt ξ z := by
  unfold rootedAt
  rw [← GinibrePalm.shift_eraseAt, GinibrePalm.shift_shift]
  congr 1
  abel

private theorem retainedCount_shift (A : Set Conf) (S : Set ℂ) (hA : MeasurableSet A)
    (hS : MeasurableSet S) (a : ℂ) (ξ : Conf) :
    retainedCount A S (GinibrePalm.shift a ξ) =
      retainedCount A ((fun z : ℂ => z+a) ⁻¹' S) ξ := by
  unfold retainedCount
  have hF : Measurable (fun z : ℂ =>
      (S ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (z, rootedAt (GinibrePalm.shift a ξ) z)) :=
    (measurable_const.indicator (hS.prod hA)).comp
      (measurable_id.prodMk (measurable_rootedAt.comp (measurable_const.prodMk measurable_id)))
  rw [GinibrePalm.shift_toMeasure, lintegral_map hF (measurable_add_const a)]
  apply lintegral_congr
  intro z
  rw [rootedAt_shift]
  rfl

private theorem retainedEvent_shift (A : Set Conf) (hA : MeasurableSet A)
    (a : ℂ) (r : ℝ) :
    GinibrePalm.shift a ⁻¹' retainedEvent A (Metric.ball a r) =
      retainedEvent A (Metric.ball 0 r) := by
  ext ξ
  change 0 < retainedCount A (Metric.ball a r) (GinibrePalm.shift a ξ) ↔ _
  rw [retainedCount_shift A _ hA Metric.isOpen_ball.measurableSet]
  have heq : (fun z : ℂ => z+a) ⁻¹' Metric.ball a r = Metric.ball 0 r := by
    ext z
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [heq]
  rfl

private theorem retainedEvent_univ_shift (A : Set Conf) (hA : MeasurableSet A) (a : ℂ) :
    GinibrePalm.shift a ⁻¹' retainedEvent A univ = retainedEvent A univ := by
  ext ξ
  change 0 < retainedCount A univ (GinibrePalm.shift a ξ) ↔ _
  rw [retainedCount_shift A _ hA MeasurableSet.univ, preimage_univ]
  rfl

private theorem retained_miss_eq (A : Set Conf) (hA : MeasurableSet A) (a : ℂ) (r : ℝ) :
    μ (retainedEvent A univ \ retainedEvent A (Metric.ball a r)) =
      μ (retainedEvent A univ \ retainedEvent A (Metric.ball 0 r)) := by
  have hmap : μ.map (GinibrePalm.shift a) = μ := GinibrePalm.map_ginInf_shift a
  conv_lhs => rw [← hmap]
  rw [Measure.map_apply (GinibrePalm.measurable_shift a)
    ((measurableSet_retainedEvent hA MeasurableSet.univ).diff
      (measurableSet_retainedEvent hA Metric.isOpen_ball.measurableSet)),
    preimage_sdiff, retainedEvent_univ_shift A hA, retainedEvent_shift A hA]

private theorem retainedEvent_exhaustion (A : Set Conf) :
    (⋃ n : ℕ, retainedEvent A (Metric.ball 0 (n : ℝ))) = retainedEvent A univ := by
  apply subset_antisymm
  · exact iUnion_subset fun _ => retainedEvent_mono (subset_univ _)
  · intro ξ hξ
    obtain ⟨o, _, ho⟩ := retainedEvent_iff.mp hξ
    obtain ⟨n, hn⟩ := exists_nat_gt ‖o.1‖
    exact mem_iUnion.mpr ⟨n, retainedEvent_iff.mpr
      ⟨o, by simpa only [Metric.mem_ball, dist_zero_right] using hn, ho⟩⟩

/-- A finite list of arbitrarily placed centers has a common radius of positive
probability for simultaneous retained marks. The radius is independent of the centers. -/
theorem exists_retained_ball_radius {A : Set Conf} (hA : MeasurableSet A) (hν : 0 < ν A)
    (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ centers : Fin N → ℂ,
      0 < μ (retainedEvent A univ ∩ ⋂ j, retainedEvent A (Metric.ball (centers j) r)) := by
  let E := retainedEvent A univ
  let miss (n : ℕ) := E \ retainedEvent A (Metric.ball 0 (n : ℝ))
  have he : 0 < μ E := retainedEvent_univ_pos hA hν
  have hme := measurableSet_retainedEvent hA MeasurableSet.univ
  have hmeas (n : ℕ) : MeasurableSet (miss n) :=
    hme.diff (measurableSet_retainedEvent hA Metric.isOpen_ball.measurableSet)
  have hanti : Antitone miss := by
    intro i j hij
    exact sdiff_subset_sdiff_right (retainedEvent_mono
      (Metric.ball_subset_ball (by exact_mod_cast hij)))
  have hinf : (⋂ n, miss n) = ∅ := by
    rw [show (⋂ n, miss n) = E \ (⋃ n : ℕ, retainedEvent A (Metric.ball 0 (n : ℝ))) by
      ext ξ
      simp [miss, forall_and]]
    rw [retainedEvent_exhaustion, Set.sdiff_self]
  have hlim : Tendsto (fun n => μ (miss n)) atTop (𝓝 0) := by
    change Tendsto ((⇑μ) ∘ miss) atTop (𝓝 0)
    simpa only [hinf, measure_empty] using
      tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  let ε := μ E / ((N+1 : ℕ) : ℝ≥0∞)
  have hε : 0 < ε := ENNReal.div_pos he.ne' (ENNReal.natCast_ne_top _)
  have hbnd : ∀ᶠ n in atTop, μ (miss n) < ε := hlim.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hbnd
  refine ⟨(n+1 : ℕ), by positivity, fun centers => ?_⟩
  let missC (j : Fin N) := E \ retainedEvent A (Metric.ball (centers j) ((n+1 : ℕ) : ℝ))
  have hsum : μ (⋃ j, missC j) < μ E := by
    apply (measure_iUnion_le missC).trans_lt
    rw [tsum_fintype]
    have hδ : μ (miss (n+1)) < ε := hn _ (Nat.le_succ _)
    have hεfin : ε ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) (by positivity)
    have hmul : (N : ℝ≥0∞) * ε < μ E := by
      have hN : (N : ℝ≥0∞) < ((N+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self N
      calc
        _ < ((N+1 : ℕ) : ℝ≥0∞) * ε := ENNReal.mul_lt_mul_left hε.ne' hεfin hN
        _ = _ := by
          rw [mul_comm]
          exact ENNReal.div_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
    calc
      _ ≤ ∑ _j : Fin N, ε := Finset.sum_le_sum fun j _ =>
        (retained_miss_eq A hA (centers j) ((n+1 : ℕ) : ℝ)).trans_le hδ.le
      _ < _ := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id] using hmul
  by_contra! hnull
  have hcover :
      E ⊆ (E ∩ ⋂ j, retainedEvent A (Metric.ball (centers j) ((n+1 : ℕ) : ℝ))) ∪
        ⋃ j, missC j := by
    intro ξ hξ
    by_cases hg : ∀ j, ξ ∈ retainedEvent A (Metric.ball (centers j) ((n+1 : ℕ) : ℝ))
    · exact Or.inl ⟨hξ, mem_iInter.mpr hg⟩
    · obtain ⟨j, hj⟩ := not_forall.mp hg
      exact Or.inr (mem_iUnion.mpr ⟨j, hξ, hj⟩)
  have hineq := (measure_mono (μ := μ) hcover).trans (measure_union_le _ _)
  have hzero : μ (E ∩ ⋂ j, retainedEvent A (Metric.ball (centers j) ((n+1 : ℕ) : ℝ))) = 0 :=
    le_antisymm hnull bot_le
  change μ E ≤ μ (E ∩ ⋂ j, retainedEvent A (Metric.ball (centers j) ((n+1 : ℕ) : ℝ))) +
    μ (⋃ j, missC j) at hineq
  rw [hzero, zero_add] at hineq
  exact (not_lt_of_ge hineq) hsum

private theorem exists_ordered_chart_of_positive {G : Set Conf}
    (hG : MeasurableSet G) (hpos : 0 < μ G) (R : ℕ+) :
    ∃ m : ℕ, 0 < ordered R m (reinsert ⁻¹' G) := by
  have hB : MeasurableSet (window R) := Metric.isOpen_ball.measurableSet
  by_contra! hn
  have hcover : G ⊆ ⋃ m : ℕ, G ∩ sectorSet (window R) m := by
    intro ξ hξ
    obtain ⟨m, hm⟩ := ξ.count_nat (window R) hB Metric.isBounded_ball
    exact mem_iUnion.mpr ⟨m, hξ, hm⟩
  apply hpos.ne'
  have hzero : μ (⋃ m : ℕ, G ∩ sectorSet (window R) m) = 0 := measure_iUnion_null ?_
  · exact le_antisymm ((measure_mono hcover).trans (le_of_eq hzero)) bot_le
  intro m
  have hmap := (ginInf_ordered_reinsert R m).1
  have heq : ordered R m (reinsert ⁻¹' G) = μ (G ∩ sectorSet (window R) m) := by
    rw [← Measure.map_apply (measurable_reinsert m) hG, hmap, Measure.restrict_apply hG]
  exact heq.symm.trans (le_antisymm (hn m) bot_le)

private theorem occurs_in_window_slot {R : ℕ+} {m : ℕ}
    {p : Conf × (Fin m → ℂ)} (hp : p.1.toMeasure (window R) = 0)
    (o : Occ (reinsert p)) (ho : o.1 ∈ window R) :
    ∃ j, p.2 j = o.1 := by
  classical
  by_contra hn
  have hsing : MeasurableSet ({o.1} : Set ℂ) := measurableSet_singleton _
  have hzero : p.1.toMeasure {o.1} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr ho) hp
  have hmult : (mult (reinsert p) o.1 : ℝ≥0∞) = 0 := by
    rw [mult_cast]
    change (Ginibre.Core.Dict.addConf p.1 (ofTuple p.2)).toMeasure {o.1} = 0
    rw [Ginibre.Core.Dict.addConf_toMeasure, Measure.add_apply, hzero,
      ofTuple_toMeasure, conf_apply_eq_card _ hsing, zero_add, Nat.cast_eq_zero,
      Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hn ⟨j, (Finset.mem_filter.mp hj).2⟩
  have ho' : 0 < mult (reinsert p) o.1 := Nat.zero_le o.2.val |>.trans_lt o.2.isLt
  have hpos : (0 : ℝ≥0∞) < (mult (reinsert p) o.1 : ℝ≥0∞) := by exact_mod_cast ho'
  exact hpos.ne' hmult

private theorem exists_retained_chain {A : Set Conf} (hA : MeasurableSet A) (hν : 0 < ν A)
    (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (c : Fin (n+1) → ℂ),
      (∀ i j, i ≠ j → 2*r ≤ ‖c i - c j‖) →
      ∀ (R : ℕ+), (∀ j, Metric.ball (c j) r ⊆ window R) →
      ∃ m : ℕ, ∀ {P : Conf × (Fin m → ℂ) → Prop}, (∀ᵐ p ∂ordered R m, P p) →
        ∃ (p : Conf × (Fin m → ℂ)) (chain : Fin (n+1) ↪ Fin m),
          P p ∧ (∀ j, ‖p.2 (chain j) - c j‖ < r) ∧
            ∀ j, rootedAt (reinsert p) (p.2 (chain j)) ∈ A := by
  obtain ⟨r, hr, hcenters⟩ := exists_retained_ball_radius hA hν (n+1)
  refine ⟨r, hr, fun c hsep R hsub => ?_⟩
  let G := retainedEvent A univ ∩ ⋂ j, retainedEvent A (Metric.ball (c j) r)
  have hG : MeasurableSet G :=
    (measurableSet_retainedEvent hA MeasurableSet.univ).inter
      (MeasurableSet.iInter fun _ => measurableSet_retainedEvent hA Metric.isOpen_ball.measurableSet)
  obtain ⟨m, hm⟩ := exists_ordered_chart_of_positive hG (hcenters c) R
  refine ⟨m, fun {P} hP => ?_⟩
  have ha : ∀ᵐ p ∂ordered R m, p.1.toMeasure (window R) = 0 :=
    (ae_windowJoint μ Metric.isOpen_ball.measurableSet m).mono fun _ h => h.2
  obtain ⟨p, hp, hpp, hext⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm.ne'
    ((hP.and ha).filter_mono ae_restrict_le)
  have hchoose (j : Fin (n+1)) : ∃ i : Fin m,
      ‖p.2 i - c j‖ < r ∧ rootedAt (reinsert p) (p.2 i) ∈ A := by
    have hj : reinsert p ∈ retainedEvent A (Metric.ball (c j) r) := mem_iInter.mp hp.2 j
    obtain ⟨o, hball, ho⟩ := retainedEvent_iff.mp hj
    obtain ⟨i, hi⟩ := occurs_in_window_slot hext o (hsub j hball)
    exact ⟨i, by rwa [hi, ← dist_eq_norm], by rwa [hi]⟩
  choose i hi using hchoose
  have hinj : Function.Injective i := by
    intro j k heq
    by_contra hne
    have hre : c j - c k = (p.2 (i k) - c k) - (p.2 (i j) - c j) := by rw [heq]; abel
    have ht := norm_sub_le (p.2 (i k) - c k) (p.2 (i j) - c j)
    rw [← hre] at ht
    linarith [(hi j).1, (hi k).1, hsep j k hne]
  exact ⟨p, ⟨i, hinj⟩, hpp, fun j => (hi j).1, fun j => (hi j).2⟩

private theorem exists_bounded_value_set (u : D) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < ν {η | |RF.incl u η| ≤ B} := by
  by_contra! h
  have hcover : (⋃ n : ℕ, {η | |RF.incl u η| ≤ (n : ℝ)}) = univ := by
    apply eq_univ_of_forall
    intro η
    obtain ⟨n, hn⟩ := exists_nat_gt |RF.incl u η|
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hz : ν (⋃ n : ℕ, {η | |RF.incl u η| ≤ (n : ℝ)}) = 0 :=
    measure_iUnion_null fun n => le_antisymm (h (n : ℝ) (Nat.cast_nonneg n)) bot_le
  rw [hcover, measure_univ] at hz
  exact one_ne_zero hz

private theorem exists_chain_length {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ s * Real.sqrt ((n : ℝ)^2 + n) < n := by
  have hpos : 0 < 1 - s^2 := by nlinarith [mul_pos (sub_pos.mpr hs') (show 0 < 1+s by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (s^2 / (1-s^2)))
  have hn₁ : 1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn₂ := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hn)
  have hn₃ := mul_pos (show 0 < (n : ℝ) by linarith) (sub_pos.mpr hn₂)
  refine ⟨n, by exact_mod_cast hn₁.le, ?_⟩
  have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ)^2 + n by positivity)
  have hsq' : (s * Real.sqrt ((n : ℝ)^2+n))^2 = s^2*((n : ℝ)^2+n) := by
    rw [mul_pow, hsq]
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ s * Real.sqrt ((n : ℝ)^2+n) + n by positivity)
  nlinarith

private theorem center_sep {n : ℕ} {e : ℂ} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {i j : Fin (n+1)} (hij : i ≠ j) :
    δ ≤ ‖((i.val : ℝ) * δ) • e - ((j.val : ℝ) * δ) • e‖ := by
  rw [← sub_smul, ← sub_mul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  have hgap : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap hδ

/-- The chart comparisons imply the clock rate cannot be bounded strictly below one. -/
theorem chartCycles_implies_H5 (hcycles : ChartCycles) : H5 := by
  intro e u he hpin
  rintro ⟨s, hs, hs', hrate⟩
  obtain ⟨n, hn, hns⟩ := exists_chain_length hs hs'
  let a := s * Real.sqrt ((n : ℝ)^2+n)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have han : 0 < (n : ℝ) - a := sub_pos.mpr hns
  obtain ⟨B, hB, hν⟩ := exists_bounded_value_set u
  let A := {η : Conf | |RF.incl u η| ≤ B}
  have hA : MeasurableSet A :=
    measurableSet_le ((Lp.stronglyMeasurable (RF.incl u)).measurable.abs) measurable_const
  obtain ⟨r, hr, hchain⟩ := exists_retained_chain hA hν n
  let δ := 1 + max (2*r) ((2*r + 2*B + 2*r*a) / ((n : ℝ)-a))
  have hδr : 2*r < δ := by dsimp [δ]; linarith [le_max_left (2*r) ((2*r+2*B+2*r*a)/((n : ℝ)-a))]
  have hδ : 0 < δ := by linarith
  have hstrict : a * (δ+2*r) < n*δ - 2*r - 2*B := by
    have hh : (2*r+2*B+2*r*a)/((n : ℝ)-a) < δ := by
      dsimp [δ]
      linarith [le_max_right (2*r) ((2*r+2*B+2*r*a)/((n : ℝ)-a))]
    have h := (div_lt_iff₀ han).mp hh
    linarith [show δ*((n : ℝ)-a) = n*δ - δ*a by ring,
      show a*(δ+2*r) = δ*a + 2*r*a by ring]
  let c (j : Fin (n+1)) : ℂ := ((j.val : ℝ) * δ) • e
  obtain ⟨R, hR⟩ := exists_nat_gt ((n : ℝ)*δ + r)
  have hRpos : 0 < R := by
    have hnR : (0 : ℝ) < R := by
      apply lt_of_le_of_lt _ hR
      positivity
    exact_mod_cast hnR
  let R' : ℕ+ := ⟨R, hRpos⟩
  have hsub (j : Fin (n+1)) : Metric.ball (c j) r ⊆ window R' := by
    intro z hz
    have hz' : ‖z - c j‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hc : ‖c j‖ ≤ (n : ℝ)*δ := by
      change ‖((j.val : ℝ)*δ) • e‖ ≤ (n : ℝ)*δ
      rw [ norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he, mul_one]
      exact mul_le_mul_of_nonneg_right hj hδ.le
    change z ∈ Metric.ball 0 (R : ℝ)
    rw [Metric.mem_ball, dist_zero_right]
    have htriangle := norm_add_le (z-c j) (c j)
    rw [sub_add_cancel] at htriangle
    linarith
  obtain ⟨m, hm⟩ := hchain c (fun _ _ hij => hδr.le.trans (center_sep he hδ.le hij)) R' hsub
  obtain ⟨p, chain, hcycles', hnear, hret⟩ :=
    hm (hcycles e u s he hs hs' hpin hrate R' m)
  let x : Fin (n+1) → ℂ := p.2 ∘ chain
  change ∀ j, ‖x j - c j‖ < r at hnear
  have hdiff (i j : Fin (n+1)) : ‖(x i-x j)-(c i-c j)‖ ≤ 2*r := by
    rw [show (x i-x j)-(c i-c j) = (x i-c i)-(x j-c j) by abel]
    linarith [norm_sub_le (x i-c i) (x j-c j), hnear i, hnear j]
  have hnorm (i j : Fin (n+1)) : ‖x i-x j‖ ≤ ‖c i-c j‖ + 2*r := by
    have hh := norm_add_le ((x i-x j)-(c i-c j)) (c i-c j)
    rw [sub_add_cancel] at hh
    linarith [hdiff i j]
  have hclast : c (Fin.last n) - c 0 = ((n : ℝ)*δ) • e := by simp [c]
  have hcsucc (j : Fin n) : c j.succ - c j.castSucc = δ • e := by
    change ((j.succ.val : ℝ)*δ) • e - ((j.castSucc.val : ℝ)*δ) • e = δ • e
    rw [← sub_smul, Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
    congr 1
    ring
  let step := δ+2*r
  have hstep : 0 ≤ step := by dsimp [step]; linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlast : ‖x (Fin.last n)-x 0‖ ≤ n*step := by
    have hh := hnorm (Fin.last n) 0
    rw [hclast, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he, mul_one] at hh
    dsimp [step]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hr.le]
  have hnext (j : Fin n) : ‖x j.succ-x j.castSucc‖ ≤ step := by
    have hh := hnorm j.succ j.castSucc
    rwa [hcsucc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le, he, mul_one] at hh
  have hsum : (∑ j : Fin n, ‖x j.succ-x j.castSucc‖^2) ≤ n * step^2 := by
    simpa using (Finset.sum_le_sum fun j _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hnext j) 2) :
        (∑ j : Fin n, ‖x j.succ-x j.castSucc‖^2) ≤ ∑ _j : Fin n, step^2)
  have hc := hcycles' n chain
  change |markValue e u (x (Fin.last n)) (reinsert p) - markValue e u (x 0) (reinsert p)| ≤
    s * Real.sqrt (‖x (Fin.last n)-x 0‖^2 + ∑ j : Fin n, ‖x j.succ-x j.castSucc‖^2) at hc
  have hcompare : |markValue e u (x (Fin.last n)) (reinsert p) -
      markValue e u (x 0) (reinsert p)| ≤ a * step := by
    apply hc.trans
    have hh := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hlast 2) hsum
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) hs).trans_eq
    rw [show ((n : ℝ)*step)^2 + n*step^2 = ((n : ℝ)^2 + n)*step^2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hstep]
    simp only [a, mul_assoc]
  have hproj : n*δ-2*r ≤ inner ℝ e (x (Fin.last n)-x 0) := by
    have hh := (abs_real_inner_le_norm e ((x (Fin.last n)-x 0)-(c (Fin.last n)-c 0))).trans
      (by simpa only [he, one_mul] using hdiff (Fin.last n) 0)
    rw [inner_sub_right, hclast, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, abs_le] at hh
    linarith [hh.1]
  have hretₗ : |RF.incl u (rootedAt (reinsert p) (x (Fin.last n)))| ≤ B := hret (Fin.last n)
  have hret₀ : |RF.incl u (rootedAt (reinsert p) (x 0))| ≤ B := hret 0
  have hlow := le_abs_self (markValue e u (x (Fin.last n)) (reinsert p) -
    markValue e u (x 0) (reinsert p))
  have hval := hlow.trans hcompare
  unfold markValue at hval
  change inner ℝ e (x (Fin.last n)) + RF.incl u (rootedAt (reinsert p) (x (Fin.last n))) -
      (inner ℝ e (x 0) + RF.incl u (rootedAt (reinsert p) (x 0))) ≤ a*step at hval
  rw [inner_sub_right] at hproj
  change inner ℝ e (x (Fin.last n)) + RF.incl u (rootedAt (reinsert p) (x (Fin.last n))) -
      (inner ℝ e (x 0) + RF.incl u (rootedAt (reinsert p) (x 0))) ≤ a*(δ+2*r) at hval
  linarith only [hstrict, hproj, hval, (abs_le.mp hretₗ).1, (abs_le.mp hret₀).2]


private theorem reinsert_perm {m : ℕ} (η : Conf) (x : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    reinsert (η, Ginibre.Finite.permAct σ x) = reinsert (η,x) := by
  apply Conf.ext
  simp only [reinsert, Ginibre.Core.Dict.addConf_toMeasure, ofTuple_toMeasure,
    Ginibre.Finite.conf, Ginibre.Finite.permAct]
  congr 1
  exact Equiv.sum_comp σ (fun i => Measure.dirac (x i))

private theorem exists_chain_permutation {m n : ℕ} (chain : Fin (n+1) ↪ Fin m)
    (x : Fin m → ℂ) :
    ∃ σ : Equiv.Perm (Fin m), σ (chain 0) = chain (Fin.last n) ∧
      (∑ k, ‖x (σ k) - x k‖^2) =
        ‖x (chain (Fin.last n)) - x (chain 0)‖^2 +
          ∑ j : Fin n, ‖x (chain j.succ) - x (chain j.castSucc)‖^2 := by
  classical
  let ρ : Equiv.Perm (Fin (n+1)) := (finRotate (n+1)).symm
  let σ := Equiv.Perm.viaEmbedding ρ chain
  have hρ₀ : ρ 0 = Fin.last n := by
    apply (finRotate (n+1)).injective
    simp [ρ]
  have hρs (j : Fin n) : ρ j.succ = j.castSucc := by
    apply (finRotate (n+1)).injective
    simp [ρ]
  have hσ (j : Fin (n+1)) : σ (chain j) = chain (ρ j) :=
    Equiv.Perm.viaEmbedding_apply ρ chain j
  have hσ₀ : σ (chain 0) = chain (Fin.last n) := (hσ 0).trans (congrArg chain hρ₀)
  refine ⟨σ, hσ₀, ?_⟩
  have hsum : (∑ k ∈ (Finset.univ.map chain), ‖x (σ k) - x k‖^2) =
      ∑ k : Fin m, ‖x (σ k) - x k‖^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∉ Set.range chain := by
      rintro ⟨j, rfl⟩
      exact hk (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem ρ chain k hk', sub_self, norm_zero, zero_pow (by decide)]
  rw [← hsum, Finset.sum_map, Fin.sum_univ_succ, hσ₀]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hσ, hρs, norm_sub_rev]

private theorem windowVolume_perm {R : ℕ+} {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (Ginibre.Finite.permAct σ) (windowVolume R m) (windowVolume R m) := by
  let B := windowLabels (window R) m
  have hpre : Ginibre.Finite.permAct σ ⁻¹' B = B := by
    ext x
    change (∀ i, x (σ i) ∈ window R) ↔ ∀ i, x i ∈ window R
    exact ⟨fun h i => by simpa only [Equiv.apply_symm_apply] using h (σ.symm i), fun h i => h (σ i)⟩
  have h := (Ginibre.Finite.permAct_measurePreserving σ).restrict_preimage
    (measurableSet_windowLabels (B := window R) Metric.isOpen_ball.measurableSet m)
  rw [hpre] at h
  exact h

private theorem measurable_markValue_slot {m : ℕ} (e : ℂ) (u : D) (i : Fin m) :
    Measurable (fun p : Conf × (Fin m → ℂ) => markValue e u (p.2 i) (reinsert p)) := by
  have hx : Measurable (fun p : Conf × (Fin m → ℂ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((continuous_const.inner continuous_id).measurable.comp hx).add
    ((Lp.stronglyMeasurable (RF.incl u)).measurable.comp
      (measurable_rootedAt.comp ((measurable_reinsert m).prodMk hx)))

/-- The remaining sectional estimate, in an a.e. representative formulation. -/
def ChartSectionLipschitz : Prop :=
  ∀ (e : ℂ) (u : D) (s : ℝ), ‖e‖ = 1 → 0 ≤ s → s < 1 →
    DensityPin e u → (∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) →
    ∀ (R : ℕ+) (m : ℕ), 0 < m →
      ∀ᵐ η ∂(ordered R m).fst, ∀ i : Fin m, ∃ F : (Fin m → ℂ) → ℝ,
        (∀ᵐ x ∂windowVolume R m, F x = markValue e u (x i) (reinsert (η,x))) ∧
        ∀ x y, x ∈ windowLabels (window R) m → y ∈ windowLabels (window R) m →
          Function.Injective x → Function.Injective y →
          |F y - F x| ≤ s * Real.sqrt (∑ k, ‖y k - x k‖^2)

private theorem measurableSet_injective_tuple (m : ℕ) :
    MeasurableSet {x : Fin m → ℂ | Function.Injective x} := by
  have heq : {x : Fin m → ℂ | Function.Injective x} =
      ⋂ i : Fin m, ⋂ j : Fin m, {x | x i = x j → i = j} := by
    ext x
    simp [Function.Injective]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i = j
  · simp [h]
  · have he : {x : Fin m → ℂ | x i = x j}ᶜ = {x | x i = x j → i = j} := by
      ext x
      simp [h]
    rw [← he]
    exact (measurableSet_eq_fun (measurable_pi_apply i : Measurable (fun x : Fin m → ℂ => x i))
      (measurable_pi_apply j)).compl

private theorem ae_ordered_injective (R : ℕ+) (m : ℕ) :
    ∀ᵐ p ∂ordered R m, Function.Injective p.2 := by
  have hmap := (ginInf_ordered_reinsert R m).1
  have ha := ae_restrict_of_ae (s := sectorSet (window R) m) GinibreLimit.Simple.ginibre_simple
  rw [← hmap] at ha
  have hs : ∀ᵐ p ∂ordered R m, GinibreLimit.Simple.simple (reinsert p) :=
    (ae_map_iff (measurable_reinsert m).aemeasurable
      GinibreLimit.Simple.measurableSet_simple).mp ha
  filter_upwards [hs] with p hp
  intro i j hij
  by_contra hne
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun k => p.2 k ∈ ({p.2 i} : Set ℂ))
  have hcard : 1 < S.card := Finset.one_lt_card_iff.mpr
    ⟨i, j, by simp [S], by simp [S, hij], hne⟩
  have hle : (S.card : ℝ≥0∞) ≤ (mult (reinsert p) (p.2 i) : ℝ≥0∞) := by
    rw [mult_cast, reinsert, Ginibre.Core.Dict.addConf_toMeasure, Measure.add_apply,
      ofTuple_toMeasure, conf_apply_eq_card _ (measurableSet_singleton _)]
    exact le_add_self
  have h := hle.trans (show (mult (reinsert p) (p.2 i) : ℝ≥0∞) ≤ (1 : ℝ≥0∞) by
    exact_mod_cast hp (p.2 i))
  exact (not_lt_of_ge (by exact_mod_cast h : S.card ≤ 1)) hcard

/-- The sectional estimate gives the exact cyclic comparison on the ordered law. -/
theorem chartSectionLipschitz_implies_chartCycles (hsection : ChartSectionLipschitz) :
    ChartCycles := by
  intro e u s he hs hs' hpin hrate R m
  by_cases hm : 0 < m
  · let J := ordered R m
    let V := windowVolume R m
    let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
    let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
    let : SigmaFinite (windowVolume R m) := inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
    let Q (i : Fin m) (σ : Equiv.Perm (Fin m)) (p : Conf × (Fin m → ℂ)) : Prop :=
      p.2 ∈ windowLabels (window R) m → Function.Injective p.2 →
      |markValue e u (p.2 (σ i)) (reinsert p) - markValue e u (p.2 i) (reinsert p)| ≤
        s * Real.sqrt (∑ k, ‖p.2 (σ k) - p.2 k‖^2)
    have hQmeas (i : Fin m) (σ : Equiv.Perm (Fin m)) : MeasurableSet {p | Q i σ p} := by
      apply MeasurableSet.compl_iff.mp
      simp only [Q, compl_ofPred, not_imp]
      exact ((measurableSet_windowLabels Metric.isOpen_ball.measurableSet m).preimage measurable_snd).inter
        (((measurableSet_injective_tuple m).preimage measurable_snd).inter
          (measurableSet_le
            (((measurable_markValue_slot e u (σ i)).sub (measurable_markValue_slot e u i)).abs)
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              (Finset.measurable_sum Finset.univ fun k _ =>
                (((measurable_pi_apply (σ k)).comp measurable_snd).sub
                  ((measurable_pi_apply k).comp measurable_snd)).norm.pow_const 2)))).compl)
    have hQ (i : Fin m) (σ : Equiv.Perm (Fin m)) : ∀ᵐ p ∂J, Q i σ p := by
      obtain ⟨_, hJ, _⟩ := ginInf_ordered_rnDeriv R m
      have habs : J ≪ J.fst.prod V := by
        change ordered R m ≪ (ordered R m).fst.prod (windowVolume R m)
        conv_lhs => rw [hJ]
        exact withDensity_absolutelyContinuous _ _
      have he : ∀ᵐ p ∂J.fst.prod V, Q i σ p := (Measure.ae_prod_iff_ae_ae (hQmeas i σ)).mpr (by
        filter_upwards [hsection e u s he hs hs' hpin hrate R m hm] with η hη
        obtain ⟨F, hF, hL⟩ := hη i
        filter_upwards [hF, (windowVolume_perm (R := R) σ).quasiMeasurePreserving.ae hF] with x hx hσ
        intro hxwin hxin
        have hwin' : Ginibre.Finite.permAct σ x ∈ windowLabels (window R) m :=
          fun k => hxwin (σ k)
        have hxin' : Function.Injective (Ginibre.Finite.permAct σ x) := hxin.comp σ.injective
        have h := hL x (Ginibre.Finite.permAct σ x) hxwin hwin' hxin hxin'
        rw [hx, hσ, reinsert_perm] at h
        exact h)
      exact he.filter_mono habs.ae_le
    have hQall : ∀ᵐ p ∂J, ∀ i σ, Q i σ p :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun σ => hQ i σ
    filter_upwards [hQall, ae_ordered_injective R m, ae_windowJoint μ
      (B := window R) Metric.isOpen_ball.measurableSet m] with p hp hinj hwin
    intro n chain
    obtain ⟨σ, hi, hcost⟩ := exists_chain_permutation chain p.2
    have h := hp (chain 0) σ hwin.1 hinj
    rwa [hi, hcost] at h
  · exact Filter.Eventually.of_forall fun _ _ chain =>
      False.elim (hm (Nat.pos_of_ne_zero (fun hz => Fin.elim0 (hz ▸ chain 0))))


/-- The positive lower comparison is uniform on any compact set of distinct
tuples in a fixed sector, for almost every exterior. -/
theorem ae_ordered_density_lower_on_compact (R : ℕ+) (m : ℕ)
    {K : Set (Fin m → ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdistinct : ∀ x ∈ K, Function.Injective x) :
    let J := ordered R m
    let V := windowVolume R m
    ∀ᵐ η ∂J.fst, ∃ a : ℝ, 0 < a ∧
      ∀ᵐ x ∂V, x ∈ K → ENNReal.ofReal a ≤ J.rnDeriv (J.fst.prod V) (η,x) := by
  obtain ⟨_, _, hlower⟩ := ginInf_ordered_rnDeriv R m
  have hcont : Continuous (vdmSq (m := m)) := by
    unfold vdmSq
    fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  have hpos : 0 < vdmSq x₀ := by
    unfold vdmSq
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ((hdistinct x₀ hx₀).ne hij.ne))) 2
  filter_upwards [hlower] with η hη
  obtain ⟨b, hb, h⟩ := hη
  refine ⟨b * vdmSq x₀, mul_pos hb hpos, ?_⟩
  filter_upwards [h] with x hx hxK
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmin hxK) hb.le)).trans hx

/-- Campbell domination of the sum of the centred observations over the ordered slots. -/
theorem lintegral_window_roots (R : ℕ+) (m : ℕ) {f : Conf → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, ∑ i : Fin m, f (rootedAt (reinsert p) (p.2 i)) ∂ordered R m) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume (window R)) * ∫⁻ η, f η ∂ν := by
  let B := window R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let F (ξ : Conf) := ∫⁻ z in B, f (rootedAt ξ z) ∂ξ.toMeasure
  have hF : Measurable F := by
    have hm : Measurable (fun q : ℂ × Conf =>
        B.indicator (fun _ => f q.2) q.1) :=
      (hf.comp measurable_snd).indicator (measurable_fst hB)
    have ha := GinibrePalm.measurable_atomIntegral hm
    convert ha using 1
    funext ξ
    exact (lintegral_indicator hB _).symm
  have hmap := (ginInf_ordered_reinsert R m).1
  have hF' : (∫⁻ p, ∑ i : Fin m, f (rootedAt (reinsert p) (p.2 i)) ∂ordered R m) =
      ∫⁻ ξ, F ξ ∂μ.restrict (sectorSet B m) := by
    rw [← hmap, lintegral_map hF (measurable_reinsert m)]
    apply lintegral_congr_ae
    filter_upwards [(ginInf_ordered_reinsert R m).2] with p hp
    have hr := congrArg (fun ξ : Conf => ξ.toMeasure) (congrArg Prod.snd hp)
    change (reinsert p).toMeasure.restrict B = (ofTuple p.2).toMeasure at hr
    unfold F
    rw [hr, ofTuple_toMeasure, Ginibre.Finite.conf, lintegral_finsetSum_measure]
    simp [lintegral_dirac]
  rw [hF']
  apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
  have hG : Measurable (fun q : ℂ × Conf => B.indicator (fun _ => f q.2) q.1) :=
    (hf.comp measurable_snd).indicator (measurable_fst hB)
  calc
    _ = ∫⁻ q : ℂ × Conf, B.indicator (fun _ => f q.2) q.1 ∂GinibrePalm.palmCampbell := by
      rw [GinibrePalm.lintegral_palmCampbell hG]
      apply lintegral_congr
      intro ξ
      exact (lintegral_indicator hB _).symm
    _ = (ENNReal.ofReal Real.pi⁻¹ * volume (window R)) * (∫⁻ η, f η ∂ν) := by
      rw [GinibrePalm.palmCampbell_eq_prod, Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul,
        lintegral_prod _ hG.aemeasurable]
      have hinner (x : ℂ) : (∫⁻ y, B.indicator (fun _ : ℂ => f y) x ∂ν) =
          B.indicator (fun _ => ∫⁻ η, f η ∂ν) x := by
        by_cases hx : x ∈ B <;> simp [hx]
      simp_rw [hinner]
      rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
      ac_rfl
    _ ≤ _ := le_rfl

/-- Transfer any Borel a.e. Palm predicate to all marked slots of an ordered sector. -/
theorem ae_ordered_all_rooted (R : ℕ+) (m : ℕ) {A : Set Conf}
    (hA : MeasurableSet A) (hν : ∀ᵐ η ∂ν, η ∈ A) :
    ∀ᵐ p ∂ordered R m, ∀ i : Fin m, rootedAt (reinsert p) (p.2 i) ∈ A := by
  let f := Aᶜ.indicator (1 : Conf → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA.compl
  have hzero : ∫⁻ η, f η ∂ν = 0 := by
    change ∫⁻ η, Aᶜ.indicator (1 : Conf → ℝ≥0∞) η ∂ν = 0
    rw [lintegral_indicator_one hA.compl]
    exact mem_ae_iff.mp hν
  have hmeas (i : Fin m) : Measurable (fun p : Conf × (Fin m → ℂ) =>
      f (rootedAt (reinsert p) (p.2 i))) :=
    hf.comp (measurable_rootedAt.comp ((measurable_reinsert m).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  have hsum : (∫⁻ p, ∑ i : Fin m, f (rootedAt (reinsert p) (p.2 i)) ∂ordered R m) = 0 := by
    have h := lintegral_window_roots R m hf
    rw [hzero, mul_zero] at h
    exact le_antisymm h bot_le
  have ha := (lintegral_eq_zero_iff (Finset.measurable_sum _ fun i _ => hmeas i)).mp hsum
  filter_upwards [ha] with p hp i
  have hi : f (rootedAt (reinsert p) (p.2 i)) = 0 :=
    Finset.sum_eq_zero_iff.mp hp i (Finset.mem_univ _)
  by_contra hx
  simp [f, hx] at hi

/-- Transfer the Palm clock bound to every counted slot in the same ordered chart. -/
theorem ae_ordered_all_rate_le {e : ℂ} {u : D} {s : ℝ} (hpin : DensityPin e u)
    (h : ∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) (R : ℕ+) (m : ℕ) :
    ∀ᵐ p ∂ordered R m, ∀ i : Fin m,
      rateDensity e u (rootedAt (reinsert p) (p.2 i)) ≤ s^2 :=
  ae_ordered_all_rooted R m (measurableSet_le hpin.2.2 measurable_const) h


/-- Tuples in the fixed disk with distinct coordinates. -/
def distinctWindow (R : ℕ+) (m : ℕ) : Set (Fin m → ℂ) :=
  {x ∈ windowLabels (window R) m | Function.Injective x}

/-- The Euclidean product distance used by the clock gradient. -/
def chartTupleDist {m : ℕ} (x y : Fin m → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖x i - y i‖^2)

private theorem continuous_chartTupleDist {m : ℕ} :
    Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) => chartTupleDist p.1 p.2) := by
  unfold chartTupleDist
  fun_prop

private theorem chartTupleDist_comm {m : ℕ} (x y : Fin m → ℂ) :
    chartTupleDist x y = chartTupleDist y x := by
  unfold chartTupleDist
  simp_rw [norm_sub_rev _ (y _)]

private theorem chartTupleDist_mid {m : ℕ} (x y : Fin m → ℂ) :
    chartTupleDist x ((1/2 : ℝ) • x + (1/2 : ℝ) • y) =
      (1/2 : ℝ) * chartTupleDist x y := by
  unfold chartTupleDist
  have h (i : Fin m) : x i - ((1/2 : ℝ) • x + (1/2 : ℝ) • y) i =
      (1/2 : ℝ) • (x i - y i) := by
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  simp_rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]

private theorem dense_transverse {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (v : ℂ) (hv : v ≠ 0) :
    Dense {z : Fin m → ℂ | ((z i - z j) * star v).im ≠ 0} := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨z, hz⟩
  by_cases hn : ((z i - z j) * star v).im ≠ 0
  · exact ⟨z, hz, hn⟩
  let d : Fin m → ℂ := Pi.single i (Complex.I * v)
  let w (t : ℝ) := z + t • d
  have hc : Continuous w := by unfold w; fun_prop
  have hw₀ : w 0 ∈ U := by simpa [w] using hz
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 hw₀
  have ht : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  refine ⟨w (ε/2), hεU ht, ?_⟩
  have hz₀ : ((z i - z j) * star v).im = 0 := not_ne_iff.mp hn
  have hdi : d i = Complex.I * v := Pi.single_eq_same i _
  have hdj : d j = 0 := Pi.single_eq_of_ne hij.symm _
  change (((w (ε/2) i) - (w (ε/2) j)) * star v).im ≠ 0
  simp only [w, Pi.add_apply, Pi.smul_apply, hdi, hdj, smul_zero, add_zero]
  simp only [Complex.star_def] at hz₀ ⊢
  rw [show z i + (ε/2) • (Complex.I*v) - z j =
    (z i-z j) + (ε/2) • (Complex.I*v) by abel,
    add_mul, smul_mul_assoc, Complex.add_im, hz₀, Complex.smul_im, zero_add,
    mul_assoc, Complex.mul_conj, Complex.I_mul_im, Complex.ofReal_re]
  exact (mul_pos (by positivity) (Complex.normSq_pos.mpr hv)).ne'

private theorem dense_transverse_all {m : ℕ} (x : Fin m → ℂ) (hx : Function.Injective x) :
    Dense {z : Fin m → ℂ | ∀ i j, i ≠ j → ((z i-z j)*star (x i-x j)).im ≠ 0} := by
  let U (q : Fin m × Fin m) : Set (Fin m → ℂ) :=
    {z | q.1 ≠ q.2 → ((z q.1-z q.2)*star (x q.1-x q.2)).im ≠ 0}
  have heq : {z : Fin m → ℂ | ∀ i j, i ≠ j → ((z i-z j)*star (x i-x j)).im ≠ 0} =
      ⋂ q, U q := by
    ext z
    simp [U]
  rw [heq]
  apply dense_iInter_of_isOpen
  · intro ⟨i,j⟩
    by_cases h : i = j
    · simp [U, h]
    · simp only [U, h, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_ne_fun (by fun_prop) continuous_const
  · intro ⟨i,j⟩
    by_cases h : i = j
    · simp [U, h]
    · simpa [U, h] using dense_transverse h (x i-x j) (sub_ne_zero.mpr (hx.ne h))

private theorem segment_distinct_of_transverse {R : ℕ+} {m : ℕ}
    {x z : Fin m → ℂ} (hx : x ∈ distinctWindow R m)
    (hz : z ∈ windowLabels (window R) m)
    (h : ∀ i j, i ≠ j → ((z i-z j)*star (x i-x j)).im ≠ 0) :
    segment ℝ x z ⊆ distinctWindow R m := by
  rintro y ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨fun i => convex_ball (0 : ℂ) _ (hx.1 i) (hz i) ha hb hab, ?_⟩
  intro i j heq
  by_contra hij
  have he : a • (x i-x j) + b • (z i-z j) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply] at heq
    rw [smul_sub, smul_sub, show a • x i - a • x j + (b • z i - b • z j) =
      (a • x i + b • z i) - (a • x j + b • z j) by abel, heq, sub_self]
  have hh := congrArg (fun w : ℂ => (w * star (x i-x j)).im) he
  simp only [add_mul, smul_mul_assoc, Complex.add_im, Complex.smul_im, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_im, zero_add, mul_zero, zero_mul, Complex.zero_im, smul_eq_mul] at hh
  have hb₀ : b = 0 := (mul_eq_zero.mp hh).resolve_right (h i j hij)
  have ha₁ : a = 1 := by linarith
  exact hij (hx.2 (by simpa [ha₁, hb₀] using heq))

/-- In the collision-free sector, a two-segment detour has arbitrarily small
excess over the Euclidean distance of its endpoints. -/
theorem exists_ordered_two_segment_detour {R : ℕ+} {m : ℕ} {x y : Fin m → ℂ}
    (hx : x ∈ distinctWindow R m) (hy : y ∈ distinctWindow R m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Fin m → ℂ, segment ℝ x z ⊆ distinctWindow R m ∧
      segment ℝ z y ⊆ distinctWindow R m ∧
      chartTupleDist x z + chartTupleDist z y < chartTupleDist x y + ε := by
  let U := {z ∈ windowLabels (window R) m |
    chartTupleDist x z + chartTupleDist z y < chartTupleDist x y + ε}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · have hwin : windowLabels (window R) m = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' window R := by
        ext x
        simp [windowLabels]
      rw [hwin]
      exact isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (continuous_apply i)
    · exact isOpen_lt
        ((continuous_chartTupleDist.comp (continuous_const.prodMk continuous_id)).add
          (continuous_chartTupleDist.comp (continuous_id.prodMk continuous_const))) continuous_const
  let z₀ := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have h₀ : z₀ ∈ U := by
    refine ⟨fun i => convex_ball (0 : ℂ) _ (hx.1 i) (hy.1 i) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) + 1/2 = 1), ?_⟩
    have hz₀ : z₀ = (1/2 : ℝ) • y + (1/2 : ℝ) • x := add_comm _ _
    change chartTupleDist x z₀ + chartTupleDist z₀ y < chartTupleDist x y + ε
    rw [chartTupleDist_comm z₀ y, hz₀]
    conv_lhs => arg 1; rw [add_comm ((1/2 : ℝ) • y)]
    rw [chartTupleDist_mid, chartTupleDist_mid, chartTupleDist_comm y x]
    linarith
  have hD := (dense_transverse_all x hx.2).inter_of_isOpen_right
    (dense_transverse_all y hy.2) (by
      have he : {z : Fin m → ℂ | ∀ i j, i ≠ j → ((z i-z j)*star (y i-y j)).im ≠ 0} =
        ⋂ i : Fin m, ⋂ j : Fin m, {z | i ≠ j → ((z i-z j)*star (y i-y j)).im ≠ 0} := by
        ext z; simp
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases h : i = j
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, true_implies]
        exact isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨z, hz, hzx, hzy⟩ := hD.inter_open_nonempty U hU ⟨z₀, h₀⟩
  refine ⟨z, segment_distinct_of_transverse hx hz.1 hzx, ?_, hz.2⟩
  rw [segment_symm]
  exact segment_distinct_of_transverse hy hz.1 hzy


/-- Open obligation. Obtain a single section representative with the clock
bound along each segment contained in the distinct-tuple disk. -/
def ChartSegmentLipschitz : Prop :=
  ∀ (e : ℂ) (u : D) (s : ℝ), ‖e‖ = 1 → 0 ≤ s → s < 1 →
    DensityPin e u → (∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) →
    ∀ (R : ℕ+) (m : ℕ), 0 < m →
      ∀ᵐ η ∂(ordered R m).fst, ∀ i : Fin m, ∃ F : (Fin m → ℂ) → ℝ,
        (∀ᵐ x ∂windowVolume R m, F x = markValue e u (x i) (reinsert (η,x))) ∧
        ∀ x y, segment ℝ x y ⊆ distinctWindow R m →
          |F y - F x| ≤ s * chartTupleDist x y

/-- Collision-free detours extend a representative's straight-segment
estimate to all pairs of distinct tuples. -/
theorem chartSegmentLipschitz_implies_section (hsegment : ChartSegmentLipschitz) :
    ChartSectionLipschitz := by
  intro e u s he hs hs' hpin hrate R m hm
  filter_upwards [hsegment e u s he hs hs' hpin hrate R m hm] with η hη i
  obtain ⟨F, hF, hL⟩ := hη i
  refine ⟨F, hF, fun x y hxwin hywin hxin hyin => ?_⟩
  change |F y - F x| ≤ s * chartTupleDist y x
  rw [chartTupleDist_comm y x]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hscale : 0 < ε / (s+1) := div_pos hε (by linarith)
  obtain ⟨z, hxz, hzy, hlength⟩ := exists_ordered_two_segment_detour
    (R := R) ⟨hxwin, hxin⟩ ⟨hywin, hyin⟩ hscale
  have hbound := (abs_sub_le (F y) (F z) (F x)).trans
    (add_le_add (hL z y hzy) (hL x z hxz))
  have hδ : s * (ε / (s+1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s+1)]
    nlinarith
  rw [add_comm (s * chartTupleDist z y), ← mul_add] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left hlength.le hs).trans
    (by rw [mul_add]; exact add_le_add_right hδ _))


private theorem erase_reinsert_toMeasure {m : ℕ} (p : Conf × (Fin m → ℂ)) (i : Fin m) :
    (eraseAt (reinsert p) (p.2 i)).toMeasure =
      p.1.toMeasure + ∑ j ∈ Finset.univ.erase i, Measure.dirac (p.2 j) := by
  classical
  let M : Measure ℂ := p.1.toMeasure + ∑ j ∈ Finset.univ.erase i, Measure.dirac (p.2 j)
  have hins : (reinsert p).toMeasure = M + Measure.dirac (p.2 i) := by
    simp only [M, reinsert, Ginibre.Core.Dict.addConf_toMeasure, ofTuple_toMeasure,
      Ginibre.Finite.conf, add_assoc]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi : 1 ≤ (reinsert p).toMeasure {p.2 i} := by
    rw [hins, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have hh := (eraseAt_add (reinsert p) (p.2 i) hi).symm.trans hins
  have hc := congrArg (fun Q : Measure ℂ => Q - Measure.dirac (p.2 i)) hh
  simpa only [Measure.add_sub_cancel] using hc

private theorem interior_occEnergy_le {m : ℕ} (p : Conf × (Fin m → ℂ)) (u : D) (i : Fin m)
    (hfin : occEnergy u (rootedAt (reinsert p) (p.2 i)) < ∞) :
    (∑ j ∈ Finset.univ.erase i,
      ‖occ u (rootedAt (reinsert p) (p.2 i), p.2 j - p.2 i)‖^2) ≤
        (occEnergy u (rootedAt (reinsert p) (p.2 i))).toReal := by
  classical
  let η := rootedAt (reinsert p) (p.2 i)
  let f (z : ℂ) := ENNReal.ofReal (‖occ u (η,z)‖^2)
  let E := occEnergy u η
  have hmeas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      (((Lp.stronglyMeasurable (occ u)).measurable.comp
        (measurable_const.prodMk measurable_id)).norm.pow_const 2)
  have hle : (∑ j ∈ Finset.univ.erase i, f (p.2 j - p.2 i)) ≤ E := by
    change _ ≤ ∫⁻ z, f z ∂η.toMeasure
    have hshift := GinibrePalm.shift_toMeasure (-p.2 i) (eraseAt (reinsert p) (p.2 i))
    change η.toMeasure = _ at hshift
    rw [hshift, lintegral_map hmeas (measurable_add_const _), erase_reinsert_toMeasure,
      lintegral_add_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac, ← sub_eq_add_neg]
    exact le_add_self
  have hr := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.ofReal_ne_top)] at hr
  simpa only [f, η, E, ENNReal.toReal_ofReal (sq_nonneg _)] using hr

/-- The candidate vector of laboratory derivatives on the interior slots
has squared length bounded by the Palm rate. The non-marked terms use the
centered positions of the residual occurrences. -/
theorem ae_ordered_interior_rate_le {e : ℂ} {u : D} {s : ℝ} (hpin : DensityPin e u)
    (h : ∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) (R : ℕ+) (m : ℕ) :
    ∀ᵐ p ∂ordered R m, ∀ i : Fin m,
      let η := rootedAt (reinsert p) (p.2 i)
      ‖e - common u η‖^2 +
        (∑ j ∈ Finset.univ.erase i, ‖occ u (η, p.2 j - p.2 i)‖^2) ≤ s^2 := by
  classical
  have hmeas : Measurable (occEnergy u) :=
    (((Lp.stronglyMeasurable (occ u)).measurable).norm.pow_const 2).ennreal_ofReal.lintegral_kernel_prod_right'
      (κ := Ginibre.ConfSpace.Campbell.confKernel)
  have hfin := ae_ordered_all_rooted R m
    (measurableSet_lt hmeas (measurable_const (a := (∞ : ℝ≥0∞)))) hpin.1
  filter_upwards [ae_ordered_all_rate_le hpin h R m, hfin] with p hp hfinite i
  exact (add_le_add_right (interior_occEnergy_le p u i (hfinite i)) _).trans (hp i)


/-- A summable Palm error remains summable in the conditional ordered window,
simultaneously over its marked slots, for almost every exterior. -/
theorem ae_ordered_section_error_summable (R : ℕ+) (m : ℕ) (err : ℕ → Conf → ℝ≥0∞)
    (hmeas : ∀ k, Measurable (err k)) (hsum : (∑' k, ∫⁻ η, err k η ∂ν) < ∞) :
    let J := ordered R m
    letI : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
    letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
    ∀ᵐ ζ ∂J.fst,
      (∫⁻ x, ∑' k, ∑ i : Fin m, err k (rootedAt (reinsert (ζ,x)) (x i))
        ∂J.condKernel ζ) < ∞ := by
  let J := ordered R m
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
  let F (p : Conf × (Fin m → ℂ)) := ∑' k, ∑ i : Fin m, err k (rootedAt (reinsert p) (p.2 i))
  have hM (k : ℕ) : Measurable
      (fun p : Conf × (Fin m → ℂ) => ∑ i : Fin m, err k (rootedAt (reinsert p) (p.2 i))) :=
    Finset.measurable_sum Finset.univ fun i _ => (hmeas k).comp
      (measurable_rootedAt.comp ((measurable_reinsert m).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  have hF : Measurable F := Measurable.tsum hM
  have hmass : ENNReal.ofReal Real.pi⁻¹ * volume (window R) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hfin : (∫⁻ p, F p ∂J) < ∞ := by
    unfold F
    rw [lintegral_tsum fun k => (hM k).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun k => lintegral_window_roots R m (hmeas k)).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hmass hsum
  have hD : J.fst ⊗ₘ J.condKernel = J :=
    windowJoint_disintegrate μ (window R) m
  have hinner : Measurable (fun ζ => ∫⁻ x, F (ζ,x) ∂J.condKernel ζ) :=
    hF.lintegral_kernel_prod_right' (κ := J.condKernel)
  apply ae_lt_top hinner
  rw [← Measure.lintegral_compProd hF, hD]
  exact hfin.ne


/-- On each compact collision-free chart, the same sum is Lebesgue
integrable for almost every exterior. -/
theorem ae_ordered_compact_error_summable (R : ℕ+) (m : ℕ) (err : ℕ → Conf → ℝ≥0∞)
    (hmeas : ∀ k, Measurable (err k)) (hsum : (∑' k, ∫⁻ η, err k η ∂ν) < ∞)
    {K : Set (Fin m → ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsub : K ⊆ distinctWindow R m) :
    ∀ᵐ ζ ∂(ordered R m).fst,
      (∫⁻ x in K, ∑' k, ∑ i : Fin m, err k (rootedAt (reinsert (ζ,x)) (x i))
        ∂volume) < ∞ := by
  let J := ordered R m
  let V := windowVolume R m
  let w := J.rnDeriv (J.fst.prod V)
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
  have hms : MeasurableSet K := hK.isClosed.measurableSet
  have hV : V.restrict K = volume.restrict K := by
    unfold V windowVolume
    rw [Measure.restrict_restrict hms, inter_eq_left.mpr (fun x hx => (hsub hx).1)]
  filter_upwards [ae_ordered_section_error_summable R m err hmeas hsum,
    ginInf_ordered_condKernel_eq_rnDeriv R m,
    ae_ordered_density_lower_on_compact R m hK hKne (fun x hx => (hsub hx).2)]
    with ζ hfin hrow hlower
  obtain ⟨a, ha, hbound⟩ := hlower
  let F (x : Fin m → ℂ) := ∑' k, ∑ i : Fin m, err k (rootedAt (reinsert (ζ,x)) (x i))
  have hF : Measurable F := Measurable.tsum fun k =>
    Finset.measurable_sum Finset.univ fun i _ => (hmeas k).comp
      (measurable_rootedAt.comp (((measurable_reinsert m).comp
        (measurable_const.prodMk measurable_id)).prodMk (measurable_pi_apply i)))
  have hw : Measurable (fun x => w (ζ,x)) :=
    (J.measurable_rnDeriv _).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ x, F x ∂J.condKernel ζ) < ∞ at hfin
  rw [hrow, lintegral_withDensity_eq_lintegral_mul V hw hF] at hfin
  have hl : (∫⁻ x in K, ENNReal.ofReal a * F x ∂V) < ∞ := by
    apply lt_of_le_of_lt _ hfin
    apply (lintegral_mono_ae (μ := V.restrict K) ?_).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem hms] with x hx hxK
    change ENNReal.ofReal a * F x ≤ w (ζ,x) * F x
    exact mul_le_mul_of_nonneg_right (hx hxK) (show 0 ≤ F x from bot_le)
  rw [lintegral_const_mul _ hF, hV] at hl
  change (∫⁻ x in K, F x ∂volume) < ∞
  by_contra! hf
  rw [top_unique hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hl
  exact (lt_irrefl _) hl

end Ginibre.Fluct.T2
