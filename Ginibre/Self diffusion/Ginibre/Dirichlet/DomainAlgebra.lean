import Ginibre.Dirichlet.CommonNest
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Bounded products and countable seeds for the domain algebra of a compact regular form. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Topology RealInnerProductSpace

section Windows

variable (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]

/-- An enumerated open basis closed under finite unions, with the empty window included. -/
theorem exists_window_basis :
    ∃ base : ℕ → Set X, (∀ n, IsOpen (base n)) ∧ IsTopologicalBasis (range base) ∧
      ∅ ∈ range base ∧ ∀ i j, base i ∪ base j ∈ range base := by
  classical
  let W (s : Finset (countableBasis X)) : Set X := {x | ∃ b ∈ s, x ∈ (b : Set X)}
  have hone (b : countableBasis X) : W {b} = b.1 := by
    ext x
    change (∃ c ∈ ({b} : Finset (countableBasis X)), x ∈ (c : Set X)) ↔ x ∈ b.1
    simp only [Finset.mem_singleton, exists_eq_left]
  have hempty : W ∅ = ∅ := by
    ext x
    change (∃ b ∈ (∅ : Finset (countableBasis X)), x ∈ (b : Set X)) ↔ False
    simp
  have hopen (s : Finset (countableBasis X)) : IsOpen (W s) := by
    have h : W s = ⋃ b : countableBasis X, ⋃ (_ : b ∈ s), (b : Set X) := by
      ext x
      simp only [W, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [h]
    exact isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis b.2
  have hb : IsTopologicalBasis (range W) := by
    apply (isBasis_countableBasis X).isTopologicalBasis_of_exists_subset
    · rintro _ ⟨s, rfl⟩
      exact hopen s
    · intro U hU x hx
      exact ⟨U, ⟨{⟨U, hU⟩}, hone ⟨U, hU⟩⟩, hx, Subset.rfl⟩
  have hU (s t : Finset (countableBasis X)) : W (s ∪ t) = W s ∪ W t := by
    ext x
    change (∃ b ∈ s ∪ t, x ∈ (b : Set X)) ↔
      (∃ b ∈ s, x ∈ (b : Set X)) ∨ (∃ b ∈ t, x ∈ (b : Set X))
    simp only [Finset.mem_union]
    exact ⟨fun ⟨b, h, hx⟩ => h.imp (fun hs => ⟨b, hs, hx⟩) (fun ht => ⟨b, ht, hx⟩),
      fun h => h.elim (fun ⟨b, hs, hx⟩ => ⟨b, Or.inl hs, hx⟩)
        (fun ⟨b, ht, hx⟩ => ⟨b, Or.inr ht, hx⟩)⟩
  obtain ⟨base, hr⟩ := (countable_range W).exists_eq_range
    (show (range W).Nonempty from ⟨∅, ⟨∅, hempty⟩⟩)
  have hmem (n : ℕ) : base n ∈ range W := by
    rw [hr]
    exact mem_range_self n
  refine ⟨base, fun n => ?_, ?_, ?_, fun i j => ?_⟩
  · obtain ⟨s, hs⟩ := hmem n
    rw [← hs]
    exact hopen s
  · simpa only [hr] using hb
  · rw [← hr]
    exact ⟨∅, hempty⟩
  · obtain ⟨s, hs⟩ := hmem i
    obtain ⟨t, ht⟩ := hmem j
    rw [← hr]
    exact ⟨s ∪ t, (hU s t).trans (congrArg₂ (· ∪ ·) hs ht)⟩

end Windows

variable {X D : Type*} [MeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (Lp ℝ 2 μ) D)

/-- Unit clipping contracts the graph norm by the Dirichlet inequality. -/
private theorem exists_clip_graph_bound (hD : F.IsDirichlet) (u : D) :
    ∃ v : D, (∀ᵐ x ∂μ, F.incl v x = max 0 (min 1 (F.incl u x))) ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨v, hv, hE⟩ := hD u
  have hV : ‖F.incl v‖ ≤ ‖F.incl u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with x hx
    simp only [hx, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ max 0 (min 1 (F.incl u x)) from le_max_left _ _)]
    exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
  have h : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [F.graph_norm_sq, F.graph_norm_sq]
    exact add_le_add (by gcongr) hE
  exact ⟨v, hv, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h⟩

/-- A bounded form value has a positive part in the domain, with a graph-norm bound. -/
private theorem exists_positive_part (hD : F.IsDirichlet) (u : D) {C : ℝ} (hC : 0 < C)
    (hu : ∀ᵐ x ∂μ, F.incl u x ≤ C) :
    ∃ v : D, (∀ᵐ x ∂μ, F.incl v x = max 0 (F.incl u x)) ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨w, hw, hb⟩ := F.exists_clip_graph_bound hD (C⁻¹ • u)
  refine ⟨C • w, ?_, ?_⟩
  · rw [map_smul]
    have hs : F.incl (C⁻¹ • u) =ᵐ[μ] fun x => C⁻¹ * F.incl u x := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_smul C (F.incl w), hw, hu, hs] with x h₁ h₂ hx h₃
    have hz : C⁻¹ * F.incl u x ≤ 1 := by
      rw [← div_eq_inv_mul]
      exact (div_le_one hC).2 hx
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃, min_eq_right hz]
    rw [mul_max_of_nonneg _ _ hC.le, mul_zero, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  · rw [norm_smul, Real.norm_of_nonneg hC.le]
    calc
      _ ≤ C * ‖C⁻¹ • u‖ := mul_le_mul_of_nonneg_left hb hC.le
      _ = ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← mul_assoc,
        mul_inv_cancel₀ hC.ne', one_mul]

section ContinuousSeeds

variable [TopologicalSpace X] [CompactSpace X]

/-- Regularity and unit clipping represent the constant one in the compact form domain. -/
theorem exists_incl_ae_eq_one_compact (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) :
    ∃ u : D, ∀ᵐ x ∂μ, F.incl u x = 1 := by
  obtain ⟨b, ⟨u, hu⟩, hb⟩ :=
    Metric.mem_closure_iff.mp (hreg.2 (1 : C(X, ℝ))) (1 / 2) (by norm_num)
  obtain ⟨v, hv, _⟩ := hD ((2 : ℝ) • u)
  refine ⟨v, ?_⟩
  have hm : F.incl ((2 : ℝ) • u) =ᵐ[μ] (2 : ℝ) • ⇑(F.incl u) := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [hv, hu, hm] with x hx hux hmx
  have hnear := (ContinuousMap.dist_apply_le_dist (f := (1 : C(X, ℝ))) (g := b) x).trans_lt hb
  change dist (1 : ℝ) (b x) < 1 / 2 at hnear
  rw [Real.dist_eq, abs_lt] at hnear
  rw [hx, hmx, Pi.smul_apply, hux, smul_eq_mul, min_eq_left (by linarith [hnear.2])]
  norm_num

private def absContinuous (b : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => |b x|, continuous_abs.comp b.continuous⟩

private theorem absContinuous_in_domain (hD : F.IsDirichlet) {b : C(X, ℝ)}
    (hb : ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ)) :
    ∃ v : D, F.incl v =ᵐ[μ] (absContinuous b : X → ℝ) := by
  obtain ⟨u, hu⟩ := hb
  let B := max 1 ‖b‖
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (x : X) : |b x| ≤ B :=
    (by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm x : |b x| ≤ ‖b‖).trans
      (le_max_right _ _)
  obtain ⟨v, hv, _⟩ := F.exists_positive_part hD u hB
    (hu.mono fun x hx => hx ▸ (le_abs_self (b x)).trans (hbound x))
  have hn : F.incl (-u) =ᵐ[μ] fun x => -b x := by
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (hu.mono fun x hx => congrArg Neg.neg hx)
  obtain ⟨w, hw, _⟩ := F.exists_positive_part hD (-u) hB
    (hn.mono fun x hx => hx ▸ (neg_le_abs (b x)).trans (hbound x))
  refine ⟨v + w, ?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (F.incl v) (F.incl w), hv, hw, hu, hn]
    with x h₁ h₂ h₃ h₄ h₅
  change _ = |b x|
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  by_cases h : 0 ≤ b x
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · have hn := le_of_not_ge h
    rw [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), zero_add, abs_of_nonpos hn]

private def seedStage (A : Set C(X, ℝ)) : ℕ → Set C(X, ℝ)
  | 0 => A
  | n+1 => let S := seedStage A n
    S ∪ (absContinuous '' S ∪
      (image2 (· + ·) S S ∪ image2 (fun (q : ℚ) b => (q : ℝ) • b) univ S))

omit [MeasurableSpace X] [CompactSpace X] in
private theorem seedStage_mono (A : Set C(X, ℝ)) : Monotone (seedStage A) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

omit [MeasurableSpace X] [CompactSpace X] in
private theorem seedStage_countable {A : Set C(X, ℝ)} (hc : A.Countable) :
    ∀ n, (seedStage A n).Countable
  | 0 => hc
  | n+1 =>
    let h := seedStage_countable hc n
    h.union ((h.image _).union ((h.image2 h _).union (countable_univ.image2 h _)))

private theorem seedStage_domain (hD : F.IsDirichlet) {A : Set C(X, ℝ)}
    (hA : ∀ b ∈ A, ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ)) :
    ∀ n b, b ∈ seedStage A n → ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ)
  | 0, b, hb => hA b hb
  | n+1, b, hb => by
    have ih := seedStage_domain hD hA n
    rcases hb with hb | (⟨c, hc, rfl⟩ | ⟨c, hc, d, hd, rfl⟩ | ⟨q, _, c, hc, rfl⟩)
    · exact ih b hb
    · exact F.absContinuous_in_domain hD (ih c hc)
    · obtain ⟨u, hu⟩ := ih c hc
      obtain ⟨v, hv⟩ := ih d hd
      refine ⟨u + v, ?_⟩
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (hu.add hv)
    · obtain ⟨u, hu⟩ := ih c hc
      refine ⟨(q : ℝ) • u, ?_⟩
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans (hu.const_smul _)

/-- A countable uniformly dense collection of continuous domain representatives, closed
under addition, absolute value and rational scaling, and containing one. -/
theorem exists_continuous_domain_seeds [SecondCountableTopology X] [T2Space X]
    [MetrizableSpace X] (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) :
    ∃ B : Set C(X, ℝ), B.Countable ∧ Dense B ∧
      (∀ b ∈ B, ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ)) ∧
      (1 : C(X, ℝ)) ∈ B ∧
      (∀ b ∈ B, ∃ c ∈ B, ∀ x, c x = |b x|) ∧
      (∀ b ∈ B, ∀ c ∈ B, b + c ∈ B) ∧
      (∀ (q : ℚ) b, b ∈ B → (q : ℝ) • b ∈ B) := by
  classical
  obtain ⟨A, hAs, hAc, hAd⟩ := hreg.2.exists_countable_dense_subset
  let A' := insert (1 : C(X, ℝ)) A
  let B : Set C(X, ℝ) := ⋃ n, seedStage A' n
  have hA' : ∀ b ∈ A', ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ) := by
    intro b hb
    rcases mem_insert_iff.mp hb with rfl | hb
    · exact F.exists_incl_ae_eq_one_compact hD hreg
    · exact hAs hb
  have memB (n : ℕ) {b : C(X, ℝ)} (hb : b ∈ seedStage A' n) : b ∈ B :=
    mem_iUnion.2 ⟨n, hb⟩
  refine ⟨B, countable_iUnion (seedStage_countable (hAc.insert _)),
    hAd.mono (fun b hb => memB 0 (mem_insert_of_mem _ hb)), ?_,
    memB 0 (mem_insert _ _), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact F.seedStage_domain hD hA' n b hn
  · intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact ⟨absContinuous b, memB (n+1) (Or.inr (Or.inl (mem_image_of_mem _ hn))), fun _ => rfl⟩
  · intro b hb c hc
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    obtain ⟨m, hm⟩ := mem_iUnion.mp hc
    exact memB (max n m + 1) (Or.inr (Or.inr (Or.inl
      (mem_image2_of_mem (seedStage_mono A' (le_max_left _ _) hn)
        (seedStage_mono A' (le_max_right _ _) hm)))))
  · intro q b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact memB (n+1) (Or.inr (Or.inr (Or.inr (mem_image2_of_mem (mem_univ q) hn))))

end ContinuousSeeds

section Squaring

/-- Approximate preimages with a uniform Hilbert norm bound lift their value limit.
The proof minimizes the norm on nested closed convex sets of approximate preimages. -/
private theorem exists_bounded_preimage_of_tendsto (i : D →L[ℝ] Lp ℝ 2 μ)
    (v : ℕ → D) {R : ℝ} {y : Lp ℝ 2 μ} (hb : ∀ n, ‖v n‖ ≤ R)
    (hy : Tendsto (fun n => i (v n)) atTop (𝓝 y)) : ∃ u : D, i u = y ∧ ‖u‖ ≤ R := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let C (n : ℕ) := Metric.closedBall (0 : D) R ∩ i ⁻¹' Metric.closedBall y (ε n)
  have hclose n : IsClosed (C n) :=
    Metric.isClosed_closedBall.inter (Metric.isClosed_closedBall.preimage i.continuous)
  have hconv n : Convex ℝ (C n) :=
    (convex_closedBall _ _).inter ((convex_closedBall y (ε n)).linear_preimage i.toLinearMap)
  have hnonempty n : (C n).Nonempty := by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hy (ε n) (by dsimp [ε]; positivity)
    exact ⟨v m, by simpa using hb m, (hm m le_rfl).le⟩
  have hanti : Antitone C := by
    intro n m hnm w hw
    refine ⟨hw.1, (show dist (i w) y ≤ ε m from hw.2).trans ?_⟩
    dsimp [ε]
    gcongr
  choose u hu hmin using
    fun n => exists_norm_eq_iInf_of_complete_convex (hnonempty n)
      (hclose n).isComplete (hconv n) (0 : D)
  have huR n : ‖u n‖ ≤ R := by simpa using (hu n).1
  let b (n : ℕ) := ‖u n‖ ^ 2
  have hdist {n m : ℕ} (hnm : n ≤ m) : dist (u n) (u m) ^ 2 ≤ b m - b n := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero (hconv n) (hu n)).mp
      (hmin n) (u m) (hanti hnm (hu m))
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    rw [dist_eq_norm, norm_sub_sq_real]
    dsimp [b]
    linarith
  have hmono : Monotone b := fun n m hnm =>
    le_of_sub_nonneg ((sq_nonneg (dist (u n) (u m))).trans (hdist hnm))
  have hR : BddAbove (range b) :=
    ⟨R ^ 2, forall_mem_range.mpr fun n => by dsimp [b]; gcongr; exact huR n⟩
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ m, b m) - b n))
    · intro n m hnm
      exact Real.le_sqrt_of_sq_le ((hdist hnm).trans (sub_le_sub_right (le_ciSup hR m) _))
    · simpa using ((tendsto_const_nhds (x := ⨆ m, b m)).sub
        (tendsto_atTop_ciSup hmono hR)).sqrt
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hall n : w ∈ C n :=
    (hclose n).mem_of_tendsto hw ((eventually_ge_atTop n).mono fun m hm => hanti hm (hu m))
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : dist (i w) y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hε fun n => (hall n).2
  exact ⟨w, dist_le_zero.mp hh, by simpa using (hall 0).1⟩

private theorem exists_ramp (hD : F.IsDirichlet) (u : D)
    (hu : 0 ≤ᵐ[μ] F.incl u) {s : ℝ} (hs : 0 ≤ s) :
    ∃ w : D, (∀ᵐ x ∂μ, F.incl w x = max 0 (F.incl u x - s)) ∧ ‖w‖ ≤ 2 * ‖u‖ := by
  rcases eq_or_lt_of_le hs with e | hp
  · subst s
    refine ⟨u, hu.mono (fun x hx => ?_), by linarith [norm_nonneg u]⟩
    change 0 ≤ F.incl u x at hx
    rw [sub_zero, max_eq_right hx]
  obtain ⟨v, hv, hb⟩ := F.exists_clip_graph_bound hD (s⁻¹ • u)
  refine ⟨u - s • v, ?_, ?_⟩
  · rw [map_sub, map_smul]
    have hu' : F.incl (s⁻¹ • u) =ᵐ[μ] (s⁻¹ : ℝ) • ⇑(F.incl u) := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_sub (F.incl u) (s • F.incl v),
      Lp.coeFn_smul s (F.incl v), hv, hu, hu'] with x h₁ h₂ hx hux h₃
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, hx, h₃, Pi.smul_apply, smul_eq_mul]
    rw [max_eq_right (le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hs) hux)),
      mul_min_of_nonneg _ _ hs, mul_one, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    by_cases h : F.incl u x ≤ s
    · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
    · rw [min_eq_left (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  · calc
      ‖u - s • v‖ ≤ ‖u‖ + ‖s • v‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + s * ‖s⁻¹ • u‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hb hs) _
      _ = 2 * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs), ← mul_assoc,
          mul_inv_cancel₀ hp.ne', one_mul, two_mul]

private theorem integral_ramp {z B : ℝ} (hz : 0 ≤ z) (hzB : z ≤ B) :
    (∫ s in (0 : ℝ)..B, max 0 (z - s)) = z ^ 2 / 2 := by
  let f (s : ℝ) := max 0 (z - s)
  have hc : Continuous f := continuous_const.max (continuous_const.sub continuous_id)
  have hleft : (∫ s in (0 : ℝ)..z, f s) = z ^ 2 / 2 := by
    calc
      _ = ∫ s in (0 : ℝ)..z, z - s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hz] at hs
        exact max_eq_right (sub_nonneg.mpr hs.2)
      _ = _ := by
        have hi : IntervalIntegrable (fun s : ℝ => s) volume 0 z :=
          continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
          intervalIntegral.integral_const, integral_id]
        simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0)]
        ring
  have hright : (∫ s in z..B, f s) = 0 := by
    calc
      _ = ∫ _ in z..B, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hzB] at hs
        exact max_eq_left (sub_nonpos.mpr hs.1)
      _ = 0 := by simp
  change (∫ s in (0 : ℝ)..B, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z B), hleft, hright, add_zero]

private theorem ramp_riemann_error {z B : ℝ} (hz : 0 ≤ z) (hzB : z ≤ B) {n : ℕ} (hn : 0 < n) :
    |(2 * (B / n)) * (∑ j ∈ Finset.range n, max 0 (z - j * (B / n))) - z ^ 2| ≤
      2 * B * (B / n) := by
  let d : ℝ := B / n
  let a (j : ℕ) : ℝ := j * d
  let f (s : ℝ) := max 0 (z - s)
  have hd : 0 ≤ d := div_nonneg (hz.trans hzB) (by positivity)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a n = B := by
    dsimp [a, d]
    field_simp
  have hstep j : a (j + 1) - a j = d := by dsimp [a]; push_cast; ring
  have hmono j : a j ≤ a (j+1) := sub_nonneg.mp ((hstep j).symm ▸ hd)
  have hf : Continuous f := continuous_const.max (continuous_const.sub continuous_id)
  have hsum : (∑ j ∈ Finset.range n, ∫ s in a j..a (j+1), f s) =
      ∫ s in (0 : ℝ)..B, f s := by
    simpa only [ha0, haN] using intervalIntegral.sum_integral_adjacent_intervals
      (fun j (_ : j < n) => hf.intervalIntegrable (a j) (a (j+1)))
  have hcell j : |d * f (a j) - (∫ s in a j..a (j+1), f s)| ≤ d * d := by
    have hb : ∀ s ∈ uIoc (a j) (a (j+1)), ‖f (a j) - f s‖ ≤ d := by
      intro s hs
      rw [uIoc_of_le (hmono j)] at hs
      have h₁ : f s ≤ f (a j) := max_le_max le_rfl (by linarith [hs.1.le])
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
      apply (sub_le_iff_le_add).2
      change max 0 (z - a j) ≤ d + f s
      exact max_le (add_nonneg hd (le_max_left _ _))
        (by linarith [hs.2, hstep j, le_max_right (0 : ℝ) (z - s)])
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _), intervalIntegral.integral_const, hstep, smul_eq_mul,
      abs_of_nonneg hd, Real.norm_eq_abs] at h
    exact h
  have hdiff : |d * (∑ j ∈ Finset.range n, f (a j)) - (∫ s in (0 : ℝ)..B, f s)| ≤ B * d := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range n, |d * f (a j) - (∫ s in a j..a (j+1), f s)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, d * d := Finset.sum_le_sum fun j _ => hcell j
      _ = B * d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        exact congrArg (· * d) haN
  have hval : (∫ s in (0 : ℝ)..B, f s) = z ^ 2 / 2 := integral_ramp hz hzB
  change |(2*d) * (∑ j ∈ Finset.range n, f (a j)) - z^2| ≤ 2*B*d
  rw [show (2*d) * (∑ j ∈ Finset.range n, f (a j)) - z^2 =
      2 * (d * (∑ j ∈ Finset.range n, f (a j)) - (∫ s in (0 : ℝ)..B, f s)) by rw [hval]; ring,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hdiff (by norm_num)

variable [IsFiniteMeasure μ]

private theorem exists_nonneg_square (hD : F.IsDirichlet) (u : D) {B : ℝ} (hB : 0 < B)
    (hu : ∀ᵐ x ∂μ, 0 ≤ F.incl u x ∧ F.incl u x ≤ B) :
    ∃ w : D, F.incl w =ᵐ[μ] fun x => (F.incl u x) ^ 2 := by
  let d (n : ℕ) : ℝ := B / ((n : ℝ) + 1)
  have hd n : 0 ≤ d n := div_nonneg hB.le (by positivity)
  have hmul (n : ℕ) : ((n : ℝ)+1) * d n = B := by dsimp [d]; field_simp
  choose r hr hb using fun (n j : ℕ) =>
    F.exists_ramp hD u (hu.mono fun _ hx => hx.1) (mul_nonneg (Nat.cast_nonneg j) (hd n))
  let v (n : ℕ) : D := (2 * d n) • ∑ j ∈ Finset.range (n+1), r n j
  have hv n : ‖v n‖ ≤ 4*B*‖u‖ := by
    have hm : 0 ≤ 2*d n := mul_nonneg (by norm_num) (hd n)
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg hm]
    calc
      _ ≤ (2*d n) * ∑ j ∈ Finset.range (n+1), ‖r n j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hm
      _ ≤ (2*d n) * ∑ _ ∈ Finset.range (n+1), (2*‖u‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hb n j) hm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        calc
          _ = 4 * (((n : ℝ)+1) * d n) * ‖u‖ := by ring
          _ = _ := by rw [hmul]
  have hsum (n : ℕ) (s : Finset ℕ) :
      F.incl (∑ j ∈ s, r n j) =ᵐ[μ] fun x => ∑ j ∈ s, max 0 (F.incl u x - (j : ℝ)*d n) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact hx
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj, map_add]
      filter_upwards [Lp.coeFn_add (F.incl (r n j)) (F.incl (∑ k ∈ s, r n k)), hr n j, ih]
        with x h₁ h₂ h₃
      exact h₁.trans (congrArg₂ (· + ·) h₂ h₃)
  have hae n : F.incl (v n) =ᵐ[μ] fun x =>
      (2*d n) * ∑ j ∈ Finset.range (n+1), max 0 (F.incl u x - (j : ℝ)*d n) := by
    dsimp only [v]
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans ((hsum n _).const_smul _)
  let g (x : X) := (F.incl u x) ^ 2
  have hg : MemLp g 2 μ := MemLp.of_bound ((Lp.aestronglyMeasurable (F.incl u)).pow 2) (B ^ 2)
    (hu.mono fun x hx => by
      change ‖(F.incl u x)^2‖ ≤ B^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hx.1 hx.2 _)
  let y := hg.toLp g
  let one := Lp.const (2 : ℝ≥0∞) μ (1 : ℝ)
  have hone : ∀ᵐ x ∂μ, one x = 1 := Lp.coeFn_const _ _ _
  have hdiff n : ‖F.incl (v n) - y‖ ≤ 2*B*d n * ‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (F.incl (v n)) y, hae n, hg.coeFn_toLp, hu, hone]
      with x hx hvx hyx hux hox
    rw [hx, Pi.sub_apply, hvx, hyx, hox, norm_one, mul_one, Real.norm_eq_abs]
    have h := ramp_riemann_error hux.1 hux.2 (n := n+1) (Nat.succ_pos _)
    simpa only [Nat.cast_add, Nat.cast_one, d] using h
  have hlim : Tendsto (fun n => F.incl (v n)) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hd0 : Tendsto d atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero, d] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff
      (by simpa using (hd0.const_mul (2*B)).mul_const ‖one‖)
  obtain ⟨w, hw, _⟩ := exists_bounded_preimage_of_tendsto F.incl v hv hlim
  exact ⟨w, hw ▸ hg.coeFn_toLp⟩

private theorem exists_bounded_square (hD : F.IsDirichlet) (u : D) {B : ℝ} (hB : 0 < B)
    (hu : ∀ᵐ x ∂μ, |F.incl u x| ≤ B) :
    ∃ w : D, F.incl w =ᵐ[μ] fun x => (F.incl u x)^2 := by
  have hneg := Lp.coeFn_neg (F.incl u)
  have hneg' : F.incl (-u) =ᵐ[μ] fun x => -F.incl u x := by
    rw [map_neg]
    exact hneg
  obtain ⟨v, hv, _⟩ := F.exists_positive_part hD u hB
    (hu.mono fun x hx => (le_abs_self _).trans hx)
  obtain ⟨w, hw, _⟩ := F.exists_positive_part hD (-u) hB
    (by filter_upwards [hneg', hu] with x h₁ h₂
        rw [h₁]
        exact (neg_le_abs _).trans h₂)
  have hposBound : ∀ᵐ x ∂μ, 0 ≤ F.incl v x ∧ F.incl v x ≤ B := by
    filter_upwards [hv, hu] with x hx hy
    rw [hx]
    exact ⟨le_max_left _ _, max_le hB.le ((le_abs_self _).trans hy)⟩
  have hnegBound : ∀ᵐ x ∂μ, 0 ≤ F.incl w x ∧ F.incl w x ≤ B := by
    filter_upwards [hw, hneg', hu] with x hx h₁ h₂
    rw [hx, h₁]
    exact ⟨le_max_left _ _, max_le hB.le ((neg_le_abs _).trans h₂)⟩
  obtain ⟨p, hp⟩ := F.exists_nonneg_square hD v hB hposBound
  obtain ⟨n, hn⟩ := F.exists_nonneg_square hD w hB hnegBound
  refine ⟨p+n, ?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (F.incl p) (F.incl n), hp, hn, hv, hw, hneg']
    with x h₁ h₂ h₃ h₄ h₅ h₆
  change (F.incl p + F.incl n) x = (F.incl u x)^2
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, h₆]
  by_cases h : 0 ≤ F.incl u x
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), zero_pow (by decide), add_zero]
  · have h' := le_of_not_ge h
    rw [max_eq_left h', max_eq_right (neg_nonneg.mpr h'), zero_pow (by decide), zero_add, neg_sq]

/-- The product of two essentially bounded representatives of form values is a form value. -/
theorem exists_incl_ae_mul (hD : F.IsDirichlet) {f g : X → ℝ} {u v : D}
    (hf : F.incl u =ᵐ[μ] f) (hg : F.incl v =ᵐ[μ] g)
    (hfB : ∃ C : ℝ, ∀ᵐ x ∂μ, |f x| ≤ C) (hgB : ∃ C : ℝ, ∀ᵐ x ∂μ, |g x| ≤ C) :
    ∃ w : D, F.incl w =ᵐ[μ] fun x => f x * g x := by
  obtain ⟨A, hA⟩ := hfB
  obtain ⟨B, hB⟩ := hgB
  let C := max 1 (A+B)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hsum : F.incl (u+v) =ᵐ[μ] fun x => f x + g x := by
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hf.add hg)
  have hsub : F.incl (u-v) =ᵐ[μ] fun x => f x - g x := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hf.sub hg)
  have hplus : ∀ᵐ x ∂μ, |F.incl (u+v) x| ≤ C := by
    filter_upwards [hsum, hA, hB] with x hx h₁ h₂
    rw [hx]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_max_right _ _))
  have hminus : ∀ᵐ x ∂μ, |F.incl (u-v) x| ≤ C := by
    filter_upwards [hsub, hA, hB] with x hx h₁ h₂
    rw [hx]
    have htri : |f x - g x| ≤ |f x| + |g x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (f x) 0 (g x)
    exact htri.trans ((add_le_add h₁ h₂).trans (le_max_right _ _))
  obtain ⟨p, hp⟩ := F.exists_bounded_square hD (u+v) hC hplus
  obtain ⟨n, hn⟩ := F.exists_bounded_square hD (u-v) hC hminus
  refine ⟨(1/4 : ℝ) • (p-n), ?_⟩
  rw [map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (1/4 : ℝ) (F.incl p - F.incl n),
    Lp.coeFn_sub (F.incl p) (F.incl n), hp, hn, hsum, hsub]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  change ((1/4 : ℝ) • (F.incl p - F.incl n)) x = f x * g x
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆]
  ring

end Squaring

section SeedData

variable [TopologicalSpace X] [CompactSpace X]

/-- The open-window and continuous-test fields of the P7b-1 data contract. -/
structure DomainSeeds where
  base : ℕ → Set X
  baseOpen : ∀ n, IsOpen (base n)
  basis : IsTopologicalBasis (range base)
  emptyWindow : ∅ ∈ range base
  unionWindow : ∀ i j, base i ∪ base j ∈ range base
  B : Set C(X, ℝ)
  Bcount : B.Countable
  Bdense : Dense B
  Bdom : ∀ b ∈ B, ∃ u : D, F.incl u =ᵐ[μ] (b : X → ℝ)
  Bone : (1 : C(X, ℝ)) ∈ B
  Babs : ∀ b ∈ B, ∃ c ∈ B, ∀ x, c x = |b x|
  Badd : ∀ b ∈ B, ∀ c ∈ B, b + c ∈ B
  Bsmul : ∀ (q : ℚ) b, b ∈ B → (q : ℝ) • b ∈ B

theorem nonempty_domainSeeds [SecondCountableTopology X] [T2Space X] [MetrizableSpace X]
    (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) : Nonempty F.DomainSeeds := by
  obtain ⟨base, hopen, hb, he, hu⟩ := exists_window_basis X
  obtain ⟨B, hBc, hBd, hBdom, h1, hBabs, hBadd, hBsmul⟩ := F.exists_continuous_domain_seeds hD hreg
  exact ⟨⟨base, hopen, hb, he, hu, B, hBc, hBd, hBdom, h1, hBabs, hBadd, hBsmul⟩⟩


/-- The continuous seeds separate points of the existing compact representation. -/
theorem DomainSeeds.separates_points [MetrizableSpace X] (S : F.DomainSeeds)
    {x y : X} (hxy : x ≠ y) : ∃ b ∈ S.B, b x ≠ b y := by
  let : MetricSpace X := metrizableSpaceMetric X
  let f : C(X, ℝ) := ⟨fun z => dist z x, continuous_id.dist continuous_const⟩
  have hd : 0 < dist y x := dist_pos.mpr hxy.symm
  obtain ⟨b, hb, hnear⟩ :=
    Metric.mem_closure_iff.mp (S.Bdense f) (dist y x / 3) (by positivity)
  have hx := (ContinuousMap.dist_apply_le_dist (f := f) (g := b) x).trans_lt hnear
  have hy := (ContinuousMap.dist_apply_le_dist (f := f) (g := b) y).trans_lt hnear
  change dist (dist x x) (b x) < dist y x / 3 at hx
  change dist (dist y x) (b y) < dist y x / 3 at hy
  rw [dist_self, Real.dist_eq, abs_lt] at hx
  rw [Real.dist_eq, abs_lt] at hy
  refine ⟨b, hb, fun he => ?_⟩
  linarith [hx.1, hy.2]

end SeedData

end Ginibre.Dirichlet.ClosedForm
