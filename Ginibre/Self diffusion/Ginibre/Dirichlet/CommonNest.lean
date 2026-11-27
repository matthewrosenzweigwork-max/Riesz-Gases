import Ginibre.Dirichlet.RegularKernels

/-! Common capacity nests for countable families of quasi-continuous functions. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

/-- A common refinement of countably many capacity nests, obtained by reindexing
before taking the levelwise intersection. -/
theorem exists_capNest_refinement (hD : F.IsDirichlet)
    {ι : Type*} [Countable ι] (K : ι → ℕ → Set X)
    (hK : ∀ i, F.IsCapNest (K i)) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ ∀ n i, ∃ j, H n ⊆ K i j := by
  classical
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
  choose δ hδ hsum using fun n => ENNReal.exists_pos_sum_of_countable' (hr n).ne' ι
  have hsmall (n : ℕ) (i : ι) : ∃ j, F.cap (K i j)ᶜ < δ n i :=
    ((hK i).2.2.eventually (gt_mem_nhds (hδ n i))).exists
  choose j hj using hsmall
  let k (n : ℕ) (i : ι) := (Finset.range (n + 1)).sup fun m => j m i
  have hjk (n : ℕ) (i : ι) : j n i ≤ k n i :=
    Finset.le_sup (f := fun m => j m i) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hk (i : ι) : Monotone (fun n => k n i) := fun _ _ hnm =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hnm))
  let H (n : ℕ) := ⋂ i, K i (k n i)
  refine ⟨H, ⟨fun n m hnm => iInter_mono (fun i => (hK i).1 (hk i hnm)),
    fun n => isClosed_iInter (fun i => (hK i).2.1 _), ?_⟩,
    fun n i => ⟨k n i, iInter_subset _ i⟩⟩
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  calc
    F.cap (H n)ᶜ = F.cap (⋃ i, (K i (k n i))ᶜ) := by
      change F.cap (⋂ i, K i (k n i))ᶜ = _
      rw [compl_iInter]
    _ ≤ ∑' i, F.cap (K i (k n i))ᶜ :=
      measure_iUnion_le (μ := F.capacityOuterMeasure hD) _
    _ ≤ ∑' i, δ n i := ENNReal.tsum_le_tsum fun i =>
      (F.cap_mono (compl_subset_compl.mpr ((hK i).1 (hjk n i)))).trans (hj n i).le
    _ ≤ r n := (hsum n).le

/-- Every member of a countable family of quasi-continuous functions is continuous
on every level of one capacity nest. -/
theorem exists_common_capNest (hD : F.IsDirichlet)
    {ι : Type*} [Countable ι] (g : ι → X → ℝ) (hg : ∀ i, F.QuasiContinuous (g i)) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ ∀ n i, ContinuousOn (g i) (H n) := by
  choose K hK hcont using hg
  obtain ⟨H, hH, hsub⟩ := F.exists_capNest_refinement hD K hK
  refine ⟨H, hH, fun n i => ?_⟩
  obtain ⟨j, hj⟩ := hsub n i
  exact (hcont i j).mono hj

theorem exists_common_compact_capNest [CompactSpace X] (hD : F.IsDirichlet)
    {ι : Type*} [Countable ι] (g : ι → X → ℝ) (hg : ∀ i, F.QuasiContinuous (g i)) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ (∀ n, IsCompact (H n)) ∧
      ∀ n i, ContinuousOn (g i) (H n) := by
  obtain ⟨H, hH, hcont⟩ := F.exists_common_capNest hD g hg
  exact ⟨H, hH, fun n => (hH.2.1 n).isCompact, hcont⟩

/-- On a compact regular form, every capacity nest is also an energy nest. -/
theorem eNest_of_capNest_of_regularOnCompact [CompactSpace X] (hD : F.IsDirichlet)
    (hreg : F.RegularOnCompact) {H : ℕ → Set X} (hH : F.IsCapNest H) :
    F.IsENest H := by
  obtain ⟨f, ⟨u, hu⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (hreg.2 (1 : C(X, ℝ))) (1 / 2) (by norm_num)
  have hlarge (x : X) : 1 ≤ 2 * f x := by
    have h := (ContinuousMap.dist_apply_le_dist (f := (1 : C(X, ℝ))) (g := f) x).trans_lt hdist
    change dist (1 : ℝ) (f x) < 1 / 2 at h
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  obtain ⟨one, hone, _⟩ := hD ((2 : ℝ) • u)
  have hv : F.incl ((2 : ℝ) • u) =ᵐ[μ] fun x => 2 * f x := by
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hu.mono fun x hx => by simp [hx])
  refine F.eNest_of_capNest_of_bounded hD hH one ?_ (hreg.1.mono ?_)
  · filter_upwards [hone, hv] with x hx hy
    rw [hx, hy, min_eq_left (hlarge x), max_eq_right (by norm_num)]
  · rintro v ⟨φ, hφ⟩
    exact ⟨‖φ‖, hφ.mono fun x hx => by simpa [hx, Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩

theorem exists_common_compact_eNest [CompactSpace X] (hD : F.IsDirichlet)
    (hreg : F.RegularOnCompact) {ι : Type*} [Countable ι]
    (g : ι → X → ℝ) (hg : ∀ i, F.QuasiContinuous (g i)) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ F.IsENest H ∧ (∀ n, IsCompact (H n)) ∧
      ∀ n i, ContinuousOn (g i) (H n) := by
  obtain ⟨H, hH, hcomp, hcont⟩ := F.exists_common_compact_capNest hD g hg
  exact ⟨H, hH, F.eNest_of_capNest_of_regularOnCompact hD hreg hH, hcomp, hcont⟩

/-- One nest for all positive rational semigroup and resolvent parameters and
all tests in a countable bounded Borel family. -/
theorem AnalyticKernels.exists_common_compact_eNest [CompactSpace X] [IsFiniteMeasure μ]
    (J : F.AnalyticKernels) (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {ι : Type*} [Countable ι] (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ F.IsENest H ∧ (∀ n, IsCompact (H n)) ∧
      ∀ n (q : PositiveRat) i,
        ContinuousOn (act (J.p (ratTime q)) (f i)) (H n) ∧
        ContinuousOn (act (J.r (ratRate q)) (f i)) (H n) := by
  have hLp (i : ι) : MemLp (f i) 2 μ := by
    obtain ⟨C, hC⟩ := hb i
    exact MemLp.of_bound (hf i).aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)
  let g : (PositiveRat × ι) ⊕ (PositiveRat × ι) → X → ℝ :=
    Sum.elim (fun qi => act (J.p (ratTime qi.1)) (f qi.2))
      (fun qi => act (J.r (ratRate qi.1)) (f qi.2))
  have hg : ∀ j, F.QuasiContinuous (g j) := by
    rintro (⟨q, i⟩ | ⟨q, i⟩)
    · have hq : 0 < ratTime q := (ratRate q).property
      exact (J.p_rep _ hq _ (hf i) (hb i) (hLp i)).2.1
    · exact (J.r_rep _ _ (hf i) (hb i) (hLp i)).2.1
  obtain ⟨H, hH, hE, hcomp, hcont⟩ := F.exists_common_compact_eNest hD hreg g hg
  exact ⟨H, hH, hE, hcomp, fun n q i => ⟨hcont n (.inl (q, i)), hcont n (.inr (q, i))⟩⟩

end Ginibre.Dirichlet.ClosedForm
