import Ginibre.Finite.Edge
import Mathlib.Geometry.Manifold.PartitionOfUnity













namespace Ginibre.Rotation.SliceExtend

open MeasureTheory Set Filter Topology Ginibre.Finite Ginibre.Rotation
open scoped ENNReal

noncomputable section

/-- **Cutoff extension.** Local `C^n` on an open `U`, `K ⊆ U` compact ⇒ a global `C^n` function
equal to `Φ₀` on a neighbourhood of each point of `K`. -/
theorem exists_contDiff_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {U K : Set E} {Φ₀ : E → ℝ} (hU : IsOpen U)
    (hΦ₀ : ContDiffOn ℝ n Φ₀ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ Φ : E → ℝ, ContDiff ℝ n Φ ∧ ∀ y ∈ K, Φ =ᶠ[𝓝 y] Φ₀ := by
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    (Metric.isOpen_thickening (δ := ε) (E := K)) (Metric.isClosed_cthickening (δ := ε / 2) (E := K))
    (Metric.cthickening_subset_thickening' hε (by linarith) K)
  have hfy : ∀ y ∈ K, ∀ᶠ x in 𝓝 y, f x = 1 := by
    intro y hy
    have : Metric.thickening (ε / 2) K ∈ 𝓝 y :=
      (Metric.isOpen_thickening).mem_nhds (Metric.self_subset_thickening (by linarith) K hy)
    filter_upwards [this] with x hx
    exact (h1 x).1 (Metric.thickening_subset_cthickening _ _ hx)
  have hts : tsupport f ⊆ U := by
    refine (closure_mono (by rw [hsupp]) : tsupport f ⊆ closure (Metric.thickening ε K)).trans ?_
    exact (Metric.closure_thickening_subset_cthickening ε K).trans hsub
  refine ⟨fun x => f x * Φ₀ x, ?_, fun y hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hf.contDiffAt.mul ((hΦ₀.contDiffAt (hU.mem_nhds hx)))
    · have hx' : x ∉ tsupport f := fun h => hx (hts h)
      have hz : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with z hz
      simp [hz]
  · filter_upwards [hfy y hy] with x hx
    simp [hx]

/-- Values and `fderiv` of the cutoff extension agree with `Φ₀` on `K`. -/
theorem exists_contDiff_eq_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {U K : Set E} {Φ₀ : E → ℝ} (hU : IsOpen U)
    (hΦ₀ : ContDiffOn ℝ n Φ₀ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ Φ : E → ℝ, ContDiff ℝ n Φ ∧ ∀ y ∈ K, Φ y = Φ₀ y ∧ fderiv ℝ Φ y = fderiv ℝ Φ₀ y := by
  obtain ⟨Φ, h, he⟩ := exists_contDiff_eventuallyEq hU hΦ₀ hK hKU
  exact ⟨Φ, h, fun y hy => ⟨(he y hy).eq_of_nhds, (he y hy).fderiv_eq⟩⟩

/-- The exchange orbit `s ↦ O_s p` is continuous. -/
lemma continuous_rot_orbit (p : Fin 3 → ℂ) : Continuous fun s : ℝ => rot s p := by
  refine continuous_pi fun j => ?_
  simp only [rot, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine Complex.continuous_ofReal.comp ?_
  fin_cases j <;> fin_cases k <;> simp [rotMat, c0, cp, cm] <;> fun_prop

/-- The exchange orbit is compact. -/
lemma isCompact_orbit (p : Fin 3 → ℂ) : IsCompact ((fun s : ℝ => rot s p) '' Icc 0 alpha) :=
  isCompact_Icc.image (continuous_rot_orbit p)

/-- **`EdgeSliceLocal`** (localized collision-free form of `EdgeSlice`): for every good labelled
triple a function `Φ₀`, `C¹` on an *open* set `U` containing the whole exchange orbit
`{O_s p : s ∈ [0, α]}`, with the two endpoint values and the gradient bound along the orbit. -/
def EdgeSliceLocal (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) : Prop :=
  ∀ q ∈ goodP0A n L δ M a, ∃ (U : Set (Fin 3 → ℂ)) (Φ₀ : (Fin 3 → ℂ) → ℝ),
    IsOpen U ∧ ContDiffOn ℝ 1 Φ₀ U ∧ (∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ U) ∧
    Φ₀ q.1 = Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
    Φ₀ (rot alpha q.1) = Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
    ∀ s ∈ Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradSq Φ₀ (rot s q.1)) ≤ G (markView (toConf n (Phi n s q)))

/-- **Local slice ⇒ `EdgeSlice`** (B13/B14 adapter). -/
theorem edgeSlice_of_local (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) (h : EdgeSliceLocal n L δ M a Flab G) :
    EdgeSlice n L δ M a Flab G := by
  intro q hq
  obtain ⟨U, Φ₀, hU, hΦ₀, horb, h0, h1, hG⟩ := h q hq
  have hKU : (fun s : ℝ => rot s q.1) '' Icc 0 alpha ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩; exact horb s hs
  obtain ⟨Φ, hΦ, hE⟩ := exists_contDiff_eq_on (n := 1) hU hΦ₀ (isCompact_orbit q.1) hKU
  have hmem : ∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ (fun s : ℝ => rot s q.1) '' Icc 0 alpha :=
    fun s hs => ⟨s, hs, rfl⟩
  have hα : alpha ∈ Icc (0 : ℝ) alpha :=
    ⟨by unfold alpha; positivity, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) alpha := ⟨le_rfl, hα.1⟩
  refine ⟨Φ, hΦ, ?_, ?_, fun s hs => ?_⟩
  · have := (hE _ (hmem 0 hz)).1
    rw [rot_zero] at this
    rw [this, h0]
  · rw [(hE _ (hmem alpha hα)).1, h1]
  · have hd := (hE _ (hmem s hs)).2
    have : gradSq Φ (rot s q.1) = gradSq Φ₀ (rot s q.1) := by
      unfold gradSq; rw [hd]
    rw [this]; exact hG s hs

/-- Concrete form: the laboratory slice `liftF (sliceF Flab) (conf ζ)` is `C¹` on an open set
containing the orbit (e.g. the collision-free region), with gradient energy dominated by `G`
along the orbit. -/
theorem edgeSlice_of_local_C1Moving (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞)
    (hloc : ∀ q ∈ goodP0A n L δ M a, ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧
      ContDiffOn ℝ 1 (liftF (sliceF Flab) (conf q.2)) U ∧
      ∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ U)
    (hdom : ∀ q ∈ goodP0A n L δ M a, ∀ s ∈ Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradEnergy (sliceF Flab) (conf q.2) (rot s q.1)) ≤
        G (markView (toConf n (Phi n s q)))) :
    EdgeSlice n L δ M a Flab G := by
  refine edgeSlice_of_local n L δ M a Flab G fun q hq => ?_
  obtain ⟨U, hU, hC, horb⟩ := hloc q hq
  refine ⟨U, liftF (sliceF Flab) (conf q.2), hU, hC, horb, ?_, ?_, hdom q hq⟩
  · simp [liftF, sliceF]
  · rw [(endpoint_identity (sliceF Flab) (conf q.2) q.1).1]
    simp [sliceF]

end

end Ginibre.Rotation.SliceExtend
