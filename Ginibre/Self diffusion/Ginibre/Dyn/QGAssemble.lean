import Ginibre.Dyn.WindowQG
import Ginibre.Dyn.QGStats
import Ginibre.Dyn.MonoClose
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# QG5: assembly of the window quasi-Gibbs cutoffs

The inputs below are the ambient versions of DB1-RR-SPEC. The finite retained
joint is the restriction by the QG1 exterior test, with paper index `k + 1`.
-/

namespace Ginibre.Dyn.QGAssemble

open Filter MeasureTheory ProbabilityTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.SectorLift
open scoped ENNReal NNReal

noncomputable section

/-- The ambient ordered-window product space in Repair A. -/
abbrev WindowSpace (m : ℕ) := Conf × (Fin m → ℂ)

/-- The real value of a positive integer radius. -/
abbrev radiusReal (R : ℕ+) : ℝ := (R : ℕ)

/-- The uncut normalized lift. The window restriction inside `windowJoint`
already selects the sector, including its zero-count case. -/
def joint (P : FiniteMeasure Conf) (R : ℕ+) (m : ℕ) : FiniteMeasure (WindowSpace m) :=
  letI : Fact (MeasurableSet (qgBall R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  ⟨windowJoint (P : Measure Conf) (qgBall R) m, isFiniteMeasure_windowJoint _ _ _⟩

/-- The sequence of uncut finite Ginibre window lifts. -/
def finiteJoint (R : ℕ+) (m N : ℕ) : FiniteMeasure (WindowSpace m) :=
  joint (GinibreLimit.gin N).toFiniteMeasure R m

/-- The uncut Ginibre limit window lift. -/
def infiniteJoint (R : ℕ+) (m : ℕ) : FiniteMeasure (WindowSpace m) :=
  joint GinibreLimit.ginInf.toFiniteMeasure R m

/-- The retained finite joint, with the paper cutoff parameter `k+1`. -/
def retainedJoint (R : ℕ+) (m N k : ℕ) : FiniteMeasure (WindowSpace m) :=
  (finiteJoint R m N).restrict (Prod.fst ⁻¹' QGStats.good (radiusReal R) (k + 1))

/-- The finite reference is the ambient restriction of the Gaussian Vandermonde measure. -/
def reference (R : ℕ+) (m : ℕ) : FiniteMeasure (Fin m → ℂ) :=
  ⟨windowReference (qgBall R) m, ⟨by
    have h : windowReference (qgBall R) m =
        (Ginibre.Finite.wtMeasure m).restrict (windowLabels (qgBall R) m) := by
      have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
      rw [Ginibre.Finite.wtMeasure, restrict_withDensity (measurableSet_windowLabels hB m)]
      rfl
    rw [h, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt
      (Ginibre.Finite.wtMeasure_univ m ▸ ENNReal.ofReal_lt_top)⟩⟩

/-- The first marginal times the fixed window reference. -/
def referenceProduct {m : ℕ} (R : ℕ+) (J : FiniteMeasure (WindowSpace m)) :
    FiniteMeasure (WindowSpace m) :=
  (J.map Prod.fst).prod (reference R m)

private def logConstant (R : ℕ+) : ℝ :=
  2 * radiusReal R + radiusReal R ^ 2 + (4 / 3 : ℝ) * radiusReal R ^ 3

private def crossLower (R : ℕ+) (m k : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * logConstant R * ((k + 1 : ℕ) : ℝ)) *
    (1 + ((k + 1 : ℕ) : ℝ) * radiusReal R)⁻¹ ^ (2 * m * (k + 1))

private def crossUpper (R : ℕ+) (m k : ℕ) : ℝ :=
  Real.exp ((m : ℝ) * logConstant R * ((k + 1 : ℕ) : ℝ)) * 2 ^ (2 * m * (k + 1))

/-- The lower finite comparison coefficient from DB1-RR-SPEC l.116. -/
def lowerConstant (R : ℕ+) (m k : ℕ) : ℝ :=
  crossLower R m k /
    (crossUpper R m k * (windowReference (qgBall R) m Set.univ).toReal)

/-- The upper finite comparison coefficient from DB1-RR-SPEC l.116. -/
def upperConstant (R : ℕ+) (m k : ℕ) : ℝ :=
  crossUpper R m k /
    (crossLower R m k * (windowReference (qgBall R) m Set.univ).toReal)

/-- The mass defect from QG1, with the index convention at DB1-RR-SPEC l.19. -/
def massDefect (R : ℕ+) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((QGStats.cutoffConstant (radiusReal R) + 2 * radiusReal R) /
    ((k + 1 : ℕ) : ℝ) + ((((k + 1 : ℕ) : ℝ)⁻¹) ^ 2))

/-- QG3, DB1-RR-SPEC l.112. The window reference has positive mass. -/
def ReferencePositiveContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ), 0 < (windowReference (qgBall R) m Set.univ).toReal

/-- QG3, DB1-RR-SPEC ll.114–125 and §(e) l.223. Finite comparison (3)
with the retained joint's own exterior marginal. Only the range `m ≤ N` is required. -/
def FiniteComparisonContract : Prop :=
  ∀ (R : ℕ+) (m N k : ℕ), m ≤ N →
    ENNReal.ofReal (lowerConstant R m k) • (referenceProduct R (retainedJoint R m N k) :
      Measure (WindowSpace m)) ≤ (retainedJoint R m N k : Measure (WindowSpace m)) ∧
    (retainedJoint R m N k : Measure (WindowSpace m)) ≤
      ENNReal.ofReal (upperConstant R m k) • (referenceProduct R (retainedJoint R m N k) :
        Measure (WindowSpace m))

/-- QG2, DB1-RR-SPEC ll.140–145 and §(e) l.222. Uncut convergence after
including window labels into the ambient tuples. -/
def UncutConvergenceContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ), Tendsto (finiteJoint R m) atTop (𝓝 (infiniteJoint R m))

/-- QG4, DB1-RR-SPEC ll.147–149 and §(e) l.224. The same strictly increasing
size subsequence works for all retained windows at fixed radius and sector. -/
def DiagonalExtractionContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ), ∃ (s : ℕ → ℕ) (L : ℕ → FiniteMeasure (WindowSpace m)),
    StrictMono s ∧ ∀ k, Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 (L k))

/-- QG4, DB1-RR-SPEC l.151 and §(e) l.224. Marginal and fixed product weak
convergence for a retained diagonal limit, in the ambient tuple product. -/
def ProductMarginalConvergenceContract : Prop :=
  ∀ (R : ℕ+) (m k : ℕ) (s : ℕ → ℕ) (L : FiniteMeasure (WindowSpace m)),
    StrictMono s →
    Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 L) →
    Tendsto (fun j => (retainedJoint R m (s j) k).map Prod.fst) atTop (𝓝 (L.map Prod.fst)) ∧
    Tendsto (fun j => referenceProduct R (retainedJoint R m (s j) k)) atTop
      (𝓝 (referenceProduct R L))

/-- QG1 lifted to the joint carrier, DB1-RR-SPEC ll.147–148. The upper
bound is written additively so no extended-real subtraction is required. -/
def FiniteMassDefectContract : Prop :=
  ∀ (R : ℕ+) (m N k : ℕ),
    (finiteJoint R m N : Measure (WindowSpace m)) Set.univ ≤
      (retainedJoint R m N k : Measure (WindowSpace m)) Set.univ + massDefect R k

/-- QG4, DB1-RR-SPEC ll.159–167, display (4), in the ambient product. -/
def LimitOrderContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ) (s : ℕ → ℕ) (L : ℕ → FiniteMeasure (WindowSpace m)),
    StrictMono s →
    (∀ k, Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 (L k))) →
    ∀ k, ENNReal.ofReal (lowerConstant R m k) •
      (referenceProduct R (L k) : Measure (WindowSpace m)) ≤ (L k : Measure (WindowSpace m)) ∧
      (L k : Measure (WindowSpace m)) ≤ ENNReal.ofReal (upperConstant R m k) •
        (referenceProduct R (L k) : Measure (WindowSpace m)) ∧
      (L k : Measure (WindowSpace m)) ≤ (L (k + 1) : Measure (WindowSpace m)) ∧
      (L (k + 1) : Measure (WindowSpace m)) ≤ (infiniteJoint R m : Measure (WindowSpace m))

/-- QG4, DB1-RR-SPEC ll.169–173. The uniform limit defect on measurable sets,
including the constant test on the whole space. -/
def LimitMassDefectContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ) (s : ℕ → ℕ) (L : ℕ → FiniteMeasure (WindowSpace m)),
    StrictMono s →
    (∀ k, Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 (L k))) →
    ∀ k (A : Set (WindowSpace m)), MeasurableSet A →
      (infiniteJoint R m : Measure (WindowSpace m)) A ≤
        (L k : Measure (WindowSpace m)) A + massDefect R k

/-- The action of an interior-slot permutation, leaving the exterior fixed. -/
def permute {m : ℕ} (σ : Equiv.Perm (Fin m)) (y : WindowSpace m) : WindowSpace m :=
  (y.1, y.2 ∘ σ)

/-- QG2, DB1-RR-SPEC §(e) l.222 and l.176. The uncut normalized finite
joint is invariant under every permutation of its slots. -/
def FiniteLiftSymmetryContract : Prop :=
  ∀ (R : ℕ+) (m N : ℕ) (σ : Equiv.Perm (Fin m)),
    (finiteJoint R m N : Measure (WindowSpace m)).map (permute σ) = finiteJoint R m N

/-- QG2, DB1-RR-SPEC §(e) l.222 and l.178. A supported symmetric joint is
the canonical normalized ordered lift of its reinsertion pushforward. -/
def SymmetricLiftContract : Prop :=
  ∀ (R : ℕ+) (m : ℕ) (J : FiniteMeasure (WindowSpace m)),
    (∀ᵐ y ∂(J : Measure (WindowSpace m)),
      (∀ i, y.2 i ∈ qgBall R) ∧ y.1.toMeasure (qgBall R) = 0) →
    (∀ σ : Equiv.Perm (Fin m), (J : Measure (WindowSpace m)).map (permute σ) = J) →
    windowJoint (J.map reinsert : Measure Conf) (qgBall R) m = (J : Measure (WindowSpace m))


/-- Repair A, R-DB1-RR-SPEC l.71. Including window labels into the ambient
tuple space preserves the comparison with the cutoff's own first marginal. -/
theorem map_joint_comparison {α X Y : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [MeasurableSpace Y] {e : X → Y} (he : Measurable e)
    (J : Measure (α × X)) [IsFiniteMeasure J] (W : Measure X) [IsFiniteMeasure W]
    (c C : ℝ≥0∞) (hlo : c • J.fst.prod W ≤ J) (hhi : J ≤ C • J.fst.prod W) :
    let K := J.map (Prod.map id e)
    c • K.fst.prod (W.map e) ≤ K ∧ K ≤ C • K.fst.prod (W.map e) := by
  let f : α × X → α × Y := Prod.map id e
  have hf : Measurable f := measurable_id.prodMap he
  have hfst : (J.map f).fst = J.fst := by
    simp only [Measure.fst, Measure.map_map measurable_fst hf]
    rfl
  have hprod : (J.fst.prod W).map f = (J.map f).fst.prod (W.map e) := by
    rw [hfst, ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id]
  have hl := Measure.map_mono hlo hf
  have hu := Measure.map_mono hhi hf
  rw [Measure.map_smul _ hf.aemeasurable, hprod] at hl hu
  exact ⟨hl, hu⟩

private theorem retained_le {R : ℕ+} {m N k : ℕ} :
    (retainedJoint R m N k : Measure (WindowSpace m)) ≤ finiteJoint R m N :=
  Measure.restrict_le_self

private theorem retained_mono {R : ℕ+} {m N k : ℕ} :
    (retainedJoint R m N k : Measure (WindowSpace m)) ≤ retainedJoint R m N (k + 1) :=
  Measure.restrict_mono_set _ (preimage_mono
    (QGStats.good_mono (Nat.succ_pos k) (Nat.le_succ (k + 1))))

/-- Transfer the QG1 bad-exterior estimate to the joint and retain the same constant. -/
theorem finiteMassDefectContract : FiniteMassDefectContract := by
  intro R m N k
  let G := QGStats.good (radiusReal R) (k + 1)
  let J : Measure (WindowSpace m) := finiteJoint R m N
  have hG : MeasurableSet G := QGStats.measurableSet_good _ _
  have hmass : J (Prod.fst ⁻¹' Gᶜ) ≤ massDefect R k := by
    rw [← Measure.fst_apply hG.compl]
    change (windowJoint (GinibreLimit.gin N : Measure Conf) (qgBall R) m).fst Gᶜ ≤ _
    have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
    rw [windowJoint_fst _ hB, Measure.map_apply (measurable_exterior hB) hG.compl]
    refine (Measure.restrict_le_self (μ := (GinibreLimit.gin N : Measure Conf)) _).trans ?_
    exact (QGStats.qg_good_mono_defect N
      (by exact_mod_cast R.pos : 0 < radiusReal R) (Nat.succ_pos k)).2.2
  change J univ ≤ (J.restrict (Prod.fst ⁻¹' G)) univ + _
  rw [Measure.restrict_apply_univ, ← measure_add_measure_compl
    (μ := J) (measurable_fst hG)]
  exact add_le_add_right hmass _

private theorem lowerConstant_pos (h : ReferencePositiveContract) (R : ℕ+) (m k : ℕ) :
    0 < lowerConstant R m k := by
  have hZ := h R m
  have hR : 0 < radiusReal R := by exact_mod_cast R.pos
  unfold lowerConstant crossLower crossUpper
  positivity

private theorem massDefect_tendsto (R : ℕ+) : Tendsto (massDefect R) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hinv : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hnat
  have h := (hinv.const_mul (QGStats.cutoffConstant (radiusReal R) + 2 * radiusReal R)).add
    (hinv.pow 2)
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp h
  change Tendsto (fun k : ℕ => ENNReal.ofReal
    ((QGStats.cutoffConstant (radiusReal R) + 2 * radiusReal R) / ((k + 1 : ℕ) : ℝ) +
      (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2)) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    ENNReal.ofReal_zero, div_eq_mul_inv] using ht

private theorem le_smul_of_tendsto_eventually {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {U V : ℕ → FiniteMeasure X} {u v : FiniteMeasure X} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (h : ∀ᶠ n in atTop, (U n : Measure X) ≤ c • (V n : Measure X)) :
    (u : Measure X) ≤ c • (v : Measure X) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact GinibreLimit.le_smul_of_tendsto hc (hu.comp (tendsto_add_atTop_nat N))
    (hv.comp (tendsto_add_atTop_nat N)) (fun n => hN (n + N) (Nat.le_add_left N n))

/-- Pass the two finite comparisons and the nesting order to the diagonal limits. -/
theorem limitOrderContract (hUncut : UncutConvergenceContract)
    (hFinite : FiniteComparisonContract) (hProd : ProductMarginalConvergenceContract) :
    LimitOrderContract := by
  intro R m s L hs hL k
  have ht := hL k
  have hp := (hProd R m k s (L k) hs ht).2
  have hN : ∀ᶠ j in atTop, m ≤ s j := (tendsto_atTop.1 hs.tendsto_atTop) m
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : ENNReal.ofReal (lowerConstant R m k) = 0
    · rw [h, zero_smul]; exact bot_le
    have hlow : (referenceProduct R (L k) : Measure (WindowSpace m)) ≤
        (ENNReal.ofReal (lowerConstant R m k))⁻¹ • (L k : Measure (WindowSpace m)) := by
      refine le_smul_of_tendsto_eventually (ENNReal.inv_ne_top.mpr h) hp ht ?_
      filter_upwards [hN] with j hj
      calc
        _ = (ENNReal.ofReal (lowerConstant R m k))⁻¹ •
            (ENNReal.ofReal (lowerConstant R m k) •
              (referenceProduct R (retainedJoint R m (s j) k) : Measure (WindowSpace m))) := by
          rw [smul_smul, ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top, one_smul]
        _ ≤ _ := by gcongr; exact (hFinite R m (s j) k hj).1
    calc
      _ ≤ ENNReal.ofReal (lowerConstant R m k) •
          ((ENNReal.ofReal (lowerConstant R m k))⁻¹ • (L k : Measure (WindowSpace m))) := by
        gcongr
      _ = _ := by rw [smul_smul, ENNReal.mul_inv_cancel h ENNReal.ofReal_ne_top, one_smul]
  · exact le_smul_of_tendsto_eventually ENNReal.ofReal_ne_top ht hp
      (hN.mono fun j hj => (hFinite R m (s j) k hj).2)
  · simpa using GinibreLimit.le_smul_of_tendsto (R := 1) ENNReal.one_ne_top ht (hL (k + 1))
      (fun j => by simpa using (retained_mono (R := R) (m := m) (N := s j) (k := k)))
  · simpa using GinibreLimit.le_smul_of_tendsto (R := 1) ENNReal.one_ne_top (hL (k + 1))
      ((hUncut R m).comp hs.tendsto_atTop)
      (fun j => by simpa using (retained_le (R := R) (m := m) (N := s j) (k := k + 1)))


private theorem tendsto_measure_univ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {U : ℕ → FiniteMeasure X} {u : FiniteMeasure X} (h : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => (U n : Measure X) univ) atTop (𝓝 ((u : Measure X) univ)) := by
  simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
    ((ENNReal.continuous_coe.tendsto u.mass).comp h.mass)

/-- Transfer the QG1 defect to the two weak limits and then to every measurable set. -/
theorem limitMassDefectContract (hUncut : UncutConvergenceContract) (hOrder : LimitOrderContract)
    (hFiniteDefect : FiniteMassDefectContract) : LimitMassDefectContract := by
  intro R m s L hs hL k A hA
  let J : Measure (WindowSpace m) := infiniteJoint R m
  let K : Measure (WindowSpace m) := L k
  have hle : K ≤ J := (hOrder R m s L hs hL k).2.2.1.trans
    (hOrder R m s L hs hL k).2.2.2
  have hmass : J univ ≤ K univ + massDefect R k :=
    le_of_tendsto_of_tendsto'
      (tendsto_measure_univ ((hUncut R m).comp hs.tendsto_atTop))
      ((tendsto_measure_univ (hL k)).add tendsto_const_nhds)
      (fun j => hFiniteDefect R m (s j) k)
  have hdef : (J - K) univ ≤ massDefect R k := by
    rw [Measure.sub_apply MeasurableSet.univ hle]
    exact tsub_le_iff_right.2 (by simpa [add_comm] using hmass)
  calc
    J A = (J - K) A + K A := by rw [← Measure.add_apply, Measure.sub_add_cancel_of_le hle]
    _ ≤ massDefect R k + K A := by gcongr; exact (measure_mono (subset_univ _)).trans hdef
    _ = K A + massDefect R k := add_comm _ _

/-- The retained limits increase setwise to the entire uncut joint. -/
theorem limit_apply_eq_iSup (hOrder : LimitOrderContract) (hDefect : LimitMassDefectContract)
    (R : ℕ+) (m : ℕ) (s : ℕ → ℕ) (L : ℕ → FiniteMeasure (WindowSpace m))
    (hs : StrictMono s) (hL : ∀ k, Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 (L k)))
    {A : Set (WindowSpace m)} (hA : MeasurableSet A) :
    (infiniteJoint R m : Measure (WindowSpace m)) A = ⨆ k, (L k : Measure (WindowSpace m)) A := by
  let M := ⨆ k, (L k : Measure (WindowSpace m)) A
  have hmono (k : ℕ) := (hOrder R m s L hs hL k).2.2.1.trans
    (hOrder R m s L hs hL k).2.2.2
  apply le_antisymm
  · have ht : Tendsto (fun k => M + massDefect R k) atTop (𝓝 M) := by
      simpa only [add_zero] using (massDefect_tendsto R).const_add M
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun k => (hDefect R m s L hs hL k A hA).trans
      (add_le_add_left (le_iSup (fun j => (L j : Measure (WindowSpace m)) A) k) _)
  · exact iSup_le fun k => hmono k A

private theorem continuous_permute {m : ℕ} (σ : Equiv.Perm (Fin m)) : Continuous (permute σ) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_snd)

private theorem retained_symmetry (hSym : FiniteLiftSymmetryContract)
    (R : ℕ+) (m N k : ℕ) (σ : Equiv.Perm (Fin m)) :
    (retainedJoint R m N k : Measure (WindowSpace m)).map (permute σ) = retainedJoint R m N k := by
  let A : Set (WindowSpace m) := Prod.fst ⁻¹' QGStats.good (radiusReal R) (k + 1)
  have hA : MeasurableSet A := measurable_fst (QGStats.measurableSet_good _ _)
  have he : permute σ ⁻¹' A = A := rfl
  change (((finiteJoint R m N : Measure (WindowSpace m)).restrict A).map (permute σ)) =
    (finiteJoint R m N : Measure (WindowSpace m)).restrict A
  conv_lhs => rw [← he, ← Measure.restrict_map (continuous_permute σ).measurable hA]
  rw [hSym R m N σ]

private theorem limit_symmetry (hSym : FiniteLiftSymmetryContract) {R : ℕ+} {m k : ℕ}
    {s : ℕ → ℕ} {L : FiniteMeasure (WindowSpace m)}
    (hL : Tendsto (fun j => retainedJoint R m (s j) k) atTop (𝓝 L))
    (σ : Equiv.Perm (Fin m)) :
    (L : Measure (WindowSpace m)).map (permute σ) = L := by
  have he (j : ℕ) : (retainedJoint R m (s j) k).map (permute σ) = retainedJoint R m (s j) k :=
    Subtype.ext (retained_symmetry hSym R m (s j) k σ)
  have ht := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL (continuous_permute σ)
  simp only [he] at ht
  exact congrArg (fun M : FiniteMeasure (WindowSpace m) => (M : Measure (WindowSpace m)))
    (tendsto_nhds_unique ht hL)


/-- A jointly bounded density supplies a finite disintegrating kernel with the two
bounds on every section. Its agreement with the canonical conditional kernel is
almost everywhere. This is the bounded-density step of DB1-RR-SPEC l.180. -/
theorem compProd_comparable_version {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (J : Measure (α × β)) [IsFiniteMeasure J] (W : Measure β) [IsFiniteMeasure W]
    {c C : ℝ≥0∞} (hcC : c ≤ C) (hC : C ≠ ⊤)
    (hlo : c • J.fst.prod W ≤ J) (hhi : J ≤ C • J.fst.prod W) :
    ∃ κ : Kernel α β, ∃ _ : IsFiniteKernel κ,
      J = J.fst ⊗ₘ κ ∧ ∀ a, c • W ≤ κ a ∧ κ a ≤ C • W := by
  let V := J.fst.prod W
  let h := J.rnDeriv V
  have hm : Measurable h := J.measurable_rnDeriv V
  have hv : V.withDensity h = J :=
    Measure.withDensity_rnDeriv_eq J V (Measure.absolutelyContinuous_of_le_smul hhi)
  have hset (A : Set (α × β)) (hA : MeasurableSet A) :
      (∫⁻ y in A, h y ∂V) = J A := by rw [← withDensity_apply h hA, hv]
  have hlo' : ∀ᵐ y ∂V, c ≤ h y := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => c) measurable_const
    intro A hA _
    rw [hset A hA, lintegral_const, Measure.restrict_apply_univ, ← smul_eq_mul,
      ← Measure.smul_apply]
    exact hlo A
  have hhi' : ∀ᵐ y ∂V, h y ≤ C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
    intro A hA _
    rw [hset A hA, lintegral_const, Measure.restrict_apply_univ, ← smul_eq_mul,
      ← Measure.smul_apply]
    exact hhi A
  let g (a : α) (b : β) := min C (max c (h (a,b)))
  have hg : Measurable (Function.uncurry g) := measurable_const.min (measurable_const.max hm)
  have hgc : ∀ᵐ y ∂V, g y.1 y.2 = h y := by
    filter_upwards [hlo', hhi'] with y yl yu
    exact (congrArg (min C) (max_eq_right yl)).trans (min_eq_right yu)
  let κ₀ : Kernel α β := Kernel.const α W
  let κ := κ₀.withDensity g
  let _ : IsFiniteKernel κ :=
    Kernel.isFiniteKernel_withDensity_of_bounded κ₀ hC (fun _ _ => min_le_left _ _)
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · rw [Measure.compProd_withDensity hg, show J.fst ⊗ₘ κ₀ = V from Measure.compProd_const]
    exact ((withDensity_congr_ae hgc).trans hv).symm
  · intro a
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
    constructor
    · rw [← withDensity_const (μ := W) c]
      exact withDensity_mono (Eventually.of_forall fun b => le_min hcC (le_max_left _ _))
    · rw [← withDensity_const (μ := W) C]
      exact withDensity_mono (Eventually.of_forall fun b => min_le_left _ _)

/-- RR4, DB1-RR-SPEC l.180. Paste the normalized reference on the measurable
exceptional exterior set to get a probability kernel with both bounds everywhere. -/
theorem compProd_comparable_markov_version {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (J : Measure (α × β)) [IsFiniteMeasure J] (W : Measure β) [IsFiniteMeasure W]
    {c C : ℝ≥0∞} (hW : W univ ≠ 0) (hC : C ≠ ⊤)
    (hLowerMass : c * W univ ≤ 1) (hUpperMass : 1 ≤ C * W univ)
    (hlo : c • J.fst.prod W ≤ J) (hhi : J ≤ C • J.fst.prod W) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ J = J.fst ⊗ₘ κ ∧
      ∀ a, c • W ≤ κ a ∧ κ a ≤ C • W := by
  classical
  have ht := measure_ne_top W univ
  have he : W univ * (W univ)⁻¹ = 1 := ENNReal.mul_inv_cancel hW ht
  have hab : c ≤ (W univ)⁻¹ ∧ (W univ)⁻¹ ≤ C := by
    constructor
    · apply (ENNReal.mul_le_mul_iff_right hW ht).1
      rw [he, mul_comm (W univ)]
      exact hLowerMass
    · apply (ENNReal.mul_le_mul_iff_right hW ht).1
      rw [he, mul_comm (W univ)]
      exact hUpperMass
  obtain ⟨κ, hκ, hdis, hb⟩ := compProd_comparable_version J W (hab.1.trans hab.2) hC hlo hhi
  let A := {a | κ a univ = 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (Kernel.measurable_coe κ MeasurableSet.univ) measurable_const
  have hfull : ∀ᵐ a ∂J.fst, a ∈ A := by
    filter_upwards [eq_condKernel_of_measure_eq_compProd κ hdis] with a ha
    change κ a univ = 1
    rw [ha, measure_univ]
  let ν := (W univ)⁻¹ • W
  let η := Kernel.piecewise hA κ (Kernel.const α ν)
  have hv : ν univ = 1 := by
    change ((W univ)⁻¹ • W) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, he]
  have hη : IsMarkovKernel η := ⟨fun a => ⟨by
    by_cases ha : a ∈ A
    · rw [Kernel.piecewise_apply, ite_eq_left ha]
      exact ha
    · rw [Kernel.piecewise_apply, ite_eq_right ha, Kernel.const_apply]
      exact hv⟩⟩
  refine ⟨η, hη, hdis.trans (Measure.compProd_congr ?_), ?_⟩
  · filter_upwards [hfull] with a ha
    rw [Kernel.piecewise_apply, ite_eq_left ha]
  · intro a
    by_cases ha : a ∈ A
    · rw [Kernel.piecewise_apply, ite_eq_left ha]
      exact hb a
    · rw [Kernel.piecewise_apply, ite_eq_right ha, Kernel.const_apply]
      exact ⟨by change c • W ≤ (W univ)⁻¹ • W; gcongr; exact hab.1,
        by change (W univ)⁻¹ • W ≤ C • W; gcongr; exact hab.2⟩

/-- The joint inequalities imply both measure inequalities on a single full set of
exteriors for the canonical conditional kernel. -/
theorem ae_condKernel_comparable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (J : Measure (α × β)) [IsFiniteMeasure J] (W : Measure β) [IsFiniteMeasure W]
    {c C : ℝ≥0∞} (hcC : c ≤ C) (hC : C ≠ ⊤)
    (hlo : c • J.fst.prod W ≤ J) (hhi : J ≤ C • J.fst.prod W) :
    ∀ᵐ a ∂J.fst, c • W ≤ J.condKernel a ∧ J.condKernel a ≤ C • W := by
  obtain ⟨κ, hκ, hdis, hbounds⟩ := compProd_comparable_version J W hcC hC hlo hhi
  filter_upwards [eq_condKernel_of_measure_eq_compProd κ hdis] with a ha
  rw [← ha]
  exact hbounds a


/-- The reference normalizer is strictly positive even for the empty window tuple. -/
theorem referencePositiveContract : ReferencePositiveContract := by
  intro R m
  let V := windowLabels (qgBall R) m
  have hV : MeasurableSet V := measurableSet_windowLabels Metric.isOpen_ball.measurableSet m
  have hVo : IsOpen V := by
    have he : V = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' qgBall R := by
      ext x
      simp [V, windowLabels]
    rw [he]
    exact isOpen_iInter_of_finite (fun i : Fin m => Metric.isOpen_ball.preimage (continuous_apply i))
  let x (i : Fin m) : ℂ := ((i : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)
  have hx : x ∈ V := by
    intro i
    change dist (x i) 0 < radiusReal R
    rw [dist_zero_right, show x i = ((i : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) from rfl,
      norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine (div_lt_one (by positivity : 0 < ((m + 1 : ℕ) : ℝ))).2 (by exact_mod_cast
      (lt_trans i.isLt (Nat.lt_succ_self m))) |>.trans_le ?_
    exact_mod_cast R.pos
  have hxInj : Function.Injective x := by
    intro i j hij
    have hd : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have he := (div_left_inj' hd).1 hij
    exact Fin.ext (by exact_mod_cast he)
  have hwx : 0 < Ginibre.Finite.wt x := by
    unfold Ginibre.Finite.wt Ginibre.Finite.vdm2
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ => Finset.prod_pos fun i hi => ?_)
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun he =>
      (Finset.mem_Ioi.mp hi).ne (hxInj he)))) _
  let f := V.indicator (fun x : Fin m → ℂ => Ginibre.Finite.wt x)
  have hf : Integrable f volume := (Ginibre.Finite.integrable_wt m).indicator hV
  have hnn : ∀ y, 0 ≤ f y := fun y =>
    Set.indicator_nonneg (fun _ _ => Ginibre.Finite.wt_nonneg _) _
  have hpos : 0 < ∫ y, f y := by
    rw [integral_pos_iff_support_of_nonneg hnn hf]
    have hopen : IsOpen (V ∩ {y | 0 < Ginibre.Finite.wt y}) :=
      hVo.inter (isOpen_lt continuous_const (Ginibre.Finite.continuous_wt m))
    refine (hopen.measure_pos volume ⟨x, hx, hwx⟩).trans_le (measure_mono ?_)
    rintro y ⟨hy, hwy⟩
    rw [Function.mem_support, show f y = Ginibre.Finite.wt y from indicator_of_mem hy _]
    exact ne_of_gt hwy
  have he : ENNReal.ofReal (∫ y, f y) = windowReference (qgBall R) m univ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hnn),
      windowReference, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_indicator hV]
    apply lintegral_congr
    intro y
    by_cases h : y ∈ V <;> simp [f, V, h, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [← he, ENNReal.toReal_ofReal hpos.le]
  exact hpos

private theorem comparisonMassBounds (R : ℕ+) (m k : ℕ) :
    ENNReal.ofReal (lowerConstant R m k) * windowReference (qgBall R) m univ ≤ 1 ∧
      1 ≤ ENNReal.ofReal (upperConstant R m k) * windowReference (qgBall R) m univ := by
  have hR : 0 < radiusReal R := by exact_mod_cast R.pos
  have hlog : 0 ≤ logConstant R := by unfold logConstant; positivity
  have ha : 0 < crossLower R m k := by unfold crossLower; positivity
  have hb : 0 < crossUpper R m k := by unfold crossUpper; positivity
  have hab : crossLower R m k ≤ crossUpper R m k := by
    have h₁ : crossLower R m k ≤ 1 := by
      unfold crossLower
      have hexp : -(m : ℝ) * logConstant R * ((k + 1 : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hlog)
          (Nat.cast_nonneg _)
      have hbase : (1 : ℝ) ≤ 1 + ((k + 1 : ℕ) : ℝ) * radiusReal R :=
        le_add_of_nonneg_right (by positivity)
      refine (mul_le_of_le_one_right (Real.exp_nonneg _) ?_).trans
        (Real.exp_le_one_iff.2 hexp)
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hbase)
    have h₂ : 1 ≤ crossUpper R m k := by
      unfold crossUpper
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.2 (by positivity))
        (one_le_pow₀ (by norm_num))
    exact h₁.trans h₂
  let W := windowReference (qgBall R) m univ
  have hW : W ≠ ⊤ := measure_ne_top (reference R m : Measure (Fin m → ℂ)) _
  have hZ : 0 < W.toReal := referencePositiveContract R m
  have hW' : ENNReal.ofReal W.toReal = W := ENNReal.ofReal_toReal hW
  have he₁ : lowerConstant R m k * W.toReal = crossLower R m k / crossUpper R m k := by
    unfold lowerConstant
    change _ / (_ * W.toReal) * W.toReal = _
    rw [← div_div, div_mul_cancel₀ _ hZ.ne']
  have he₂ : upperConstant R m k * W.toReal = crossUpper R m k / crossLower R m k := by
    unfold upperConstant
    change _ / (_ * W.toReal) * W.toReal = _
    rw [← div_div, div_mul_cancel₀ _ hZ.ne']
  have hc : 0 ≤ upperConstant R m k := by unfold upperConstant; positivity
  change ENNReal.ofReal (lowerConstant R m k) * W ≤ 1 ∧
    1 ≤ ENNReal.ofReal (upperConstant R m k) * W
  rw [← hW', ← ENNReal.ofReal_mul (lowerConstant_pos referencePositiveContract R m k).le,
    ← ENNReal.ofReal_mul hc, he₁, he₂, ← ENNReal.ofReal_one]
  exact ⟨ENNReal.ofReal_le_ofReal ((div_le_one hb).2 hab),
    ENNReal.ofReal_le_ofReal ((one_le_div ha).2 hab)⟩

private theorem measure_fst_eq {m : ℕ} (L : FiniteMeasure (WindowSpace m)) :
    (L.map Prod.fst : Measure Conf) = (L : Measure (WindowSpace m)).fst := rfl

/-- Reinsertion converts the increasing retained joint limits to the frozen
window contract. The limit-order and defect interfaces are stated separately. -/
theorem ginInf_ginibreWindowQG_of_limit_order (hDiag : DiagonalExtractionContract)
    (hOrder : LimitOrderContract) (hDefect : LimitMassDefectContract)
    (hFiniteSym : FiniteLiftSymmetryContract) (hLift : SymmetricLiftContract) :
    GinibreWindowQG (GinibreLimit.ginInf : Measure Conf) := by
  choose s L hs hL using hDiag
  let R (b : ℕ) : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
  let P (b m k : ℕ) : FiniteMeasure Conf := (L (R b) m k).map reinsert
  have hPmono (b m : ℕ) : Monotone (fun k => (P b m k : Measure Conf)) := by
    apply monotone_nat_of_le_succ
    intro k
    exact Measure.map_mono ((hOrder (R b) m (s (R b) m) (L (R b) m) (hs _ _)
      (hL _ _) k).2.2.1) (measurable_reinsert m)
  refine ⟨{
    radius := R
    radius_strictMono := fun i j hij => Nat.add_lt_add_right hij 1
    radius_tendsto := tendsto_add_atTop_nat 1
    cutoff := P
    sectorFinite := fun _ _ => inferInstance
    cutoff_mono := hPmono
    cutoff_tendsto := ?_
    comparison := ?_ }⟩
  · intro b m
    let Q : Measure Conf := (GinibreLimit.ginInf : Measure Conf).restrict
      (sectorSet (qgBall (R b)) m)
    have hB : MeasurableSet (qgBall (R b)) := Metric.isOpen_ball.measurableSet
    have hm : ((infiniteJoint (R b) m : FiniteMeasure (WindowSpace m)) :
        Measure (WindowSpace m)).map reinsert = Q :=
      windowJoint_map_reinsert _ hB m
    have hsup (A : Set Conf) (hA : MeasurableSet A) :
        Q A = ⨆ k, (P b m k : Measure Conf) A := by
      rw [← hm, Measure.map_apply (measurable_reinsert m) hA]
      simp only [P, FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_reinsert m) hA]
      exact limit_apply_eq_iSup hOrder hDefect _ _ _ _ (hs _ _) (hL _ _)
        (measurable_reinsert m hA)
    apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
    intro f
    exact MonoClose.tendsto_lintegral_of_monotone_measure (hPmono b m) hsup
      f.continuous.measurable.coe_nnreal_ennreal
  · intro b m k
    let J := windowJoint (P b m k : Measure Conf) (qgBall (R b)) m
    let W := windowReference (qgBall (R b)) m
    let c := lowerConstant (R b) m k
    let C := upperConstant (R b) m k
    have hB : MeasurableSet (qgBall (R b)) := Metric.isOpen_ball.measurableSet
    let _ : Fact (MeasurableSet (qgBall (R b))) := ⟨hB⟩
    let _ : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
    let _ : IsFiniteMeasure W := (reference (R b) m).2
    have hO := hOrder (R b) m (s (R b) m) (L (R b) m) (hs _ _) (hL _ _) k
    have hle := hO.2.2.1.trans hO.2.2.2
    have hsupport : ∀ᵐ y ∂(L (R b) m k : Measure (WindowSpace m)),
        (∀ i, y.2 i ∈ qgBall (R b)) ∧ y.1.toMeasure (qgBall (R b)) = 0 :=
      ae_mono hle (ae_windowJoint _ hB m)
    have he : J = (L (R b) m k : Measure (WindowSpace m)) :=
      hLift _ _ _ hsupport (limit_symmetry hFiniteSym (hL _ _ k))
    have hRef :
        (referenceProduct (R b) (L (R b) m k) : Measure (WindowSpace m)) =
          (L (R b) m k : Measure (WindowSpace m)).fst.prod W := by
      rw [referenceProduct, FiniteMeasure.toMeasure_prod, measure_fst_eq]
      rfl
    have hlo : ENNReal.ofReal c • J.fst.prod W ≤ J := by rw [he, ← hRef]; exact hO.1
    have hhi : J ≤ ENNReal.ofReal C • J.fst.prod W := by rw [he, ← hRef]; exact hO.2.1
    have hM : W univ ≠ 0 := fun h => by
      have hp := referencePositiveContract (R b) m
      change 0 < (W univ).toReal at hp
      simp [h] at hp
    have hMass := comparisonMassBounds (R b) m k
    have hCC : ENNReal.ofReal c ≤ ENNReal.ofReal C := by
      exact (ENNReal.mul_le_mul_iff_right hM (measure_ne_top W _)).1
        (by simpa only [mul_comm (W univ)] using hMass.1.trans hMass.2)
    have hF := ae_condKernel_comparable J W hCC ENNReal.ofReal_ne_top hlo hhi
    have hc0 : 0 < c := lowerConstant_pos referencePositiveContract _ _ _
    filter_upwards [hF] with a ha
    let d := max c⁻¹ C
    have hd : 0 < d := (inv_pos.mpr hc0).trans_le (le_max_left _ _)
    refine ⟨d, hd, ?_, ?_⟩
    · have hinv : d⁻¹ ≤ c := by
        simpa using inv_anti₀ (inv_pos.mpr hc0) (le_max_left c⁻¹ C)
      exact (by gcongr : ENNReal.ofReal d⁻¹ • W ≤ ENNReal.ofReal c • W).trans ha.1
    · exact ha.2.trans (by gcongr; exact le_max_right c⁻¹ C)

/-- QG5 assembly in contract form. The comparisons, nesting and mass defect at
the limit are consequences of the explicitly named finite and weak-limit inputs. -/
theorem ginInf_ginibreWindowQG_of_limits
    (hFinite : FiniteComparisonContract) (hUncut : UncutConvergenceContract)
    (hDiag : DiagonalExtractionContract) (hProd : ProductMarginalConvergenceContract)
    (hFiniteSym : FiniteLiftSymmetryContract) (hLift : SymmetricLiftContract) :
    GinibreWindowQG (GinibreLimit.ginInf : Measure Conf) := by
  have hOrder := limitOrderContract hUncut hFinite hProd
  exact ginInf_ginibreWindowQG_of_limit_order hDiag hOrder
    (limitMassDefectContract hUncut hOrder finiteMassDefectContract) hFiniteSym hLift

end
end Ginibre.Dyn.QGAssemble
