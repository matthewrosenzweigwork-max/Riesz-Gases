import Ginibre.Dyn.QGStats
import Ginibre.Dyn.QGLift
import Ginibre.Dyn.WindowQG

/-! Ginibre window cutoff order, symmetry, and exhaustion on the ambient carrier. -/

namespace Ginibre.Dyn.QGInherit

open MeasureTheory Filter Set Metric
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.SectorLift Ginibre.Dyn.QGLift GinibreLimit
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

/-- QG1 and the ordered lift use the same exterior, including the circle. -/
theorem exterior_eq (R : ℝ) :
    QGStats.exterior R = SectorLift.exterior (ball 0 R) measurableSet_ball := rfl

/-- The finite sector retained by the two exterior cutoff tests. -/
def cutSector (R : ℝ) (m k : ℕ) : Set Conf :=
  sectorSet (ball 0 R) m ∩ QGStats.exterior R ⁻¹' QGStats.good R k

theorem measurableSet_cutSector (R : ℝ) (m k : ℕ) : MeasurableSet (cutSector R m k) :=
  (measurableSet_sectorSet measurableSet_ball m).inter
    (QGStats.measurable_exterior R (QGStats.measurableSet_good R k))

/-- The canonical ambient joint of the retained finite Ginibre sector. -/
def cutWindowJoint (N : ℕ) (R : ℝ) (m k : ℕ) : FiniteMeasure (Conf × (Fin m → ℂ)) :=
  ⟨windowJoint ((gin N : Measure Conf).restrict (cutSector R m k)) (ball 0 R) m,
    inferInstance⟩

/-- The uniform missed-mass bound, written in the same units as the joint. -/
def cutoffDefect (R : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((QGStats.cutoffConstant R + 2 * R) / (k : ℝ) + ((k : ℝ)⁻¹) ^ 2)

theorem tendsto_cutoffDefect (R : ℝ) : Tendsto (cutoffDefect R) atTop (𝓝 0) := by
  have hdiv := tendsto_const_div_atTop_nhds_zero_nat (QGStats.cutoffConstant R + 2 * R)
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  change Tendsto (fun k : ℕ => ENNReal.ofReal
    ((QGStats.cutoffConstant R + 2 * R) / (k : ℝ) + ((k : ℝ)⁻¹) ^ 2)) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto (0 + (0 : ℝ) ^ 2)).comp (hdiv.add (hinv.pow 2))

theorem windowJoint_mono {P Q : Measure Conf} (hPQ : P ≤ Q)
    {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) : windowJoint P B m ≤ windowJoint Q B m := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hF : Measurable ((A.indicator 1) : Conf × (Fin m → ℂ) → ℝ≥0∞) :=
    measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_windowJoint P hB m hF, lintegral_windowJoint Q hB m hF]
  exact mul_le_mul' le_rfl (lintegral_mono' hPQ le_rfl)

theorem cutWindowJoint_mono (N : ℕ) (R : ℝ) (m : ℕ) {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    (cutWindowJoint N R m k : Measure (Conf × (Fin m → ℂ))) ≤
      (cutWindowJoint N R m l : Measure (Conf × (Fin m → ℂ))) :=
  windowJoint_mono (Measure.restrict_mono_set _ (inter_subset_inter_right _
    (preimage_mono (QGStats.good_mono hk hkl)))) measurableSet_ball m

theorem cutWindowJoint_le_uncut (N : ℕ) (R : ℝ) (m k : ℕ) :
    (cutWindowJoint N R m k : Measure (Conf × (Fin m → ℂ))) ≤
      (uncutWindowJoint (gin N : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) :=
  windowJoint_mono (Measure.restrict_mono_set _ inter_subset_left) measurableSet_ball m

theorem cutWindowJoint_mass_defect (N : ℕ) {R : ℝ} (hR : 0 < R) (m : ℕ)
    {k : ℕ} (hk : 0 < k) :
    (uncutWindowJoint (gin N : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) univ -
      (cutWindowJoint N R m k : Measure (Conf × (Fin m → ℂ))) univ ≤ cutoffDefect R k := by
  let P := (gin N : Measure Conf).restrict (sectorSet (ball 0 R) m)
  let G := QGStats.exterior R ⁻¹' QGStats.good R k
  have hG : MeasurableSet G := QGStats.measurable_exterior R (QGStats.measurableSet_good R k)
  have hp : (gin N : Measure Conf).restrict (cutSector R m k) = P.restrict G := by
    rw [Measure.restrict_restrict hG, cutSector, inter_comm]
  change windowJoint P (ball 0 R) m univ -
    windowJoint ((gin N : Measure Conf).restrict (cutSector R m k)) (ball 0 R) m univ ≤ _
  rw [hp, windowJoint_univ _ measurableSet_ball, windowJoint_univ _ measurableSet_ball]
  have hB := measurableSet_sectorSet (B := ball (0 : ℂ) R) measurableSet_ball m
  have hsplit := congrArg (fun M : Measure Conf => M (sectorSet (ball 0 R) m))
    (Measure.restrict_compl_add_restrict (μ := P) hG)
  rw [Measure.add_apply] at hsplit
  rw [← hsplit, ENNReal.add_sub_cancel_right (measure_ne_top _ _), Measure.restrict_apply hB]
  exact ((measure_mono inter_subset_right).trans
    (Measure.restrict_le_self Gᶜ)).trans (QGStats.qg_good_mono_defect N hR hk).2.2

/-- A measure is slot-symmetric when every slot permutation preserves it. -/
def SlotSymmetric {m : ℕ} (J : Measure (Conf × (Fin m → ℂ))) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), J.map (slotPerm σ) = J

/-- The ordered Campbell lift counts all slot orders, including repeated locations by occurrence. -/
theorem windowJoint_slotSymmetric (P : Measure Conf) {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) : SlotSymmetric (windowJoint P B m) := by
  intro σ
  ext A hA
  have hσ := (continuous_slotPerm σ).measurable
  have hF : Measurable ((A.indicator 1) : Conf × (Fin m → ℂ) → ℝ≥0∞) :=
    measurable_one.indicator hA
  rw [Measure.map_apply hσ hA, ← lintegral_indicator_one (hσ hA),
    ← lintegral_indicator_one hA,
    lintegral_windowJoint P hB m (measurable_one.indicator (hσ hA)),
    lintegral_windowJoint P hB m hF]
  congr 1
  apply lintegral_congr
  intro ξ
  let e := σ.symm.embeddingCongr (Equiv.refl (Occ ξ))
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro ι
  have htuple : tuple ξ (e ι) = tuple ξ ι ∘ σ := rfl
  have hrange : range (e ι) = range ι := σ.surjective.range_comp _
  have herase : erase ξ (e ι) = erase ξ ι := by
    apply Conf.ext
    rw [erase_toMeasure, erase_toMeasure]
    exact congrArg (fun A : Set (Occ ξ) =>
      Measure.sum (fun u : ↥Aᶜ => Measure.dirac u.1.1)) hrange
  have hmem : (tuple ξ (e ι), erase ξ (e ι)) ∈ windowSet B m ↔
      (tuple ξ ι, erase ξ ι) ∈ windowSet B m := by
    rw [htuple, herase]
    change ((∀ i, tuple ξ ι (σ i) ∈ B) ∧ (erase ξ ι).toMeasure B = 0) ↔ _
    exact and_congr_left' ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  by_cases h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h), htuple, herase]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun he => h (hmem.mp he))]

theorem cutWindowJoint_slotSymmetric (N : ℕ) (R : ℝ) (m k : ℕ) :
    SlotSymmetric (cutWindowJoint N R m k : Measure (Conf × (Fin m → ℂ))) :=
  windowJoint_slotSymmetric _ measurableSet_ball m

theorem uncutWindowJoint_slotSymmetric (P : Measure Conf) [IsFiniteMeasure P] (R : ℝ) (m : ℕ) :
    SlotSymmetric (uncutWindowJoint P R m : Measure (Conf × (Fin m → ℂ))) :=
  windowJoint_slotSymmetric _ measurableSet_ball m

theorem isClosed_slotSymmetric (m : ℕ) :
    IsClosed {J : FiniteMeasure (Conf × (Fin m → ℂ)) |
      SlotSymmetric (J : Measure (Conf × (Fin m → ℂ)))} := by
  have he : {J : FiniteMeasure (Conf × (Fin m → ℂ)) |
       SlotSymmetric (J : Measure (Conf × (Fin m → ℂ)))} =
      ⋂ σ : Equiv.Perm (Fin m), {J | J.map (slotPerm σ) = J} := by
    ext J
    simp [SlotSymmetric, ← FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_injective.eq_iff]
  rw [he]
  exact isClosed_iInter fun σ => isClosed_eq (FiniteMeasure.continuous_map
    (continuous_slotPerm σ)) continuous_id

theorem slotSymmetric_of_tendsto {m : ℕ} {Js : ℕ → FiniteMeasure (Conf × (Fin m → ℂ))}
    {J : FiniteMeasure (Conf × (Fin m → ℂ))} (hJ : Tendsto Js atTop (𝓝 J))
    (hs : ∀ n, SlotSymmetric (Js n : Measure (Conf × (Fin m → ℂ)))) :
    SlotSymmetric (J : Measure (Conf × (Fin m → ℂ))) :=
  (isClosed_slotSymmetric m).mem_of_tendsto hJ (Eventually.of_forall hs)

private theorem tendsto_univ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Ps : ℕ → FiniteMeasure X} {P : FiniteMeasure X}
    (h : Tendsto Ps atTop (𝓝 P)) :
    Tendsto (fun j => (Ps j : Measure X) univ) atTop (𝓝 ((P : Measure X) univ)) := by
  simpa only [FiniteMeasure.ennreal_mass, Function.comp_def] using
    ((ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto P).comp h

/-- The simultaneous cutoff limits inherit the finite orders, symmetry, and uniform defect.
Index `k` represents the positive cutoff parameter `k + 1`. -/
theorem windowJoint_limit_inherits {R : ℝ} (hR : 0 < R) (m : ℕ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {J : ℕ → FiniteMeasure (Conf × (Fin m → ℂ))}
    (hJ : ∀ k, Tendsto (fun j => cutWindowJoint (φ j) R m (k + 1)) atTop (𝓝 (J k))) :
    Monotone (fun k => (J k : Measure (Conf × (Fin m → ℂ)))) ∧
      ∀ k, (J k : Measure (Conf × (Fin m → ℂ))) ≤ uncutWindowJoint (ginInf : Measure Conf) R m ∧
        SlotSymmetric (J k : Measure (Conf × (Fin m → ℂ))) ∧
        (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) univ -
          (J k : Measure (Conf × (Fin m → ℂ))) univ ≤ cutoffDefect R (k + 1) := by
  have hU := (tendsto_windowJoint_uncut hR m).comp hφ
  refine ⟨monotone_nat_of_le_succ (fun k => ?_), fun k => ⟨?_, ?_, ?_⟩⟩
  · simpa using GinibreLimit.le_smul_of_tendsto (R := 1) ENNReal.one_ne_top
      (hJ k) (hJ (k + 1)) (fun j => by
        simpa using cutWindowJoint_mono (φ j) R m (Nat.succ_pos k) (Nat.le_succ (k + 1)))
  · simpa using GinibreLimit.le_smul_of_tendsto (R := 1) ENNReal.one_ne_top (hJ k) hU
      (fun j => by simpa using cutWindowJoint_le_uncut (φ j) R m (k + 1))
  · exact slotSymmetric_of_tendsto (hJ k) (fun j => cutWindowJoint_slotSymmetric (φ j) R m (k + 1))
  · have ht := ENNReal.Tendsto.sub (tendsto_univ hU) (tendsto_univ (hJ k))
      (Or.inl (measure_ne_top _ _))
    exact le_of_tendsto' ht (fun j => cutWindowJoint_mass_defect (φ j) hR m (Nat.succ_pos k))

theorem ae_windowJoint_of_le_uncut {R : ℝ} {m : ℕ}
    {J : Measure (Conf × (Fin m → ℂ))}
    (hle : J ≤ (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ)))) :
    ∀ᵐ y ∂J, (∀ i, y.2 i ∈ ball (0 : ℂ) R) ∧ y.1.toMeasure (ball 0 R) = 0 :=
  hle.absolutelyContinuous.ae_le (ae_windowJoint _ measurableSet_ball m)

/-- Reinsertion of an inherited limit recovers its canonical ordered joint. -/
theorem windowJoint_of_reinsert_of_le_uncut {R : ℝ} {m : ℕ}
    (J : FiniteMeasure (Conf × (Fin m → ℂ)))
    (hle : (J : Measure (Conf × (Fin m → ℂ))) ≤ uncutWindowJoint (ginInf : Measure Conf) R m)
    (hsym : SlotSymmetric (J : Measure (Conf × (Fin m → ℂ)))) :
    windowJoint ((J : Measure (Conf × (Fin m → ℂ))).map reinsert) (ball 0 R) m = J :=
  windowJoint_of_symmetric measurableSet_ball _ hsym (ae_windowJoint_of_le_uncut hle)

private theorem tendsto_of_defect_le {e d : ℕ → ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0))
    (hle : ∀ k, e k ≤ d k) : Tendsto e atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => zero_le) hle

private theorem apply_defect_le_mass_defect {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsFiniteMeasure Q] (hQP : Q ≤ P)
    {A : Set X} (hA : MeasurableSet A) :
    P A - Q A ≤ P univ - Q univ := by
  rw [← Measure.sub_apply hA hQP, ← Measure.sub_apply MeasurableSet.univ hQP]
  exact measure_mono (subset_univ _)

/-- A vanishing total defect bounds the defect on every measurable set. -/
private theorem tendsto_apply_of_mass_defect {X : Type*} [MeasurableSpace X]
    {Ps : ℕ → FiniteMeasure X} {P : FiniteMeasure X}
    (hle : ∀ k, (Ps k : Measure X) ≤ P)
    (hd : Tendsto (fun k => (P : Measure X) univ - (Ps k : Measure X) univ) atTop (𝓝 0))
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun k => (Ps k : Measure X) A) atTop (𝓝 ((P : Measure X) A)) := by
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top _ _) (fun k => hle k A)).1
  exact tendsto_of_defect_le hd (fun k => apply_defect_le_mass_defect (hle k) hA)

/-- The same defect controls integration of bounded continuous tests. -/
private theorem tendsto_of_mass_defect {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Ps : ℕ → FiniteMeasure X} {P : FiniteMeasure X}
    (hle : ∀ k, (Ps k : Measure X) ≤ P)
    (hd : Tendsto (fun k => (P : Measure X) univ - (Ps k : Measure X) univ) atTop (𝓝 0)) :
    Tendsto Ps atTop (𝓝 P) := by
  let Ds (k : ℕ) : FiniteMeasure X :=
    ⟨(P : Measure X) - (Ps k : Measure X), isFiniteMeasure_of_le _ Measure.sub_le⟩
  have hD : Tendsto Ds atTop (𝓝 0) := by
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    change Tendsto (fun k => (((P : Measure X) - (Ps k : Measure X)) univ).toNNReal)
      atTop (𝓝 0)
    simp_rw [Measure.sub_apply MeasurableSet.univ (hle _)]
    simpa only [Function.comp_def, ENNReal.toNNReal_zero] using
      (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hd
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hD ⊢
  intro F
  have hsum (k : ℕ) : (∫⁻ x, F x ∂(Ds k : Measure X)) + (∫⁻ x, F x ∂(Ps k : Measure X)) =
      ∫⁻ x, F x ∂(P : Measure X) := by
    rw [← lintegral_add_measure]
    change ∫⁻ x, F x ∂((P : Measure X) - (Ps k : Measure X) + (Ps k : Measure X)) = _
    rw [Measure.sub_add_cancel_of_le (hle k)]
  have hfin (Q : FiniteMeasure X) : (∫⁻ x, F x ∂(Q : Measure X)) ≠ ⊤ := by
    rw [← FiniteMeasure.testAgainstNN_coe_eq]
    exact ENNReal.coe_ne_top
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (hfin P)
    (fun k => lintegral_mono' (hle k) le_rfl)).1
  convert hD F using 1
  · ext k
    rw [← hsum k, ENNReal.add_sub_cancel_right (hfin (Ps k))]
  · simp

private theorem tendsto_cutoffDefect_succ (R : ℝ) :
    Tendsto (fun k : ℕ => cutoffDefect R (k + 1)) atTop (𝓝 0) :=
  (tendsto_cutoffDefect R).comp (tendsto_add_atTop_nat 1)

/-- The same quantitative bound holds on each measurable subset of the ambient joint. -/
theorem windowJoint_limit_apply_defect {R : ℝ} {m k : ℕ}
    {J : FiniteMeasure (Conf × (Fin m → ℂ))}
    (hle : (J : Measure (Conf × (Fin m → ℂ))) ≤ uncutWindowJoint (ginInf : Measure Conf) R m)
    (hd : (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) univ -
      (J : Measure (Conf × (Fin m → ℂ))) univ ≤ cutoffDefect R (k + 1))
    {A : Set (Conf × (Fin m → ℂ))} (hA : MeasurableSet A) :
    (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) A -
      (J : Measure (Conf × (Fin m → ℂ))) A ≤ cutoffDefect R (k + 1) :=
  (apply_defect_le_mass_defect hle hA).trans hd

/-- The increasing joint limits exhaust the uncut sector joint on every Borel set. -/
theorem windowJoint_limit_exhaustion {R : ℝ} {m : ℕ}
    {J : ℕ → FiniteMeasure (Conf × (Fin m → ℂ))}
    (hle : ∀ k, (J k : Measure (Conf × (Fin m → ℂ))) ≤ uncutWindowJoint (ginInf : Measure Conf) R m)
    (hd : ∀ k, (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) univ -
      (J k : Measure (Conf × (Fin m → ℂ))) univ ≤ cutoffDefect R (k + 1))
    {A : Set (Conf × (Fin m → ℂ))} (hA : MeasurableSet A) :
    Tendsto (fun k => (J k : Measure (Conf × (Fin m → ℂ))) A) atTop
      (𝓝 ((uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) A)) :=
  tendsto_apply_of_mass_defect hle (tendsto_of_defect_le (tendsto_cutoffDefect_succ R) hd) hA

/-- The finite-measure package for the target of the `WindowQGData.cutoff_tendsto` field. -/
def ginInfSector (R : ℝ) (m : ℕ) : FiniteMeasure Conf :=
  ⟨(ginInf : Measure Conf).restrict (sectorSet (ball 0 R) m), inferInstance⟩

theorem uncutWindowJoint_map_reinsert (R : ℝ) (m : ℕ) :
    (uncutWindowJoint (ginInf : Measure Conf) R m).map reinsert = ginInfSector R m := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map]
  change (windowJoint ((ginInf : Measure Conf).restrict (sectorSet (ball 0 R) m))
    (ball 0 R) m).map reinsert = _
  rw [windowJoint_map_reinsert _ measurableSet_ball, Measure.restrict_restrict_of_subset Subset.rfl]
  rfl

/-- The reinserted cutoffs inherit the increasing order and exhaust the infinite sector
both setwise and weakly, as required for the cutoff fields of `WindowQGData`. -/
theorem reinsert_limit_exhaustion {R : ℝ} {m : ℕ}
    {J : ℕ → FiniteMeasure (Conf × (Fin m → ℂ))}
    (hmono : Monotone (fun k => (J k : Measure (Conf × (Fin m → ℂ)))))
    (hle : ∀ k, (J k : Measure (Conf × (Fin m → ℂ))) ≤ uncutWindowJoint (ginInf : Measure Conf) R m)
    (hd : ∀ k, (uncutWindowJoint (ginInf : Measure Conf) R m : Measure (Conf × (Fin m → ℂ))) univ -
      (J k : Measure (Conf × (Fin m → ℂ))) univ ≤ cutoffDefect R (k + 1)) :
    Monotone (fun k => ((J k).map reinsert : Measure Conf)) ∧
      (∀ A : Set Conf, MeasurableSet A →
        Tendsto (fun k => ((J k).map reinsert : Measure Conf) A) atTop
          (𝓝 ((ginInfSector R m : Measure Conf) A))) ∧
      Tendsto (fun k => (J k).map reinsert) atTop (𝓝 (ginInfSector R m)) := by
  have hm := measurable_reinsert m
  have hle' (k : ℕ) : ((J k).map reinsert : Measure Conf) ≤ ginInfSector R m := by
    rw [← uncutWindowJoint_map_reinsert, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map]
    exact Measure.map_mono (hle k) hm
  have hd' : Tendsto (fun k => (ginInfSector R m : Measure Conf) univ -
      ((J k).map reinsert : Measure Conf) univ) atTop (𝓝 0) := by
    simpa only [← uncutWindowJoint_map_reinsert, FiniteMeasure.toMeasure_map,
      Measure.map_apply hm MeasurableSet.univ, preimage_univ] using
      tendsto_of_defect_le (tendsto_cutoffDefect_succ R) hd
  refine ⟨fun i j hij => ?_, fun A hA => tendsto_apply_of_mass_defect hle' hd' hA,
    tendsto_of_mass_defect hle' hd'⟩
  simpa only [FiniteMeasure.toMeasure_map] using Measure.map_mono (hmono hij) hm

end
end Ginibre.Dyn.QGInherit
