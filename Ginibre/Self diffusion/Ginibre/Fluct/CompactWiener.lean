import Ginibre.Dyn.T6Final
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Standard planar Wiener law on compact time intervals, realized by the
rooted Brownian driver of the Ginibre tag. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
open Ginibre.Dyn
open Ginibre.Dirichlet.CharacteristicBrownian (coord gaussianProduct)
open Ginibre.Dirichlet.DiffusionUniqueness (past)
open Ginibre.Dirichlet.FiltrationTransportGeneric (completeAt)
open JointCovariance (JointPath)

namespace Ginibre.Fluct

abbrev root := RootLaw.rootLaw
abbrev rootProb : ProbabilityMeasure JointPath := ⟨root, inferInstance⟩
abbrev TimeBox (R : ℝ≥0) := Icc (0 : ℝ≥0) R
abbrev BoxPath (R : ℝ≥0) := C(TimeBox R, ℂ)
abbrev X := RootedSDE.X
abbrev Y := RootedSDE.Y

def toBox (R : ℝ≥0) (w : C(ℝ≥0, ℂ)) : BoxPath R :=
  ⟨fun t => w t.val, w.continuous.comp continuous_subtype_val⟩

def spatialScale {R : ℝ≥0} (a : ℝ) (w : BoxPath R) : BoxPath R :=
  ⟨fun t => a • w t, by fun_prop⟩

def tagScale (R T : ℝ≥0) (w : JointPath) : BoxPath R :=
  ⟨fun t => (Real.sqrt (T : ℝ))⁻¹ • (X (T * t.val) w - X 0 w), by
    change Continuous (fun t : TimeBox R =>
      (Real.sqrt (T : ℝ))⁻¹ • ((w (T * t.val)).1 - (w 0).1))
    fun_prop⟩

def CompactMaps : Prop :=
  (∀ R, Measurable (toBox R)) ∧ (∀ (R : ℝ≥0) (a : ℝ), Measurable (spatialScale (R := R) a)) ∧
  ∀ R T, Measurable (tagScale R T)

def planarIncrementArray {R : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → TimeBox R)
    (w : BoxPath R) (ij : Fin n × Fin 2) : ℝ :=
  coord ij.2 (w (t ij.1.succ) - w (t ij.1.castSucc))

def planarGaussianArray {R : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → TimeBox R) :
    Measure (Fin n × Fin 2 → ℝ) :=
  Measure.pi (fun ij => ProbabilityTheory.gaussianReal 0
    ((t ij.1.succ).val - (t ij.1.castSucc).val))

def IsPlanarWiener (R : ℝ≥0) (W : ProbabilityMeasure (BoxPath R)) : Prop :=
  (∀ᵐ w ∂(W : Measure (BoxPath R)), ∀ t : TimeBox R, t.val = 0 → w t = 0) ∧
  ∀ (n : ℕ) (t : Fin (n + 1) → TimeBox R), Monotone t →
    (t 0).val = 0 →
    (W : Measure (BoxPath R)).map (planarIncrementArray t) = planarGaussianArray t

def WienerExistsUnique : Prop :=
  ∀ R : ℝ≥0, ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W

/-- Use the uniqueness witness to name the explicit finite-evaluation law. -/
def Wiener (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W) :
    ProbabilityMeasure (BoxPath R) := Classical.choose h.exists

def BrownianVersion : Prop :=
  ∃ B : JointPath → C(ℝ≥0, ℂ), Measurable B ∧
    (∀ᵐ w ∂root, ∀ t : ℝ≥0, B w t = RootedSDE.BRoot t w) ∧
    ∀ R : ℝ≥0,
      IsPlanarWiener R (rootProb.map (toBox R ∘ B)) ∧
      ∀ h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W,
        rootProb.map (toBox R ∘ B) = Wiener R h

theorem measurable_toBox (R : ℝ≥0) : Measurable (toBox R) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val

theorem measurable_spatialScale {R : ℝ≥0} (a : ℝ) : Measurable (spatialScale (R := R) a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.smul (ContinuousMap.measurable_eval t)

theorem measurable_tagScale (R T : ℝ≥0) : Measurable (tagScale R T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.smul (((ContinuousMap.measurable_eval (T * t.val)).fst).sub
      (ContinuousMap.measurable_eval 0).fst)

theorem compactMaps : CompactMaps :=
  ⟨measurable_toBox, fun _ => measurable_spatialScale, measurable_tagScale⟩

theorem measurable_planarIncrementArray {R : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → TimeBox R) :
    Measurable (planarIncrementArray t) :=
  measurable_pi_iff.mpr fun ij =>
    (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord ij.2).comp
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

private theorem rootedBrownian :
    RootedSDE.BrownianFamily root past (fun (_ : Unit) => RootedSDE.BRoot) := by
  have hroot : RootedSDE.root = root :=
    (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  simpa only [hroot] using T6Final.ginInf_E3.2.2.2.2.1

private theorem completedPast_mono {s t : ℝ≥0} (hst : s ≤ t) :
    completeAt root (past (X := TaggedCore.Lab) s) ≤ completeAt root (past t) := by
  intro C hC
  obtain ⟨D, hD, hCD⟩ := hC
  refine ⟨D, ?_, hCD⟩
  have hle : past (X := TaggedCore.Lab) s ≤ past t := by
    exact iSup_le fun i : Iic s =>
      le_iSup (fun j : Iic t => MeasurableSpace.comap
        (Ginibre.Dirichlet.DiffusionUniqueness.ev j.val) inferInstance)
        ⟨i.val, i.property.trans hst⟩
  exact hle D hD

private def increment (s t : ℝ≥0) (j : Fin 2) (w : JointPath) : ℝ :=
  coord j (RootedSDE.BRoot t w - RootedSDE.BRoot s w)

private theorem measurable_increment (s t : ℝ≥0) (j : Fin 2) :
    Measurable (increment s t j) :=
  (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp
    ((rootedBrownian.1 () t).1.sub (rootedBrownian.1 () s).1)

private theorem increment_rectangle {s t : ℝ≥0} (hst : s ≤ t) {C : Set JointPath}
    (hC : MeasurableSet[completeAt root (past (X := TaggedCore.Lab) s)] C)
    (S : Fin 2 → Set ℝ) (hS : ∀ j, MeasurableSet (S j)) :
    root ((⋂ j, increment s t j ⁻¹' S j) ∩ C) =
      root C * ∏ j, ProbabilityTheory.gaussianReal 0 (t - s) (S j) := by
  classical
  let A : Finset Unit := Finset.univ
  let a : A := ⟨(), Finset.mem_univ _⟩
  let : Unique A := ⟨⟨a⟩, fun j => Subsingleton.elim j a⟩
  let D : Set (A × Fin 2 → ℝ) := univ.pi fun j => S j.2
  let f (w : JointPath) (j : A × Fin 2) := increment s t j.2 w
  have hf : Measurable f := measurable_pi_iff.mpr fun j => measurable_increment s t j.2
  have hD : MeasurableSet D := MeasurableSet.pi countable_univ (fun j _ => hS j.2)
  have hmap : (root.restrict C).map f = root C • gaussianProduct (ι := A × Fin 2) (t - s) := by
    obtain ⟨D', hD', hCD'⟩ := hC
    rw [Measure.restrict_congr_set hCD', measure_congr hCD']
    exact rootedBrownian.2.2 A s t hst D' hD'
  have hpre : f ⁻¹' D = ⋂ j, increment s t j ⁻¹' S j := by
    ext w
    exact ⟨fun h => mem_iInter.mpr fun j => h (a,j) (mem_univ _),
      fun h j _ => mem_iInter.mp h j.2⟩
  have h := congrArg (fun m : Measure (A × Fin 2 → ℝ) => m D) hmap
  change (root.restrict C).map f D = _ at h
  rw [Measure.map_apply hf hD, Measure.restrict_apply (hf hD), hpre] at h
  simpa only [Measure.smul_apply, smul_eq_mul, gaussianProduct, D, Measure.pi_pi,
    Fintype.prod_prod_type, Fintype.prod_unique] using h

private theorem root_increment_array {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    root.map (fun w (ij : Fin n × Fin 2) => increment (t ij.1.castSucc) (t ij.1.succ) ij.2 w) =
      Measure.pi (fun ij : Fin n × Fin 2 =>
        ProbabilityTheory.gaussianReal 0 (t ij.1.succ - t ij.1.castSucc)) := by
  classical
  apply Eq.symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j => measurable_increment _ _ j.2)
    (MeasurableSet.pi countable_univ (fun j _ => hS j)), Fintype.prod_prod_type]
  let events (i : Fin n) := ⋂ j, increment (t i.castSucc) (t i.succ) j ⁻¹' S (i,j)
  have hpre : (fun w (ij : Fin n × Fin 2) =>
      increment (t ij.1.castSucc) (t ij.1.succ) ij.2 w) ⁻¹' univ.pi S =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), events i := by
    ext w
    simp [events, Prod.forall]
  rw [hpre]
  generalize (Finset.univ : Finset (Fin n)) = I
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert i J hJ ih =>
    have hC : MeasurableSet[completeAt root (past (X := TaggedCore.Lab) (t i.castSucc))]
        (⋂ j ∈ J, events j) := by
      apply J.measurableSet_biInter
      intro j hj
      have hstep : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (hJ j hj)
      have hs := (rootedBrownian.1 () (t j.castSucc)).2.mono
        (completedPast_mono (ht ((Fin.castSucc_le_succ j).trans hstep))) le_rfl
      have he := (rootedBrownian.1 () (t j.succ)).2.mono
        (completedPast_mono (ht hstep)) le_rfl
      exact MeasurableSet.iInter fun k =>
        ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord k).comp (he.sub hs)) (hS (j,k))
    rw [Finset.set_biInter_insert, Finset.prod_insert (fun hi => (hJ i hi).false)]
    change root ((⋂ k, increment (t i.castSucc) (t i.succ) k ⁻¹' S (i,k)) ∩
      (⋂ j ∈ J, events j)) = _
    rw [increment_rectangle (ht (Fin.castSucc_le_succ i)) hC _ (fun k => hS (i,k)), ih, mul_comm]

theorem exists_rootedContinuousBrownian :
    ∃ B : JointPath → C(ℝ≥0, ℂ), Measurable B ∧
      ∀ᵐ w ∂root, ∀ t : ℝ≥0, B w t = RootedSDE.BRoot t w := by
  classical
  let G := {w : JointPath | Continuous (fun t => RootedSDE.BRoot t w)}
  have hG : root Gᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (rootedBrownian.2.1.mono fun w hw hn => hn (hw ()).2)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hG
  let B (w : JointPath) : C(ℝ≥0, ℂ) :=
    if hw : w ∈ N then 0 else ⟨fun t => RootedSDE.BRoot t w, by
      by_contra hb
      exact hw (hN hb)⟩
  refine ⟨B, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · convert ((rootedBrownian.1 () t).1.indicator hNm.compl) using 1
    funext w
    by_cases hw : w ∈ N <;> simp [B, hw]
  · exact (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun w hw t => by simp [B, hw]

private theorem isPlanarWiener_map {B : JointPath → C(ℝ≥0, ℂ)}
    (hB : Measurable B) (hae : ∀ᵐ w ∂root, ∀ t : ℝ≥0, B w t = RootedSDE.BRoot t w)
    (R : ℝ≥0) : IsPlanarWiener R (rootProb.map (toBox R ∘ B)) := by
  have hm := (measurable_toBox R).comp hB
  unfold IsPlanarWiener
  rw [ProbabilityMeasure.toMeasure_map]
  constructor
  · let z : TimeBox R := ⟨0, zero_le, zero_le⟩
    have hz : ∀ᵐ w ∂root.map (toBox R ∘ B), w z = 0 := by
      apply (ae_map_iff (μ := root) hm.aemeasurable (p := fun w : BoxPath R => w z = 0) ?_).mpr
      · filter_upwards [hae, rootedBrownian.2.1] with w hw h0
        exact (hw 0).trans (h0 ()).1
      · exact (ContinuousMap.measurable_eval z) (measurableSet_singleton 0)
    exact hz.mono fun w hw t ht => (congrArg w (Subtype.ext ht)).trans hw
  · intro n t ht _
    rw [Measure.map_map (measurable_planarIncrementArray t) hm]
    have hmap : planarIncrementArray t ∘ (toBox R ∘ B) =ᵐ[root]
        fun w (ij : Fin n × Fin 2) => increment (t ij.1.castSucc).val (t ij.1.succ).val ij.2 w :=
      hae.mono fun w hw => funext fun ij => by simp [planarIncrementArray, toBox, hw, increment]
    change root.map (planarIncrementArray t ∘ (toBox R ∘ B)) = _
    rw [Measure.map_congr hmap]
    exact root_increment_array (fun i => (t i).val) fun _ _ hij => ht hij

/-- Decode the value at a grid point by summing increments from zero. -/
private def gridValue {n : ℕ} (i : Fin (n + 1)) (a : Fin n × Fin 2 → ℝ) : ℂ :=
  ∑ j ∈ Finset.range i.val,
    if h : j < n then Complex.equivRealProdCLM.symm (a (⟨j,h⟩,0), a (⟨j,h⟩,1)) else 0

private theorem measurable_gridValue {n : ℕ} (i : Fin (n + 1)) :
    Measurable (gridValue i) := by
  apply Finset.measurable_sum
  intro j hj
  have h : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
  simp only [dite_eq_left h]
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem gridValue_increment {R : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → TimeBox R)
    (w : BoxPath R) (i : Fin (n + 1)) :
    gridValue i (planarIncrementArray t w) = w (t i) - w (t 0) := by
  let v (j : ℕ) := w (t ⟨min n j, Nat.lt_succ_of_le (min_le_left _ _)⟩)
  calc
    _ = ∑ j ∈ Finset.range i.val, (v (j+1) - v j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
      rw [dite_eq_left hjn]
      change Complex.equivRealProdCLM.symm
        (planarIncrementArray t w (⟨j,hjn⟩,0), planarIncrementArray t w (⟨j,hjn⟩,1)) = _
      have hcast : (⟨j,hjn⟩ : Fin n).castSucc =
          (⟨min n j, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) := by
        apply Fin.ext
        exact (min_eq_right hjn.le).symm
      have hsucc : (⟨j,hjn⟩ : Fin n).succ =
          (⟨min n (j+1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) := by
        apply Fin.ext
        exact (min_eq_right (Nat.succ_le_of_lt hjn)).symm
      simp only [planarIncrementArray, hcast, hsucc]
      apply Complex.ext <;> simp [coord, Complex.equivRealProdCLM_symm_apply, v]
    _ = v i.val - v 0 := Finset.sum_range_sub v i.val
    _ = _ := by simp [v, min_eq_right (Nat.le_of_lt_succ i.isLt)]

private theorem finite_evaluations_eq {R : ℝ≥0} {W W' : ProbabilityMeasure (BoxPath R)}
    (hW : IsPlanarWiener R W) (hW' : IsPlanarWiener R W') (s : Finset (TimeBox R)) :
    (W : Measure (BoxPath R)).map (fun w (i : s) => w i.val) =
      (W' : Measure (BoxPath R)).map (fun w (i : s) => w i.val) := by
  classical
  let z : TimeBox R := ⟨0, zero_le, zero_le⟩
  let S := insert z s
  have hz : z ∈ S := Finset.mem_insert_self _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨z, hz⟩)
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let t : Fin (n+1) → TimeBox R := fun i => (e i).val
  have ht : Monotone t := fun _ _ h => e.monotone h
  have ht0 : (t 0).val = 0 := by
    have hle := ht (show (0 : Fin (n+1)) ≤ e.symm ⟨z, hz⟩ from Fin.zero_le _)
    change (t 0).val ≤ (e (e.symm ⟨z,hz⟩)).val.val at hle
    exact le_antisymm (by simpa only [OrderIso.apply_symm_apply] using hle) zero_le
  let k (i : s) : Fin (n+1) := e.symm ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  let reconstruct (a : Fin n × Fin 2 → ℝ) (i : s) := gridValue (k i) a
  have hm : Measurable reconstruct := measurable_pi_iff.mpr fun i => measurable_gridValue (k i)
  have hf (w : BoxPath R) (hw : w (t 0) = 0) :
      (fun i : s => w i.val) = reconstruct (planarIncrementArray t w) := by
    funext i
    change w i.val = gridValue (k i) (planarIncrementArray t w)
    rw [gridValue_increment, hw, sub_zero]
    simp [t, k]
  calc
    _ = (planarGaussianArray t).map reconstruct := by
      rw [← hW.2 n t ht ht0, Measure.map_map hm (measurable_planarIncrementArray t)]
      exact Measure.map_congr (hW.1.mono fun w hw => hf w (hw _ ht0))
    _ = _ := by
      rw [← hW'.2 n t ht ht0, Measure.map_map hm (measurable_planarIncrementArray t)]
      exact (Measure.map_congr (hW'.1.mono fun w hw => hf w (hw _ ht0))).symm

theorem isPlanarWiener_unique {R : ℝ≥0} {W W' : ProbabilityMeasure (BoxPath R)}
    (hW : IsPlanarWiener R W) (hW' : IsPlanarWiener R W') : W = W' := by
  let μ := (W : Measure (BoxPath R))
  let ν := (W' : Measure (BoxPath R))
  let ev (w : BoxPath R) (t : TimeBox R) := w t
  have hev : Measurable ev := measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have hμ : IsProbabilityMeasure (μ.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure (ν.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have heq : μ.map ev = ν.map ev := by
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : TimeBox R => ℂ))
      (fun _ => univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
      (iUnion_const (ι := ℕ) _) (fun _ => univ_mem_measurableCylinders _)
      (fun _ => measure_ne_top _ _) ?_
    intro U hU
    obtain ⟨s, D, hD, rfl⟩ := (mem_measurableCylinders _).mp hU
    rw [Measure.map_apply hev hD.cylinder, Measure.map_apply hev hD.cylinder]
    have hs : Measurable (fun (w : BoxPath R) (i : s) => w i.val) :=
      measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval i.val
    exact (Measure.map_apply hs hD).symm.trans
      ((congrArg (fun m => m D) (finite_evaluations_eq hW hW' s)).trans (Measure.map_apply hs hD))
  have hspace : (ContinuousMap.measurableSpace : MeasurableSpace (BoxPath R)) =
      MeasurableSpace.pi.comap ev := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, ev]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.pi.comap ev] A := by
    rw [← hspace]
    exact hA
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  exact (Measure.map_apply hev hD).symm.trans
    ((congrArg (fun m => m D) heq).trans (Measure.map_apply hev hD))

theorem brownianVersion : BrownianVersion := by
  obtain ⟨B, hB, hBae⟩ := exists_rootedContinuousBrownian
  refine ⟨B, hB, hBae, fun R => ?_⟩
  have hR := isPlanarWiener_map hB hBae R
  exact ⟨hR, fun h => isPlanarWiener_unique hR (Classical.choose_spec h.exists)⟩

theorem wienerExistsUnique : WienerExistsUnique := by
  obtain ⟨B, _, _, hB⟩ := brownianVersion
  intro R
  exact ⟨rootProb.map (toBox R ∘ B), (hB R).1, fun _ hW => isPlanarWiener_unique hW (hB R).1⟩

/-- The canonical compact planar Wiener probability, with variance rate one. -/
def compactWiener (R : ℝ≥0) : ProbabilityMeasure (BoxPath R) :=
  Wiener R (wienerExistsUnique R)

theorem isPlanarWiener_compactWiener (R : ℝ≥0) : IsPlanarWiener R (compactWiener R) :=
  Classical.choose_spec (wienerExistsUnique R).exists

end Ginibre.Fluct
