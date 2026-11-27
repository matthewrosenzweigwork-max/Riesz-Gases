import Ginibre.Fluct.CompactWiener
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compact tightness and the weak convergence assembly for the rooted physical tag. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.Dyn
open Ginibre.Static

namespace Ginibre.Fluct

abbrev d := DS0.dCoef

def TightCompact : Prop :=
  ∀ R : ℝ≥0, IsTightMeasureSet
    (Set.range (fun T : ℝ≥0 => ((rootProb.map (tagScale R T)) : Measure (BoxPath R))))

def DyadicMoment : Prop :=
  ∀ (R T : ℝ≥0) (s t : TimeBox R),
    Integrable (fun w => ‖tagScale R T w t - tagScale R T w s‖ ^ 4) root ∧
    (∫ w, ‖tagScale R T w t - tagScale R T w s‖ ^ 4 ∂root) ≤
      12 * |(t.val : ℝ) - (s.val : ℝ)| ^ 2

def evalArray {R : ℝ≥0} {k : ℕ} (t : Fin k → TimeBox R) (w : BoxPath R) : Fin k → ℂ :=
  fun i => w (t i)

def RealScaleFDD : Prop :=
  ∀ (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
    (k : ℕ) (t : Fin k → TimeBox R),
      Tendsto (fun T : ℝ≥0 => rootProb.map (evalArray t ∘ tagScale R T)) atTop
        (𝓝 (((Wiener R h).map (spatialScale (Real.sqrt d))).map (evalArray t)))

def CompactPath : Prop :=
  CompactMaps ∧
  ∀ R : ℝ≥0, ∃ h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W,
    Tendsto (fun T : ℝ≥0 => rootProb.map (tagScale R T)) atTop
      (𝓝 ((Wiener R h).map (spatialScale (R := R) (Real.sqrt d))))

def WeakAssembly : Prop :=
  WienerExistsUnique → CompactMaps → TightCompact → RealScaleFDD → CompactPath

private theorem planar_fourth (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun w => ‖SegmentLaw.disp s t w‖ ^ 4) root ∧
    (∫ w, ‖SegmentLaw.disp s t w‖ ^ 4 ∂root) ≤ 12 * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have hm := T6Final.ginInf_E4Full.2.2.1
  have hr := hm 1 (by simp) s t hst
  have hi := hm Complex.I (by simp) s t hst
  have hroot : SegmentLaw.root = root :=
    (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  rw [hroot] at hr hi
  have hre : VarianceT3.proj 1 s t = fun w => (SegmentLaw.disp s t w).re := by
    funext w
    simp [VarianceT3.proj, Complex.inner]
  have him : VarianceT3.proj Complex.I s t = fun w => (SegmentLaw.disp s t w).im := by
    funext w
    simp [VarianceT3.proj, Complex.inner]
  simp only [hre] at hr
  simp only [him] at hi
  let g := fun w => 2 * ((SegmentLaw.disp s t w).re ^ 4 + (SegmentLaw.disp s t w).im ^ 4)
  have hg : Integrable g root := (hr.1.add hi.1).const_mul 2
  have hpoint w : ‖SegmentLaw.disp s t w‖ ^ 4 ≤ g w := by
    let z := SegmentLaw.disp s t w
    change ‖z‖ ^ 4 ≤ 2 * (z.re ^ 4 + z.im ^ 4)
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, pow_two]
    calc
      ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2)^2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz]
      _ ≤ _ := by nlinarith [sq_nonneg (z.re ^ 2 - z.im ^ 2)]
  have hmeas : Measurable (fun w => ‖SegmentLaw.disp s t w‖ ^ 4) :=
    (SegmentLaw.measurable_disp s t).norm.pow_const _
  have hf : Integrable (fun w => ‖SegmentLaw.disp s t w‖ ^ 4) root :=
    hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpoint w)
  refine ⟨hf, (integral_mono hf hg hpoint).trans ?_⟩
  dsimp only [g]
  rw [integral_const_mul, integral_add hr.1 hi.1]
  linarith [hr.2, hi.2]

/-- The closed directional fourth moments control both coordinates after rescaling. -/
theorem dyadicMoment : DyadicMoment := by
  intro R T s t
  suffices aux : ∀ s t : TimeBox R, s.val ≤ t.val →
      Integrable (fun w => ‖tagScale R T w t - tagScale R T w s‖ ^ 4) root ∧
      (∫ w, ‖tagScale R T w t - tagScale R T w s‖ ^ 4 ∂root) ≤
        12 * |(t.val : ℝ) - (s.val : ℝ)| ^ 2 by
    rcases le_total s.val t.val with h | h
    · exact aux s t h
    · simpa only [norm_sub_rev (tagScale R T _ s) (tagScale R T _ t),
        abs_sub_comm (s.val : ℝ) (t.val : ℝ)] using aux t s h
  intro s t hst
  by_cases hT : T = 0
  · subst T
    simp [tagScale, sq_nonneg]
  have hTreal : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  have hmul : T * s.val ≤ T * t.val := by gcongr
  have h := planar_fourth (T * s.val) (T * t.val) hmul
  let a := (Real.sqrt (T : ℝ))⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hpow : a ^ 4 * (T : ℝ)^2 = 1 := by
    dsimp [a]
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hTreal.le]
    exact inv_mul_cancel₀ (pow_ne_zero _ hTreal.ne')
  have heq (w : JointCovariance.JointPath) :
      ‖tagScale R T w t - tagScale R T w s‖ ^ 4 =
        a ^ 4 * ‖SegmentLaw.disp (T * s.val) (T * t.val) w‖ ^ 4 := by
    change ‖a • (X (T*t.val) w - X 0 w) - a • (X (T*s.val) w - X 0 w)‖ ^ 4 = _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha, mul_pow]
    rfl
  simp_rw [heq]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  calc
    _ ≤ a^4 * (12 * (((T*t.val : ℝ≥0) : ℝ) - ((T*s.val : ℝ≥0) : ℝ))^2) :=
      mul_le_mul_of_nonneg_left h.2 (pow_nonneg ha 4)
    _ = _ := by
      simp only [NNReal.coe_mul]
      rw [← mul_sub, mul_pow]
      calc
        _ = (a^4 * (T : ℝ)^2) * (12 * ((t.val : ℝ) - (s.val : ℝ))^2) := by ring
        _ = _ := by rw [hpow, one_mul]

private theorem continuous_evalArray {R : ℝ≥0} {k : ℕ} (t : Fin k → TimeBox R) :
    Continuous (evalArray t) :=
  continuous_pi fun i => continuous_eval_const (t i)

private theorem eq_of_evalArray_maps {R : ℝ≥0} {μ ν : ProbabilityMeasure (BoxPath R)}
    (h : ∀ (k : ℕ) (t : Fin k → TimeBox R), μ.map (evalArray t) = ν.map (evalArray t)) :
    μ = ν := by
  classical
  let ev (w : BoxPath R) (t : TimeBox R) := w t
  have hev : Measurable ev := measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have hμ : IsProbabilityMeasure ((μ : Measure (BoxPath R)).map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have heq : (μ : Measure (BoxPath R)).map ev = (ν : Measure (BoxPath R)).map ev := by
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : TimeBox R => ℂ))
      (fun _ => univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
      (iUnion_const (ι := ℕ) _) (fun _ => univ_mem_measurableCylinders _)
      (fun _ => measure_ne_top _ _) ?_
    intro U hU
    obtain ⟨s, D, hD, rfl⟩ := (mem_measurableCylinders _).mp hU
    rw [Measure.map_apply hev hD.cylinder, Measure.map_apply hev hD.cylinder]
    let e := (Fintype.equivFin s).symm
    let t : Fin (Fintype.card ↥s) → TimeBox R := fun i => (e i).val
    let f (x : Fin (Fintype.card ↥s) → ℂ) (i : s) := x (e.symm i)
    have hf : Measurable f := measurable_pi_iff.mpr (fun i => measurable_pi_apply (e.symm i))
    have hcomp : f ∘ evalArray t = fun (w : BoxPath R) (i : s) => w i.val := by
      ext w i
      simp [f, t, evalArray]
    have hs : Measurable (fun (w : BoxPath R) (i : s) => w i.val) :=
      measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval i.val
    have hfin := congrArg (fun p : ProbabilityMeasure (Fin (Fintype.card ↥s) → ℂ) =>
      (p : Measure (Fin (Fintype.card ↥s) → ℂ))) (h _ t)
    simp only [ProbabilityMeasure.toMeasure_map] at hfin
    have hs' := congrArg (Measure.map f) hfin
    rw [Measure.map_map hf (continuous_evalArray t).measurable,
      Measure.map_map hf (continuous_evalArray t).measurable, hcomp] at hs'
    exact (Measure.map_apply hs hD).symm.trans
      ((congrArg (fun m => m D) hs').trans (Measure.map_apply hs hD))
  have hspace : (ContinuousMap.measurableSpace : MeasurableSpace (BoxPath R)) =
      MeasurableSpace.pi.comap ev := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, ev]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.pi.comap ev] A := by rwa [← hspace]
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  exact (Measure.map_apply hev hD).symm.trans
    ((congrArg (fun m => m D) heq).trans (Measure.map_apply hev hD))

/-- A tight family on the uniform path space converges when every finite evaluation
pushforward converges to that of a common limit. The index filter is arbitrary. -/
theorem tendsto_of_tight_of_evalArray {R : ℝ≥0} {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (BoxPath R)} {ν : ProbabilityMeasure (BoxPath R)}
    (ht : IsTightMeasureSet (Set.range (fun i => (μ i : Measure (BoxPath R)))))
    (hf : ∀ (k : ℕ) (t : Fin k → TimeBox R),
      Tendsto (fun i => (μ i).map (evalArray t)) l (𝓝 (ν.map (evalArray t)))) :
    Tendsto μ l (𝓝 ν) := by
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by
      have hset : {((p : ProbabilityMeasure (BoxPath R)) : Measure (BoxPath R)) |
          p ∈ Set.range μ} = Set.range (fun i => (μ i : Measure (BoxPath R))) := by
        ext p
        simp
      exact hset ▸ ht)
  obtain ⟨ν', -, hν' : Tendsto _ _ _⟩ :=
    hc.ultrafilter_le_nhds (U.map μ)
      ((by simp : (U.map μ : Filter (ProbabilityMeasure (BoxPath R))) ≤ 𝓟 (Set.range μ)).trans
        (monotone_principal subset_closure))
  have hn : ν' = ν := eq_of_evalArray_maps fun k t =>
    tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_map (continuous_evalArray t)).continuousAt.tendsto.comp hν')
      ((hf k t).mono_left hU)
  simpa only [hn] using hν'

/-- The contract's real-time finite-dimensional convergence implies compact-path convergence
using the compact Wiener witness and tightness. -/
theorem weakAssembly : WeakAssembly := by
  intro hw hm ht hf
  refine ⟨hm, fun R => ⟨hw R, tendsto_of_tight_of_evalArray (ht R) ?_⟩⟩
  intro k t
  convert hf R (hw R) k t using 2 with T
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (continuous_evalArray t).measurable (hm.2.2 R T)


/-- The dyadic grids on the given interval, clamped at the right endpoint. -/
private def mesh (R : ℝ≥0) (n k : ℕ) : TimeBox R :=
  ⟨min R (R * (k : ℝ≥0) / (2 : ℝ≥0)^n), zero_le, min_le_left _ _⟩

private theorem mesh_val (R : ℝ≥0) {n k : ℕ} (hk : k ≤ 2^n) :
    ((mesh R n k).val : ℝ) = (R : ℝ) * k / (2 : ℝ)^n := by
  have hc : (k : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast hk
  have hle : (R : ℝ) * k / (2 : ℝ)^n ≤ R := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hc (show 0 ≤ (R : ℝ) by positivity)
  simpa [mesh] using min_eq_right hle

private theorem mesh_double (R : ℝ≥0) {n k : ℕ} (hk : k ≤ 2^n) :
    mesh R (n+1) (2*k) = mesh R n k := by
  have hk' : 2*k ≤ 2^(n+1) := by rw [pow_succ]; omega
  apply Subtype.ext
  apply NNReal.eq
  rw [mesh_val R hk', mesh_val R hk, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

private theorem mesh_dist (R : ℝ≥0) {n k : ℕ} (hk : k < 2^n) :
    dist (mesh R n (k+1)) (mesh R n k) = (R : ℝ) / 2^n := by
  change |((mesh R n (k+1)).val : ℝ) - ((mesh R n k).val : ℝ)| = _
  rw [mesh_val R (Nat.succ_le_of_lt hk), mesh_val R hk.le, Nat.cast_succ, ← sub_div]
  have he : (R : ℝ) * (↑k + 1) - R * ↑k = R := by ring
  rw [he, abs_of_nonneg (by positivity)]

private def scaledTime {R : ℝ≥0} (t : TimeBox R) (n : ℕ) : ℝ :=
  (t.val : ℝ) / (R : ℝ) * 2^n

private def meshIndex {R : ℝ≥0} (t : TimeBox R) (n : ℕ) : ℕ :=
  ⌊scaledTime t n⌋₊

private theorem scaledTime_nonneg {R : ℝ≥0} (t : TimeBox R) (n : ℕ) :
    0 ≤ scaledTime t n := by
  unfold scaledTime
  positivity

private theorem meshIndex_le {R : ℝ≥0} (hR : 0 < R) (t : TimeBox R) (n : ℕ) :
    meshIndex t n ≤ 2^n := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have ht : (t.val : ℝ) / R ≤ 1 := (div_le_one hR').2 (by exact_mod_cast t.property.2)
  apply Nat.floor_le_of_le
  push_cast
  simpa only [scaledTime, one_mul] using mul_le_mul_of_nonneg_right ht (show 0 ≤ (2 : ℝ)^n by positivity)

private theorem meshIndex_step {R : ℝ≥0} (t : TimeBox R) (n : ℕ) :
    2 * meshIndex t n ≤ meshIndex t (n+1) ∧ meshIndex t (n+1) ≤ 2 * meshIndex t n + 1 := by
  have hx : scaledTime t (n+1) = 2 * scaledTime t n := by unfold scaledTime; rw [pow_succ]; ring
  have hl := Nat.floor_le (scaledTime_nonneg t n)
  have hu := Nat.lt_floor_add_one (scaledTime t n)
  change ((meshIndex t n : ℕ) : ℝ) ≤ scaledTime t n at hl
  change scaledTime t n < (meshIndex t n : ℝ) + 1 at hu
  constructor
  · change (2 * meshIndex t n : ℕ) ≤ ⌊scaledTime t (n+1)⌋₊
    rw [Nat.le_floor_iff (scaledTime_nonneg t (n+1)), hx]
    push_cast
    linarith
  · have h : ((meshIndex t (n+1) : ℕ) : ℝ) < ((2 * meshIndex t n + 2 : ℕ) : ℝ) := by
      have h' := Nat.floor_le (scaledTime_nonneg t (n+1))
      change ((meshIndex t (n+1) : ℕ) : ℝ) ≤ scaledTime t (n+1) at h'
      rw [hx] at h'
      push_cast
      linarith
    have h' : meshIndex t (n+1) < 2*meshIndex t n + 2 := by exact_mod_cast h
    omega

private theorem meshIndex_dist {R : ℝ≥0} (hR : 0 < R) (t : TimeBox R) (n : ℕ) :
    dist (mesh R n (meshIndex t n)) t ≤ (R : ℝ) / 2^n := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hn : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have ha : (t.val : ℝ) = (R : ℝ) * scaledTime t n / (2 : ℝ)^n := by
    unfold scaledTime
    field_simp
  have hl : (meshIndex t n : ℝ) ≤ scaledTime t n := Nat.floor_le (scaledTime_nonneg t n)
  have hu : scaledTime t n < (meshIndex t n : ℝ) + 1 := Nat.lt_floor_add_one _
  change |((mesh R n (meshIndex t n)).val : ℝ) - (t.val : ℝ)| ≤ _
  rw [mesh_val R (meshIndex_le hR t n), ha, ← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [← mul_sub, abs_mul, abs_of_pos hR', abs_of_nonpos (sub_nonpos.mpr hl)]
  nlinarith [mul_le_mul_of_nonneg_left (show -(↑(meshIndex t n) - scaledTime t n) ≤ 1 by linarith) hR'.le]

private theorem meshIndex_close {R : ℝ≥0} (hR : 0 < R) {s t : TimeBox R}
    (hst : s.val ≤ t.val) {n : ℕ} (hδ : dist s t < (R : ℝ) / 2^n) :
    meshIndex s n ≤ meshIndex t n ∧ meshIndex t n ≤ meshIndex s n + 1 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hst' : (s.val : ℝ) ≤ t.val := by exact_mod_cast hst
  have hmon : scaledTime s n ≤ scaledTime t n := by
    unfold scaledTime
    gcongr
  refine ⟨Nat.floor_mono hmon, ?_⟩
  have hdist : (t.val : ℝ) - s.val < (R : ℝ) / 2^n := by
    change |(s.val : ℝ) - t.val| < _ at hδ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst')] at hδ
    exact hδ
  have hdelta : scaledTime t n - scaledTime s n < 1 := by
    unfold scaledTime
    rw [← sub_mul, ← sub_div]
    apply (lt_div_iff₀ hp).1
    apply (div_lt_iff₀ hR').2
    convert hdist using 1
    ring
  have hu : scaledTime s n < (meshIndex s n : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : (meshIndex t n : ℝ) ≤ scaledTime t n := Nat.floor_le (scaledTime_nonneg t n)
  have hc : (meshIndex t n : ℝ) < ((meshIndex s n + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hc' : meshIndex t n < meshIndex s n + 2 := by exact_mod_cast hc
  omega


/-- Edge thresholds decay geometrically. This ratio makes the fourth-moment union bound summable. -/
private def shrink : ℝ := 9/10

private theorem shrink_pos : 0 < shrink := by norm_num [shrink]
private theorem shrink_lt_one : shrink < 1 := by norm_num [shrink]

private def meshTail (C : ℝ) (n : ℕ) : ℝ := C * shrink^n * 9

private theorem meshTail_step (C : ℝ) (n : ℕ) :
    C * shrink^(n+1) + meshTail C (n+1) = meshTail C n := by
  unfold meshTail
  rw [pow_succ]
  unfold shrink
  ring

private def meshGood (R : ℝ≥0) (C : ℝ) : Set (BoxPath R) :=
  {w | w (mesh R 0 0) = 0 ∧
    ∀ n k : ℕ, k < 2^n → dist (w (mesh R n (k+1))) (w (mesh R n k)) ≤ C * shrink^n}

private theorem meshGood_closed (R : ℝ≥0) (C : ℝ) : IsClosed (meshGood R C) := by
  refine (isClosed_eq (continuous_eval_const _) continuous_const).inter ?_
  let edge (n k : ℕ) : Set (BoxPath R) :=
    {w | dist (w (mesh R n (k+1))) (w (mesh R n k)) ≤ C * shrink^n}
  have he : {w : BoxPath R | ∀ n k : ℕ, k < 2^n → w ∈ edge n k} =
      ⋂ n, ⋂ k, ⋂ (_ : k < 2^n), edge n k := by
    ext w
    simp
  change IsClosed {w : BoxPath R | ∀ n k : ℕ, k < 2^n → w ∈ edge n k}
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const _).dist (continuous_eval_const _)) continuous_const

private theorem approx_tendsto {R : ℝ≥0} (hR : 0 < R) (t : TimeBox R) :
    Tendsto (fun n : ℕ => mesh R n (meshIndex t n)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (meshIndex_dist hR t) ?_
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := (R : ℝ))).mul h

private theorem meshApprox_le {R : ℝ≥0} (hR : 0 < R) {C : ℝ} (hC : 0 ≤ C)
    {w : BoxPath R} (hw : w ∈ meshGood R C) (t : TimeBox R) (n : ℕ) :
    dist (w t) (w (mesh R n (meshIndex t n))) ≤ meshTail C n := by
  let f (m : ℕ) := w (mesh R m (meshIndex t m))
  have hstep (m : ℕ) : dist (f (m+1)) (f m) ≤ C * shrink^(m+1) := by
    have hm := meshIndex_le hR t m
    have hp := meshIndex_step t m
    have hb := mesh_double R hm
    dsimp only [f]
    rw [← hb]
    rcases (show meshIndex t (m+1) = 2*meshIndex t m ∨
        meshIndex t (m+1) = 2*meshIndex t m + 1 by omega) with h | h
    · rw [h, dist_self]
      exact mul_nonneg hC (pow_nonneg shrink_pos.le _)
    · rw [h]
      exact hw.2 (m+1) (2*meshIndex t m)
        (by have hh := meshIndex_le hR t (m+1); omega)
  have hbound (m : ℕ) (hnm : n ≤ m) :
      dist (f m) (f n) + meshTail C m ≤ meshTail C n := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hd := dist_triangle (f (m+1)) (f m) (f n)
      linarith [hstep m, meshTail_step C m]
  have ht : Tendsto (fun m => dist (f m) (f n)) atTop (𝓝 (dist (w t) (f n))) :=
    (w.continuous.continuousAt.tendsto.comp (approx_tendsto hR t)).dist tendsto_const_nhds
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  have hnonneg : 0 ≤ meshTail C m := by
    exact mul_nonneg (mul_nonneg hC (pow_nonneg shrink_pos.le _)) (by norm_num)
  linarith [hbound m hm]

private theorem meshModulus_le {R : ℝ≥0} (hR : 0 < R) {C : ℝ} (hC : 0 ≤ C)
    {w : BoxPath R} (hw : w ∈ meshGood R C) (n : ℕ)
    {s t : TimeBox R} (hclose : dist s t < (R : ℝ) / 2^n) :
    dist (w s) (w t) ≤ 2 * meshTail C n + C * shrink^n := by
  suffices aux : ∀ {s t : TimeBox R}, s.val ≤ t.val →
      dist s t < (R : ℝ) / 2^n →
      dist (w s) (w t) ≤ 2 * meshTail C n + C * shrink^n by
    rcases le_total s.val t.val with hs | hs
    · exact aux hs hclose
    · rw [dist_comm]
      exact aux hs (by rwa [dist_comm])
  intro s t hs hcl
  have hindex := meshIndex_close hR hs hcl
  let x := w (mesh R n (meshIndex s n))
  let y := w (mesh R n (meshIndex t n))
  have hxy : dist x y ≤ C * shrink^n := by
    rw [dist_comm]
    dsimp only [x, y]
    rcases (show meshIndex t n = meshIndex s n ∨
        meshIndex t n = meshIndex s n + 1 by omega) with h | h
    · rw [h, dist_self]
      exact mul_nonneg hC (pow_nonneg shrink_pos.le _)
    · rw [h]
      exact hw.2 n (meshIndex s n) (by have hh := meshIndex_le hR t n; omega)
  have htriangle := dist_triangle4 (w s) x y (w t)
  have h1 : dist (w s) x ≤ meshTail C n := meshApprox_le hR hC hw s n
  have h2 : dist y (w t) ≤ meshTail C n := by rw [dist_comm]; exact meshApprox_le hR hC hw t n
  linarith

private theorem meshRange_le {R : ℝ≥0} (hR : 0 < R) {C : ℝ} (hC : 0 ≤ C)
    {w : BoxPath R} (hw : w ∈ meshGood R C) (t : TimeBox R) :
    dist (w t) 0 ≤ meshTail C 0 + C := by
  have h := meshIndex_le hR t 0
  simp only [pow_zero] at h
  have hb := meshApprox_le hR hC hw t 0
  rcases (show meshIndex t 0 = 0 ∨ meshIndex t 0 = 1 by omega) with ht | ht
  · rw [ht, hw.1] at hb
    linarith
  · rw [ht] at hb
    have h1 := hw.2 0 0 (by decide)
    simp only [zero_add, pow_zero, mul_one, hw.1] at h1
    exact (dist_triangle _ (w (mesh R 0 1)) _).trans (add_le_add hb h1)

private theorem meshGood_compact {R : ℝ≥0} (hR : 0 < R) {C : ℝ} (hC : 0 ≤ C) :
    IsCompact (meshGood R C) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (TimeBox R) ℂ
  let S := e '' meshGood R C
  have hS : IsClosed S := e.toHomeomorph.isClosedMap _ (meshGood_closed R C)
  have heq : Equicontinuous ((↑) : S → TimeBox R → ℂ) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hl : Tendsto (fun n : ℕ => 2 * meshTail C n + C * shrink^n) atTop (𝓝 0) := by
      have hz := tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt_one
      simpa only [meshTail, mul_zero, zero_mul, zero_add] using
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hz).mul tendsto_const_nhds)).add
          (tendsto_const_nhds.mul hz)
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    refine ⟨(R : ℝ)/2^n, div_pos (by exact_mod_cast hR) (by positivity), ?_⟩
    intro t hst w
    obtain ⟨v, hv, hvw⟩ := w.property
    rw [← hvw]
    exact (meshModulus_le hR hC hv n (by rwa [dist_comm])).trans_lt hn
  have hc : IsCompact S :=
    BoundedContinuousFunction.arzela_ascoli₂ _ (isCompact_closedBall (0 : ℂ) _)
      S hS (fun f t hf => by
        obtain ⟨w, hw, rfl⟩ := hf
        exact meshRange_le hR hC hw t) heq
  have he : e.symm '' S = meshGood R C := by
    change e.symm '' (e '' meshGood R C) = meshGood R C
    rw [image_image]
    simp
  rw [← he]
  exact hc.image e.symm.isometry.continuous


private def failureRatio : ℝ := (2 * shrink^4)⁻¹

private theorem failureRatio_pos : 0 < failureRatio := by norm_num [failureRatio, shrink]
private theorem failureRatio_lt_one : failureRatio < 1 := by norm_num [failureRatio, shrink]

private def badEdge (R T : ℝ≥0) (C : ℝ) (n : ℕ) (k : Fin (2^n)) :
    Set JointCovariance.JointPath :=
  {w | C * shrink^n <
    dist (tagScale R T w (mesh R n (k.val+1))) (tagScale R T w (mesh R n k.val))}

private theorem badEdge_le (R T : ℝ≥0) {C : ℝ} (hC : 0 < C) (n : ℕ) (k : Fin (2^n)) :
    root (badEdge R T C n k) ≤
      ENNReal.ofReal (12 * ((R : ℝ) / 2^n)^2 / (C * shrink^n)^4) := by
  let s := mesh R n k.val
  let t := mesh R n (k.val+1)
  let Z := fun w => ‖tagScale R T w t - tagScale R T w s‖ ^ 4
  let a := (C * shrink^n)^4
  have ha : 0 < a := pow_pos (mul_pos hC (pow_pos shrink_pos _)) _
  have hZ : Measurable Z :=
    (((ContinuousMap.measurable_eval t).comp (measurable_tagScale R T)).sub
      ((ContinuousMap.measurable_eval s).comp (measurable_tagScale R T))).norm.pow_const _
  have hm := dyadicMoment R T s t
  have hsub : badEdge R T C n k ⊆ {w | ENNReal.ofReal a ≤ ENNReal.ofReal (Z w)} := by
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (mul_nonneg hC.le (pow_nonneg shrink_pos.le _))
    change C * shrink^n < dist (tagScale R T w t) (tagScale R T w s) at hw
    rw [dist_eq_norm] at hw
    exact hw.le
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (hZ.ennreal_ofReal.aemeasurable)
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hm.1 (ae_of_all _ fun w => pow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_div_of_pos ha]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ ha.le
  have hd := mesh_dist R (n := n) k.isLt
  rw [show |(t.val : ℝ) - (s.val : ℝ)| = (R : ℝ) / 2^n from hd] at hm
  exact hm.2

private theorem levelBound (R T : ℝ≥0) {C : ℝ} (hC : 0 < C) (n : ℕ) :
    root (⋃ k : Fin (2^n), badEdge R T C n k) ≤
      ENNReal.ofReal (12 * (R : ℝ)^2 / C^4 * failureRatio^n) := by
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum (badEdge_le R T hC n)).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  have hpow : (shrink^4)^n = (shrink^n)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  push_cast
  simp only [failureRatio, inv_pow, mul_pow, div_pow, hpow]
  field_simp [hC.ne', shrink_pos.ne']

private theorem meshGood_compl_le (R T : ℝ≥0) {C : ℝ} (hC : 0 < C) :
    ((rootProb.map (tagScale R T) : ProbabilityMeasure (BoxPath R)) : Measure (BoxPath R))
        (meshGood R C)ᶜ ≤
      ENNReal.ofReal (12 * (R : ℝ)^2 / C^4 / (1 - failureRatio)) := by
  rw [ProbabilityMeasure.map_apply' _ (measurable_tagScale R T).aemeasurable
    (meshGood_closed R C).measurableSet.compl]
  have hsubset : tagScale R T ⁻¹' (meshGood R C)ᶜ ⊆
      ⋃ (n : ℕ) (k : Fin (2^n)), badEdge R T C n k := by
    intro w hw
    by_contra hc
    apply hw
    refine ⟨?_, ?_⟩
    · simp [mesh, tagScale]
    · intro n k hk
      apply le_of_not_gt
      intro hbad
      apply hc
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨k,hk⟩, hbad⟩⟩
  refine (measure_mono hsubset).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum (levelBound R T hC)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) (pow_nonneg failureRatio_pos.le n))
      ((summable_geometric_of_lt_one failureRatio_pos.le failureRatio_lt_one).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one failureRatio_pos.le failureRatio_lt_one,
    ← div_eq_mul_inv]

/-- The full real-scale family is uniformly tight on every compact time interval. -/
theorem tightCompact : TightCompact := by
  intro R
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hR : 0 < R
  · let e := (min ε 1).toReal
    have hmin : 0 < min ε 1 := lt_min hε (by norm_num)
    have hminTop : min ε 1 ≠ ⊤ := ne_of_lt ((min_le_right ε 1).trans_lt (by simp))
    have he : 0 < e := ENNReal.toReal_pos hmin.ne' hminTop
    let B := 12 * (R : ℝ)^2 / (1 - failureRatio)
    let C := max 1 (B/e)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hCp : 0 < C := zero_lt_one.trans_le hC1
    have hBC : B/e ≤ C := le_max_right _ _
    have hBC' : B ≤ C*e := (div_le_iff₀ he).1 hBC
    have hCpow : C ≤ C^4 := by
      simpa using (pow_le_pow_right₀ hC1 (show 1 ≤ (4 : ℕ) by decide))
    have ht : B / C^4 ≤ e := (div_le_iff₀ (pow_pos hCp _)).2 (by
      calc
        B ≤ C * e := hBC'
        _ ≤ C^4 * e := mul_le_mul_of_nonneg_right hCpow he.le
        _ = e * C^4 := mul_comm _ _)
    refine ⟨meshGood R C, meshGood_compact hR hCp.le, ?_⟩
    rintro _ ⟨T, rfl⟩
    refine (meshGood_compl_le R T hCp).trans ?_
    have heq : 12 * (R : ℝ)^2 / C^4 / (1 - failureRatio) = B / C^4 := by
      simp only [B]
      rw [div_div, div_div, mul_comm (C^4)]
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal ht).trans
      ((ENNReal.ofReal_toReal hminTop).trans_le (min_le_left _ _))
  · have hzero : R = 0 := le_antisymm (not_lt.mp hR) zero_le
    subst R
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rintro _ ⟨T, rfl⟩
    rw [ProbabilityMeasure.map_apply' _ (measurable_tagScale 0 T).aemeasurable
      isClosed_singleton.measurableSet.compl]
    have hconst (w : JointCovariance.JointPath) : tagScale 0 T w = 0 := by
      ext t
      have ht : t.val = 0 := le_antisymm t.property.2 zero_le
      simp [tagScale, ht]
    have hpre : tagScale 0 T ⁻¹' ({0} : Set (BoxPath 0)) = univ := by
      ext w
      simp [hconst w]
    rw [preimage_compl, hpre]
    simp

/-- Assembly at the integrated Wiener law, with the physical FDD convergence as input. -/
theorem compactPath_of_realScaleFDD (h : RealScaleFDD) : CompactPath :=
  weakAssembly wienerExistsUnique compactMaps tightCompact h

end Ginibre.Fluct
