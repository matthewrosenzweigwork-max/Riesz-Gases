import Ginibre.Dyn.VarianceT3
import Ginibre.Static.DS0Node
import Ginibre.Witness.Basic

/-! The bounded witness for the same rooted displacement used by the
equilibrium-window transfer. -/

noncomputable section

namespace Ginibre.Dyn.BoundedWitnessGinibre

open MeasureTheory
open scoped NNReal RealInnerProductSpace
open Ginibre.Static
open GinibreWitness (phi)
open JointCovariance (JointPath)
open RootLaw (rootLaw)
open RelativeForm (relativeForm)
open VarianceT3 (E4Full T3)

private theorem counted_eq_rootLaw : SegmentLaw.root = rootLaw :=
  (RootedEndpoints.ginInf_rootLaw.2.1 0 1 (by norm_num)).1

/-- The counted unit-window root starts with zero displacement. -/
theorem ae_root_position_zero : ∀ᵐ w ∂rootLaw, (w 0).1 = 0 := by
  have he : Measurable (fun w : JointPath => (w 0).1) :=
    (ContinuousMap.measurable_eval 0).fst
  have hmap : rootLaw.map (fun w : JointPath => (w 0).1) = Measure.dirac 0 := by
    change rootLaw.map (Prod.fst ∘ (fun w : JointPath => w 0)) = _
    rw [← Measure.map_map measurable_fst (ContinuousMap.measurable_eval 0),
      RootLaw.rootLaw_initial MarkedIdentity.ginInf_marked_competitor, Measure.map_fst_prod]
    simp
  have h : ∀ᵐ x ∂rootLaw.map (fun w : JointPath => (w 0).1), x = 0 := by
    rw [hmap, ae_dirac_eq]
    simp
  exact (ae_map_iff he.aemeasurable (measurableSet_singleton _)).mp h

/-- The observable in the normalized endpoint second and fourth moments. -/
def Z (T : ℝ) (w : JointPath) : ℝ := ‖(w T.toNNReal).1‖^2 / T

private theorem ae_Z_eq_displacement (T : ℝ) :
    Z T =ᵐ[rootLaw] fun w => ‖SegmentLaw.disp 0 T.toNNReal w‖^2 / T :=
  ae_root_position_zero.mono fun w hw => by simp [Z, SegmentLaw.disp, hw]

private theorem sq_norm_disp (t : ℝ≥0) (w : JointPath) :
    ‖SegmentLaw.disp 0 t w‖^2 =
      (VarianceT3.proj 1 0 t w)^2 + (VarianceT3.proj Complex.I 0 t w)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [VarianceT3.proj, Complex.inner]
  ring

private theorem rooted_fourth_of_T3 (hT3 : T3) (t : ℝ≥0) :
    Integrable (fun w => ‖SegmentLaw.disp 0 t w‖^4) SegmentLaw.root ∧
      (∫ w, ‖SegmentLaw.disp 0 t w‖^4 ∂SegmentLaw.root) ≤ 12 * (t : ℝ)^2 := by
  have hx := hT3.2.1 1 norm_one 0 t zero_le
  have hy := hT3.2.1 Complex.I Complex.norm_I 0 t zero_le
  simp only [NNReal.coe_zero, sub_zero] at hx hy
  let bound : JointPath → ℝ := fun w =>
    2 * ((VarianceT3.proj 1 0 t w)^4 + (VarianceT3.proj Complex.I 0 t w)^4)
  have hbound : Integrable bound SegmentLaw.root := (hx.1.add hy.1).const_mul 2
  have hle (w : JointPath) : ‖SegmentLaw.disp 0 t w‖^4 ≤ bound w := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_norm_disp]
    dsimp only [bound]
    nlinarith only [sq_nonneg ((VarianceT3.proj 1 0 t w)^2 -
      (VarianceT3.proj Complex.I 0 t w)^2)]
  have hi : Integrable (fun w => ‖SegmentLaw.disp 0 t w‖^4) SegmentLaw.root :=
    hbound.mono' ((SegmentLaw.measurable_disp 0 t).norm.pow_const 4).aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hle w)
  refine ⟨hi, (integral_mono hi hbound hle).trans ?_⟩
  suffices (∫ w, bound w ∂SegmentLaw.root) =
      2 * ((∫ w, (VarianceT3.proj 1 0 t w)^4 ∂SegmentLaw.root) +
        (∫ w, (VarianceT3.proj Complex.I 0 t w)^4 ∂SegmentLaw.root)) by
    rw [this]
    linarith only [hx.2, hy.2]
  rw [show bound = _ from rfl, integral_const_mul, integral_add hx.1 hy.1]

/-- The exact hypotheses of the abstract bounded-witness inequality at
`Z = ‖X_T‖²/T` under the D4 probability, for each real `T > 0`. -/
theorem moments_of_E4 (hE4 : E4Full relativeForm) {T : ℝ} (hT : 0 < T) :
    Measurable (Z T) ∧ (∀ w, 0 ≤ Z T w) ∧ Integrable (Z T) rootLaw ∧
      Integrable (fun w => (Z T w)^2) rootLaw ∧
      2 * T1a.witness ≤ (∫ w, Z T w ∂rootLaw) ∧
      (∫ w, Z T w ∂rootLaw) ≤ 2 ∧
      (∫ w, (Z T w)^2 ∂rootLaw) ≤ 12 := by
  let t := T.toNNReal
  have ht : (t : ℝ) = T := Real.coe_toNNReal _ hT.le
  have hT3 := hE4.2
  have hx := (hT3.1 1 norm_one t).1
  have hy := (hT3.1 Complex.I Complex.norm_I t).1
  have hpair := hT3.2.2.1 t
  have hfour := rooted_fourth_of_T3 hT3 t
  have hDis : Integrable (fun w => ‖SegmentLaw.disp 0 t w‖^2) SegmentLaw.root := by
    simp_rw [sq_norm_disp]
    exact hx.add hy
  have hS : Integrable (fun w => ‖SegmentLaw.disp 0 t w‖^2 / T) rootLaw := by
    rw [← counted_eq_rootLaw]
    exact hDis.div_const _
  have hQ : Integrable (fun w => ‖SegmentLaw.disp 0 t w‖^4 / T^2) rootLaw := by
    rw [← counted_eq_rootLaw]
    exact hfour.1.div_const _
  have hEq := ae_Z_eq_displacement T
  have hEq₂ : (fun w => (Z T w)^2) =ᵐ[rootLaw] fun w => ‖SegmentLaw.disp 0 t w‖^4 / T^2 :=
    hEq.mono fun w hw => by
      change (Z T w)^2 = ‖SegmentLaw.disp 0 t w‖^4 / T^2
      rw [hw, div_pow]
      change (‖SegmentLaw.disp 0 t w‖^2)^2 / T^2 = _
      ring
  have hEZ : (∫ w, Z T w ∂rootLaw) = VarianceT3.planarVar t / T := by
    rw [integral_congr_ae hEq, integral_div, ← counted_eq_rootLaw, VarianceT3.planarVar]
  have hEZ₂ : (∫ w, (Z T w)^2 ∂rootLaw) =
      (∫ w, ‖SegmentLaw.disp 0 t w‖^4 ∂SegmentLaw.root) / T^2 := by
    rw [integral_congr_ae hEq₂, integral_div, ← counted_eq_rootLaw]
  refine ⟨((ContinuousMap.measurable_eval _).fst.norm.pow_const 2).div_const _,
    fun w => by unfold Z; positivity, hS.congr hEq.symm, hQ.congr hEq₂.symm, ?_, ?_, ?_⟩
  · rw [hEZ, le_div_iff₀ hT]
    have hd := DS0.staticDS0.2.2.2.1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hT.le).trans
      (by simpa only [ht] using hpair.2.2.1)
  · rw [hEZ, div_le_iff₀ hT]
    simpa only [ht] using hpair.2.2.2
  · rw [hEZ₂, div_le_iff₀ (sq_pos_of_pos hT)]
    simpa only [ht] using hfour.2



theorem ginInf_boundedWitness_of_E4 (hE4 : E4Full relativeForm) :
    ∀ T : ℝ, 0 < T →
      2 * T1a.witness^2 / 7 ≤
        ∫ w, phi ((Real.sqrt T)⁻¹ • (w T.toNNReal).1) ∂rootLaw := by
  intro T hT
  obtain ⟨hm, hnn, hi, hi₂, hlo, hup, hq⟩ := moments_of_E4 hE4 hT
  have h := GinibreWitness.witness_two_d0_sq_div_seven hm hnn hi hi₂
    DS0.staticDS0.1 hlo hup hq
  convert h using 1
  apply integral_congr_ae
  exact .of_forall fun w => GinibreWitness.phi_smul_inv_sqrt T hT (w T.toNNReal).1

end Ginibre.Dyn.BoundedWitnessGinibre
