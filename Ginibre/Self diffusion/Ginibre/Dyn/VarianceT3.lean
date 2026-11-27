import Ginibre.Dyn.PalmVarianceCoefficient
import Ginibre.Dyn.RootedEndpoints

/-! The full rooted variance statement from the frozen E4 endpoint.
The ordinary matrix is pinned by DS0 and the off-diagonal limit uses polarization
of the physical second moments. -/

noncomputable section

namespace Ginibre.Dyn.VarianceT3

open Filter Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.BoundedResolventSpectrum (HalfGraph)
open Ginibre.Static
open JointCovariance (JointPath)
open RelativeForm (V relativeForm)
open PalmVarianceCoefficient (dDir varianceMat)
open SegmentLaw (root disp)

-- These observables and contracts implement DE345-SPEC/Contracts.lean ll.55–56,
-- 95–121, 144–170 and 172–189. The previously integrated definitions above
-- agree definitionally with the respective definitions in that contract.

def coord (j : Fin 2) (z : ℂ) : ℝ :=
  if j = 0 then z.re else z.im

def proj (e : ℂ) (s t : ℝ≥0) (w : JointPath) : ℝ :=
  inner ℝ e (disp s t w)

abbrev Acoord := RootedReversal.Acoord

def v (e : ℂ) (t : ℝ≥0) : ℝ := ∫ w, (proj e 0 t w)^2 ∂root
def planarVar (t : ℝ≥0) : ℝ := ∫ w, ‖disp 0 t w‖^2 ∂root

def covMatrix (t : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ w,
    (coord i (disp 0 t w) - ∫ z, coord i (disp 0 t z) ∂root) *
    (coord j (disp 0 t w) - ∫ z, coord j (disp 0 t z) ∂root) ∂root

def Fkernel (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 : ℝ), 1 - Real.exp (-u*x)

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

def VarianceData (F : ClosedForm V D) (K : V →ₗ.[ℝ] V)
    (ζ : ℂ →ₗ[ℝ] V) (σ : ℂ → Measure ℝ) : Prop :=
    HalfGraph F K ∧
    (∀ e : ℂ, ∃ h : ζ e ∈ K.domain,
      K ⟨ζ e, h⟩ = (Force2.bDir_memLp e).toLp (Force2.bDir e) ∧
      ∀ u : K.domain, K u = 0 → inner ℝ (ζ e) (u : V) = 0) ∧
    (∀ e : ℂ, IsFiniteMeasure (σ e) ∧ σ e (Iic 0) = 0 ∧
      σ e univ = ENNReal.ofReal (‖ζ e‖^2) ∧
      ∀ t : ℝ≥0, inner ℝ (ζ e) (F.semigroup t (ζ e)) =
        ∫ r, Real.exp (-(t : ℝ)*r) ∂(σ e)) ∧
    (∀ a : ℂ, dDir a = DS0.quad (varianceMat ζ) a) ∧
    (∀ e : ℂ, ‖e‖ = 1 →
      dDir e = 1 - 2 * ‖ζ e‖^2 ∧
      (∀ t : ℝ≥0,
        Integrable (fun w => (proj e 0 t w)^2) root ∧
        Integrable (fun w => (Acoord e t w)^2) root ∧
        Integrable (fun w => (proj e 0 t w)^4) root ∧
        v e t = (t : ℝ) - (∫ w, (Acoord e t w)^2 ∂root) ∧
        (∫ w, (Acoord e t w)^2 ∂root) =
          2 * (t : ℝ) * (∫ r, Fkernel ((t : ℝ)*r) ∂(σ e)) ∧
        dDir e * (t : ℝ) ≤ v e t ∧ v e t ≤ (t : ℝ) ∧
        (∫ w, (proj e 0 t w)^4 ∂root) ≤ 3 * (t : ℝ)^2) ∧
      AntitoneOn (fun t : ℝ≥0 => v e t / (t : ℝ)) (Ioi 0) ∧
      Tendsto (fun t : ℝ≥0 => v e t / (t : ℝ)) atTop (𝓝 (dDir e)))

def E4Endpoint (F : ClosedForm V D) : Prop :=
  ∃ (K : V →ₗ.[ℝ] V) (ζ : ℂ →ₗ[ℝ] V) (σ : ℂ → Measure ℝ), VarianceData F K ζ σ

def T3 : Prop :=
  (∀ (e : ℂ), ‖e‖ = 1 → ∀ t : ℝ≥0,
    Integrable (fun w => (proj e 0 t w)^2) root ∧
    DS0.dCoef * (t : ℝ) ≤ v e t ∧ v e t ≤ (t : ℝ)) ∧
  (∀ (e : ℂ), ‖e‖ = 1 → ∀ s t : ℝ≥0, s ≤ t →
    Integrable (fun w => (proj e s t w)^4) root ∧
    (∫ w, (proj e s t w)^4 ∂root) ≤ 3 * ((t : ℝ) - (s : ℝ))^2) ∧
  (∀ t : ℝ≥0, Integrable (disp 0 t) root ∧
    (∫ w, disp 0 t w ∂root) = 0 ∧
    2 * DS0.dCoef * (t : ℝ) ≤ planarVar t ∧ planarVar t ≤ 2 * (t : ℝ)) ∧
  (∀ (e : ℂ), ‖e‖ = 1 →
    Tendsto (fun t : ℝ≥0 => v e t / (t : ℝ)) atTop (𝓝 DS0.dCoef)) ∧
  Tendsto (fun t : ℝ≥0 => planarVar t / (t : ℝ)) atTop (𝓝 (2 * DS0.dCoef)) ∧
  Tendsto (fun t : ℝ≥0 => (1 / (t : ℝ)) • covMatrix t) atTop (𝓝 DS0.Sigma)

def E4Full (F : ClosedForm V D) : Prop :=
  (∃ (K : V →ₗ.[ℝ] V) (ζ : ℂ →ₗ[ℝ] V) (σ : ℂ → Measure ℝ),
    VarianceData F K ζ σ ∧ varianceMat ζ = DS0.Sigma) ∧ T3

/-- The endpoint quad identity pins even the matrix of an arbitrary endpoint
witness. The ordinary rotation argument is already in DS0. -/
theorem varianceMat_eq_Sigma (ζ : ℂ →ₗ[ℝ] V)
    (h : ∀ a : ℂ, dDir a = DS0.quad (varianceMat ζ) a) :
    varianceMat ζ = DS0.Sigma := by
  have hq (a : ℂ) : DS0.quad (varianceMat ζ) a = DS0.quad DS0.Sigma a :=
    (h a).symm.trans (DS0.quad_Sigma_eq_toReal a).symm
  have h₁ := hq 1
  have h₂ := hq Complex.I
  have h₃ := hq (1 + Complex.I)
  have hs : varianceMat ζ 0 1 = varianceMat ζ 1 0 := by
    simp [varianceMat, PalmVarianceCoefficient.basisDir, real_inner_comm]
  simp [DS0.quad, DS0.vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, DS0.Sigma] at h₁ h₂ h₃
  ext i j
  fin_cases i <;> fin_cases j <;> simp [DS0.Sigma] <;> linarith

private theorem countedRoot_eq_rootLaw : root = RootLaw.rootLaw :=
  RootedEndpoints.ginInf_rootLaw.2.1 0 1 (by norm_num) |>.1

private theorem disp_proj_re (s t : ℝ≥0) (w : JointPath) :
    proj 1 s t w = (disp s t w).re := by
  simp [proj, Complex.inner]

private theorem disp_proj_im (s t : ℝ≥0) (w : JointPath) :
    proj Complex.I s t w = (disp s t w).im := by
  simp [proj, Complex.inner]

private theorem mean_proj_eq_zero (e : ℂ) (t : ℝ≥0) :
    (∫ w, proj e 0 t w ∂root) = 0 := by
  rw [countedRoot_eq_rootLaw]
  have h := congrArg (fun m : Measure (ℝ × ℝ) => ∫ p, p.1 ∂m)
    (RootedEndpoints.ginInf_rootedPathReversal.2 e t)
  have hD := RootedReversal.measurable_Dcoord e t
  have hA := RootedReversal.measurable_Acoord e t
  have hNeg : Measurable (fun w => (-RootedReversal.Dcoord e t w, Acoord e t w)) :=
    hD.neg.prodMk hA
  rw [integral_map (hD.prodMk hA).aemeasurable
      measurable_fst.aestronglyMeasurable,
    integral_map hNeg.aemeasurable measurable_fst.aestronglyMeasurable] at h
  have hneg : integral RootLaw.rootLaw (RootedReversal.Dcoord e t) =
      integral RootLaw.rootLaw (fun w => -RootedReversal.Dcoord e t w) := h
  rw [integral_neg] at hneg
  change integral RootLaw.rootLaw (RootedReversal.Dcoord e t) = 0
  linarith only [hneg]

/-- Transfer the endpoint fourth moment to any interval by the complete vector
law dE5, retaining the per-direction constant three. -/
theorem interval_fourth_of_endpoint (e : ℂ) (s t : ℝ≥0) (hst : s ≤ t)
    (hj : Integrable (fun w => (proj e 0 (t-s) w)^4) root)
    (hb : (∫ w, (proj e 0 (t-s) w)^4 ∂root) ≤ 3 * ((t-s : ℝ≥0) : ℝ)^2) :
    Integrable (fun w => (proj e s t w)^4) root ∧
      (∫ w, (proj e s t w)^4 ∂root) ≤ 3 * ((t : ℝ) - (s : ℝ))^2 := by
  let f : ℂ → ℝ := fun z => (inner ℝ e z)^4
  have hf : Continuous f := (continuous_const.inner continuous_id).pow 4
  have he := RootedEndpoints.ginInf_segmentLaw s t hst
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hf.measurable.aestronglyMeasurable
      (SegmentLaw.measurable_disp s t).aemeasurable).mp
    rw [he]
    exact (integrable_map_measure hf.measurable.aestronglyMeasurable
      (SegmentLaw.measurable_disp 0 (t-s)).aemeasurable).mpr hj
  · calc
      _ = ∫ z, f z ∂(root.map (disp s t)) :=
        (integral_map (SegmentLaw.measurable_disp s t).aemeasurable
          hf.measurable.aestronglyMeasurable).symm
      _ = ∫ z, f z ∂(root.map (disp 0 (t-s))) := by rw [he]
      _ = ∫ w, (proj e 0 (t-s) w)^4 ∂root :=
        integral_map (SegmentLaw.measurable_disp 0 (t-s)).aemeasurable
          hf.measurable.aestronglyMeasurable
      _ ≤ _ := by simpa only [NNReal.coe_sub hst] using hb

private theorem normSq_disp (t : ℝ≥0) (w : JointPath) :
    ‖disp 0 t w‖^2 = (proj 1 0 t w)^2 + (proj Complex.I 0 t w)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, disp_proj_re, disp_proj_im]
  ring

/-- The planar second moment is exactly the sum of the two directional ones. -/
theorem planarVar_eq (t : ℝ≥0)
    (hx : Integrable (fun w => (proj 1 0 t w)^2) root)
    (hy : Integrable (fun w => (proj Complex.I 0 t w)^2) root) :
    planarVar t = v 1 t + v Complex.I t := by
  simp only [planarVar, normSq_disp, integral_add hx hy, v]

private theorem integrable_disp (t : ℝ≥0)
    (hx : Integrable (fun w => (proj 1 0 t w)^2) root)
    (hy : Integrable (fun w => (proj Complex.I 0 t w)^2) root) :
    Integrable (disp 0 t) root := by
  rw [countedRoot_eq_rootLaw] at hx hy ⊢
  have hb := (integrable_const (1 : ℝ)).add (hx.add hy)
  apply hb.mono' (SegmentLaw.measurable_disp 0 t).aestronglyMeasurable
  filter_upwards [] with w
  change ‖disp 0 t w‖ ≤ 1 + ((proj 1 0 t w)^2 + (proj Complex.I 0 t w)^2)
  rw [← normSq_disp]
  nlinarith [sq_nonneg (‖disp 0 t w‖ - 1)]

private theorem mean_disp_eq_zero (t : ℝ≥0) (h : Integrable (disp 0 t) root) :
    (∫ w, disp 0 t w ∂root) = 0 := by
  apply Complex.ext
  · change Complex.reCLM (∫ w, disp 0 t w ∂root) = 0
    rw [← Complex.reCLM.integral_comp_comm h]
    simpa only [Complex.reCLM_apply, ← disp_proj_re] using mean_proj_eq_zero 1 t
  · change Complex.imCLM (∫ w, disp 0 t w ∂root) = 0
    rw [← Complex.imCLM.integral_comp_comm h]
    simpa only [Complex.imCLM_apply, ← disp_proj_im] using mean_proj_eq_zero Complex.I t

private theorem coord_eq_proj (i : Fin 2) (t : ℝ≥0) (w : JointPath) :
    coord i (disp 0 t w) = proj (PalmVarianceCoefficient.basisDir i) 0 t w := by
  fin_cases i <;> simp [coord, PalmVarianceCoefficient.basisDir, disp_proj_re, disp_proj_im]

private theorem covMatrix_entries (t : ℝ≥0) (i j : Fin 2) :
    covMatrix t i j =
      ∫ w, proj (PalmVarianceCoefficient.basisDir i) 0 t w *
        proj (PalmVarianceCoefficient.basisDir j) 0 t w ∂root := by
  simp only [covMatrix, coord_eq_proj, mean_proj_eq_zero, sub_zero]

private def diagDir : ℂ := (Real.sqrt 2)⁻¹ • ((1 : ℂ) + Complex.I)

private theorem norm_diagDir : ‖diagDir‖ = 1 := by
  have h : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  rw [diagDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    h, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))]

private theorem polarize_disp (t : ℝ≥0) (w : JointPath) :
    proj 1 0 t w * proj Complex.I 0 t w =
      (proj diagDir 0 t w)^2 -
        ((proj 1 0 t w)^2 + (proj Complex.I 0 t w)^2) / 2 := by
  have hproj : proj diagDir 0 t w =
      (proj 1 0 t w + proj Complex.I 0 t w) / Real.sqrt 2 := by
    simp only [proj, diagDir, real_inner_smul_left, inner_add_left, div_eq_inv_mul]
  rw [hproj, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem cov_offDiag_eq (t : ℝ≥0)
    (hx : Integrable (fun w => (proj 1 0 t w)^2) root)
    (hy : Integrable (fun w => (proj Complex.I 0 t w)^2) root)
    (hd : Integrable (fun w => (proj diagDir 0 t w)^2) root) :
    covMatrix t 0 1 = v diagDir t - (v 1 t + v Complex.I t) / 2 := by
  rw [covMatrix_entries]
  change (∫ w, proj 1 0 t w * proj Complex.I 0 t w ∂root) = _
  simp_rw [polarize_disp]
  have hsum : Integrable (fun w => ((proj 1 0 t w)^2 + (proj Complex.I 0 t w)^2) / 2) root :=
    (hx.add hy).div_const 2
  rw [integral_sub hd hsum, integral_div, integral_add hx hy]
  rfl

private theorem cov_transpose (t : ℝ≥0) (i j : Fin 2) : covMatrix t i j = covMatrix t j i := by
  simp only [covMatrix_entries, mul_comm]

private theorem cov_diag_eq (t : ℝ≥0) (i : Fin 2) :
    covMatrix t i i = v (PalmVarianceCoefficient.basisDir i) t := by
  simp only [covMatrix_entries, v, pow_two]

private theorem cov_tendsto
    (hInt : ∀ e : ℂ, ‖e‖ = 1 → ∀ t : ℝ≥0,
      Integrable (fun w => (proj e 0 t w)^2) root)
    (hLim : ∀ e : ℂ, ‖e‖ = 1 →
      Tendsto (fun t : ℝ≥0 => v e t / (t : ℝ)) atTop (𝓝 DS0.dCoef)) :
    Tendsto (fun t : ℝ≥0 => (1 / (t : ℝ)) • covMatrix t) atTop (𝓝 DS0.Sigma) := by
  have hx : ‖(1 : ℂ)‖ = 1 := norm_one
  have hy : ‖Complex.I‖ = 1 := Complex.norm_I
  have hoff : Tendsto (fun t : ℝ≥0 => (1/(t:ℝ)) * covMatrix t 0 1) atTop (𝓝 0) := by
    have h := (hLim diagDir norm_diagDir).sub
      (((hLim 1 hx).add (hLim Complex.I hy)).div_const 2)
    rw [show DS0.dCoef - (DS0.dCoef + DS0.dCoef) / 2 = 0 by ring] at h
    apply h.congr' (.of_forall fun t => ?_)
    rw [cov_offDiag_eq t (hInt 1 hx t) (hInt Complex.I hy t) (hInt diagDir norm_diagDir t)]
    ring
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa [DS0.Sigma, cov_diag_eq, PalmVarianceCoefficient.basisDir, div_eq_mul_inv, mul_comm] using
      hLim 1 hx
  · simpa [DS0.Sigma] using hoff
  · simpa [DS0.Sigma, cov_transpose _ 1 0] using hoff
  · simpa [DS0.Sigma, cov_diag_eq, PalmVarianceCoefficient.basisDir, div_eq_mul_inv, mul_comm] using
      hLim Complex.I hy

/-- Full rooted variance and covariance on the frozen ordinary relative form.
The endpoint is the sole premise, and its witnesses are retained verbatim. -/
theorem ginInf_variance_full_of_endpoint (hEndpoint : E4Endpoint relativeForm) :
    E4Full relativeForm := by
  obtain ⟨K, ζ, σ, hv⟩ := hEndpoint
  refine ⟨⟨K, ζ, σ, hv, varianceMat_eq_Sigma ζ hv.2.2.2.1⟩, ?_⟩
  have hUnit (e : ℂ) (he : ‖e‖ = 1) := (hv.2.2.2.2 e he).2
  have hInt (e : ℂ) (he : ‖e‖ = 1) (t : ℝ≥0) := (hUnit e he).1 t |>.1
  have hX : ‖(1 : ℂ)‖ = 1 := norm_one
  have hY : ‖Complex.I‖ = 1 := Complex.norm_I
  have hbd (e : ℂ) (he : ‖e‖ = 1) (t : ℝ≥0) :
      DS0.dCoef * (t : ℝ) ≤ v e t ∧ v e t ≤ (t : ℝ) := by
    rw [← PalmVarianceCoefficient.dDir_eq_dCoef e he]
    obtain ⟨_, _, _, _, _, hLower, hUpper, _⟩ := (hUnit e he).1 t
    exact ⟨hLower, hUpper⟩
  have hLim (e : ℂ) (he : ‖e‖ = 1) :
      Tendsto (fun t : ℝ≥0 => v e t / (t : ℝ)) atTop (𝓝 DS0.dCoef) := by
    rw [← PalmVarianceCoefficient.dDir_eq_dCoef e he]
    exact (hUnit e he).2.2
  refine ⟨fun e he t => ⟨hInt e he t, hbd e he t⟩, ?_, ?_, hLim, ?_, cov_tendsto hInt hLim⟩
  · intro e he s t hst
    obtain ⟨_, _, hFourth, _, _, _, _, hBound⟩ := (hUnit e he).1 (t-s)
    exact interval_fourth_of_endpoint e s t hst hFourth hBound
  · intro t
    have h := integrable_disp t (hInt 1 hX t) (hInt Complex.I hY t)
    refine ⟨h, mean_disp_eq_zero t h, ?_⟩
    rw [planarVar_eq t (hInt 1 hX t) (hInt Complex.I hY t)]
    obtain ⟨hx₁, hx₂⟩ := hbd 1 hX t
    obtain ⟨hy₁, hy₂⟩ := hbd Complex.I hY t
    constructor <;> linarith
  · rw [two_mul]
    apply ((hLim 1 hX).add (hLim Complex.I hY)).congr'
    exact .of_forall fun t => by
      change v 1 t / (t : ℝ) + v Complex.I t / (t : ℝ) = planarVar t / (t : ℝ)
      rw [planarVar_eq t (hInt 1 hX t) (hInt Complex.I hY t), add_div]

end Ginibre.Dyn.VarianceT3
