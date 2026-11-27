import Ginibre.Core.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Simultaneous local tensor approximation

Mollify only the tag variable. Integration by parts moves the derivative of the
smoothed function onto the translated bump. Approximation of this integral in the
sup norm of a compact family of first-order tests then uses finitely many tag
samples with the same coefficients for every test.
-/

namespace Ginibre.Dyn.LocalTensorApprox

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution
open Ginibre.ConfSpace Ginibre.Core

noncomputable section

private theorem integral_samples {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℂ → E} (hA : Integrable A) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℂ →₀ ℝ, dist (∫ y, A y) (c.sum fun y r => r • A y) < η := by
  let V := Submodule.span ℝ (range A)
  let S := V.topologicalClosure
  have : IsClosed (S : Set E) := V.isClosed_topologicalClosure
  have h : (∫ y, A y) ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQL (∫ y, A y) = 0
    rw [← S.mkQL.integral_comp_comm hA]
    have hz (y : ℂ) : S.mkQL (A y) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr
        (V.le_topologicalClosure (Submodule.subset_span (mem_range_self y)))
    simp_rw [hz, integral_zero]
  change (∫ y, A y) ∈ closure (V : Set E) at h
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp h η hη
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  exact ⟨c, hdist⟩

private theorem reflected_integrable {b g : ℂ → ℝ} {x : ℂ}
    (hb : HasCompactSupport b) (hg : Continuous g)
    (hz : ∀ y, x - y ∉ tsupport b → g y = 0) : Integrable g := by
  have hK := hb.image (continuous_const.sub continuous_id : Continuous (fun z : ℂ => x - z))
  apply hg.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' hK hK.isClosed
  intro y hy
  exact hz y fun h => hy ⟨x-y, h, sub_sub_cancel x y⟩

/-- Integration by parts for a compact translated bump. No restriction on the
growth of the sampled function outside compact sets. -/
private theorem reflected_jet_integral {b f g : ℂ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hg : Continuous g)
    (hD : Continuous D) (hf : ∀ y, HasFDerivAt f (D y) y) (x v : ℂ) :
    (∫ y, fderiv ℝ b (x-y) v * f y + b (x-y) * g y) =
      ∫ y, b (x-y) * (D y v + g y) := by
  let a := fun y : ℂ => b (x-y)
  have ha : ContDiff ℝ ∞ a := hb.comp (contDiff_const.sub contDiff_id)
  have hd (y : ℂ) : fderiv ℝ a y v = - fderiv ℝ b (x-y) v := by
    have h := ((hb.differentiable (by simp)).differentiableAt (x := x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (b ∘ (x - ·)) y v = _
    rw [h.fderiv]
    simp
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have hdf (y : ℂ) := (hf y).fderiv
  have h₁ : Integrable (fun y => fderiv ℝ b (x-y) v * f y) := by
    apply reflected_integrable (x := x) hc
    · exact (((hb.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const).mul hf'
    · intro y hy
      simp [fderiv_of_notMem_tsupport ℝ hy]
  have h₂ : Integrable (fun y => a y * D y v) := by
    apply reflected_integrable (x := x) hc (ha.continuous.mul (hD.clm_apply continuous_const))
    intro y hy
    simp [a, image_eq_zero_of_notMem_tsupport hy]
  have h₃ : Integrable (fun y => a y * f y) := by
    apply reflected_integrable (x := x) hc (ha.continuous.mul hf')
    intro y hy
    simp [a, image_eq_zero_of_notMem_tsupport hy]
  have h₄ : Integrable (fun y => a y * g y) := by
    apply reflected_integrable (x := x) hc (ha.continuous.mul hg)
    intro y hy
    simp [a, image_eq_zero_of_notMem_tsupport hy]
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℂ)) (f := a) (g := f) (v := v) (by simp_rw [hd, neg_mul]; exact h₁.neg)
    (by simpa only [hdf] using h₂) h₃
    (fun y _ => (ha.differentiable (by simp)).differentiableAt) (fun y _ => (hf y).differentiableAt)
  simp only [hd, hdf, neg_mul, integral_neg, neg_neg] at hparts
  simp only [mul_add]
  rw [integral_add h₁ h₄, integral_add h₂ h₄, hparts]

/-- A compact family of scalar first-order tests. At test k, D is the derivative
in the sampled tag, v is the tested tag direction, and g contains the remaining
(value and residual-coordinate) terms. -/
private theorem approximate_tests {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (x v : C(K, ℂ)) (f g : C(ℂ × K, ℝ)) (D : C(ℂ × K, ℂ →L[ℝ] ℝ))
    (hD : ∀ y k, HasFDerivAt (fun z => f (z,k)) (D (y,k)) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ℂ → ℝ) (c : ℂ →₀ ℝ), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      ∀ k, dist (D (x k,k) (v k) + g (x k,k))
        (c.sum fun y r => r * (fderiv ℝ b (x k-y) (v k) * f (y,k) +
          b (x k-y) * g (y,k))) < ε := by
  let jet : C(ℂ × K, ℝ) := ⟨fun p => D (p.1 + x p.2,p.2) (v p.2) + g (p.1 + x p.2,p.2), by
    fun_prop⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (jet.curry.continuousAt (x := 0))
    (ε/2) (half_pos hε)
  let B : ContDiffBump (0 : ℂ) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  let b := B.normed volume
  have hb : ContDiff ℝ ∞ b := B.contDiff_normed
  have hc : HasCompactSupport b := B.hasCompactSupport_normed
  let A₀ : C(ℂ × K, ℝ) := ⟨fun p =>
    fderiv ℝ b (x p.2-p.1) (v p.2) * f p + b (x p.2-p.1) * g p, by
      have hdb := hb.continuous_fderiv (by simp)
      have hbc := hb.continuous
      fun_prop⟩
  let A := A₀.curry
  have hK := ((isCompact_range x.continuous).prod hc).image
    (continuous_fst.sub continuous_snd : Continuous (fun p : ℂ × ℂ => p.1-p.2))
  have hA : Integrable A := by
    apply A.continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro' hK hK.isClosed
    intro y hy
    ext k
    have hk : x k-y ∉ tsupport b := fun h => hy ⟨(x k,x k-y), ⟨mem_range_self k,h⟩,
      sub_sub_cancel (x k) y⟩
    change fderiv ℝ b (x k-y) (v k) * f (y,k) + b (x k-y) * g (y,k) = 0
    simp [fderiv_of_notMem_tsupport ℝ hk, image_eq_zero_of_notMem_tsupport hk]
  obtain ⟨c, hsum⟩ := integral_samples hA (half_pos hε)
  refine ⟨b, c, hb, hc, fun k => ?_⟩
  let u := fun y : ℂ => D (y,k) (v k) + g (y,k)
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hconv := B.dist_normed_convolution_le (μ := volume) (x₀ := x k) hu.aestronglyMeasurable
    (ε := ε/2) (by
      intro y hy
      have hdist : dist (y-x k) 0 < δ := by simpa [dist_eq_norm] using hy
      have h := (ContinuousMap.dist_apply_le_dist (f := jet.curry (y-x k))
        (g := jet.curry 0) k).trans_lt (hnear hdist)
      change dist (D ((y-x k)+x k,k) (v k) + g ((y-x k)+x k,k))
        (D (0+x k,k) (v k) + g (0+x k,k)) < ε/2 at h
      simpa [u] using h.le)
  rw [convolution_lsmul_swap] at hconv
  have hjet : (∫ y, A y) k = ∫ y, b (x k-y) * u y := by
    rw [ContinuousMap.integral_apply hA]
    exact reflected_jet_integral hb hc (g.continuous.comp (continuous_id.prodMk continuous_const))
      (D.continuous.comp (continuous_id.prodMk continuous_const)) (fun y => hD y k) (x k) (v k)
  have h₁ : dist (u (x k)) ((∫ y, A y) k) ≤ ε/2 := by
    rw [dist_comm, hjet]; exact hconv
  have h₂ := (ContinuousMap.dist_apply_le_dist (f := ∫ y, A y)
    (g := c.sum fun y r => r • A y) k).trans_lt hsum
  have heval : (c.sum fun y r => r • A y) k =
      c.sum fun y r => r * (fderiv ℝ b (x k-y) (v k) * f (y,k) + b (x k-y) * g (y,k)) := by
    simp [Finsupp.sum, ContinuousMap.sum_apply, A, A₀, smul_eq_mul]
  rw [← heval]
  exact (dist_triangle _ _ _).trans_lt (by linarith [h₁, h₂])


/-- The full labelled chart, including the tag, for a residual tuple of length n. -/
abbrev Chart (n : ℕ) := ℂ × (Fin n → ℂ)

/-- Representative on the full sector, allowing repeated positions and empty tuples. -/
def chartRep (H : ℂ → Conf → ℝ) (n : ℕ) (p : Chart n) : ℝ := H p.1 (ofTuple p.2)

private def joinMaps {ι E : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [TopologicalSpace E] (F : ∀ i, C(Z i, E)) : C(Sigma Z, E) :=
  ⟨fun k => F k.1 k.2, continuous_sigma fun i => (F i).continuous⟩

private def joinSamples {ι E : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [TopologicalSpace E] (F : ∀ i, C(ℂ × Z i, E)) : C(ℂ × Sigma Z, E) :=
  ⟨fun z => F z.2.1 (z.1,z.2.2), by
    let G := joinMaps fun i => (F i).comp (⟨Prod.swap, continuous_swap⟩ : C(Z i × ℂ, ℂ × Z i))
    exact G.continuous.comp ((Homeomorph.sigmaProdDistrib (X := Z) (Y := ℂ)).continuous.comp
      (Homeomorph.prodComm ℂ (Sigma Z)).continuous)⟩

private def probe {n : ℕ} (H : Chart n → ℝ) (p d : Chart n) (l : ℝ) : ℝ :=
  l * H p + fderiv ℝ H p d

private theorem probe_bump {n : ℕ} (H : Chart n → ℝ) (β : ℂ → ℝ)
    (hH : ContDiff ℝ ∞ H) (hβ : ContDiff ℝ ∞ β) (p d : Chart n) (l : ℝ) :
    probe (fun q => β q.1 * H q) p d l =
      fderiv ℝ H p (β p.1 • d.1, 0) +
      ((l * β p.1 + fderiv ℝ β p.1 d.1) * H p + β p.1 * fderiv ℝ H p (0,d.2)) := by
  have hd := (((hβ.differentiable (by simp)) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
    (((hH.differentiable (by simp)) p).hasFDerivAt)
  have he : fderiv ℝ (fun q : Chart n => β q.1 * H q) p = _ := hd.fderiv
  have hd' : fderiv ℝ H p d = fderiv ℝ H p (d.1,0) + fderiv ℝ H p (0,d.2) := by
    rw [← map_add]; congr 1; ext <;> simp
  have hs : (β p.1 • d.1, (0 : Fin n → ℂ)) = β p.1 • (d.1, (0 : Fin n → ℂ)) := by
    simp
  rw [hs, map_smul]
  simp [probe, he, hd', smul_eq_mul]
  ring

private theorem probe_sample {n : ℕ} (H : Chart n → ℝ) (β b : ℂ → ℝ)
    (hH : ContDiff ℝ ∞ H) (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b)
    (p d : Chart n) (l : ℝ) (y : ℂ) (r : ℝ) :
    probe (fun q => (r * (β q.1 * b (q.1-y))) * H (y,q.2)) p d l =
      r * (fderiv ℝ b (p.1-y) (β p.1 • d.1) * H (y,p.2) +
        b (p.1-y) * ((l * β p.1 + fderiv ℝ β p.1 d.1) * H (y,p.2) +
          β p.1 * fderiv ℝ H (y,p.2) (0,d.2))) := by
  have hf := (((hH.differentiable (by simp)) (y,p.2)).hasFDerivAt.comp (f := fun q : Chart n => (y,q.2)) p
    ((hasFDerivAt_const y p).prodMk hasFDerivAt_snd))
  have htag := (((hβ.differentiable (by simp)) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  have hshift := (((hb.differentiable (by simp)) (p.1-y)).hasFDerivAt.comp (f := fun q : Chart n => q.1-y) p
    (hasFDerivAt_fst.sub (hasFDerivAt_const y p)))
  have hd := ((hasFDerivAt_const r p).mul (htag.mul hshift)).mul hf
  have he : fderiv ℝ (fun q : Chart n => (r * (β q.1 * b (q.1-y))) * H (y,q.2)) p = _ :=
    hd.fderiv
  rw [map_smul]
  simp [probe, he, smul_eq_mul]
  ring

private theorem probe_sum {n : ℕ} (s : Finset ℂ) (F : ℂ → Chart n → ℝ)
    (hF : ∀ y, ContDiff ℝ ∞ (F y)) (p d : Chart n) (l : ℝ) :
    probe (fun q => ∑ y ∈ s, F y q) p d l = ∑ y ∈ s, probe (F y) p d l := by
  simp only [probe, fderiv_fun_sum (fun y _ => (hF y).differentiable (by simp) p),
    sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- A finite collection of compact full charts can be approximated simultaneously
by the *same* tensor. The tag multiplier β is prescribed. Every tag factor has
support inside its support. The residual factors are slices of the original H.
The directional bound holds on the entire joint unit ball, so it includes both
tag directions and any individual residual slot. -/
private theorem tensor_from_samples (H : ℂ → Conf → ℝ)
    (hsector : ∀ y, H y ∈ Csector) (hH : ∀ n, ContDiff ℝ ∞ (chartRep H n))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ∀ i, Set (Chart (n i)))
    (hK : ∀ i, IsCompact (K i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℂ) (φ : ℂ → ℂ → ℝ),
      (∀ y ∈ s, ContDiff ℝ ∞ (φ y) ∧ HasCompactSupport (φ y) ∧
        tsupport (φ y) ⊆ tsupport β ∧ H y ∈ Csector) ∧
      ∀ i, ∀ p ∈ K i,
        let target := fun q : Chart (n i) => β q.1 * chartRep H (n i) q
        let tensor := fun q : Chart (n i) => ∑ y ∈ s, φ y q.1 * H y (ofTuple q.2)
        dist (target p) (tensor p) < ε ∧
          ∀ d : Chart (n i), ‖d‖ ≤ 1 →
            dist (fderiv ℝ target p d) (fderiv ℝ tensor p d) < ε := by
  classical
  let Z := fun i => (K i) × (Metric.closedBall (0 : Chart (n i)) 1) × Set.Icc (0 : ℝ) 1
  let (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  let P (i : ι) : C(Z i, Chart (n i)) := ⟨fun k => k.1.1, continuous_subtype_val.comp continuous_fst⟩
  let V (i : ι) : C(Z i, Chart (n i)) := ⟨fun k => k.2.1.1,
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)⟩
  let L (i : ι) : C(Z i, ℝ) := ⟨fun k => k.2.2.1,
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)⟩
  let hj (i : ι) := hH (n i)
  let J (i : ι) : C(ℂ × Z i, Chart (n i)) := ⟨fun z => (z.1,(P i z.2).2), by fun_prop⟩
  let F (i : ι) : C(ℂ × Z i, ℝ) := ⟨fun z => chartRep H (n i) (J i z),
    (hj i).continuous.comp (J i).continuous⟩
  let T (i : ι) : C(ℂ × Z i, Chart (n i) →L[ℝ] ℝ) := ⟨fun z => fderiv ℝ (chartRep H (n i)) (J i z),
    ((hj i).continuous_fderiv (by simp)).comp (J i).continuous⟩
  let D (i : ι) : C(ℂ × Z i, ℂ →L[ℝ] ℝ) := ⟨fun z => (T i z).comp
    (ContinuousLinearMap.inl ℝ ℂ (Fin (n i) → ℂ)), by fun_prop⟩
  let X (i : ι) : C(Z i, ℂ) := ⟨fun k => (P i k).1, by fun_prop⟩
  let v (i : ι) : C(Z i, ℂ) := ⟨fun k => β (X i k) • (V i k).1, by
    have := hβ.continuous; fun_prop⟩
  let G (i : ι) : C(ℂ × Z i, ℝ) := ⟨fun z =>
    (L i z.2 * β (X i z.2) + fderiv ℝ β (X i z.2) (V i z.2).1) * F i z +
      β (X i z.2) * T i z (0,(V i z.2).2), by
    have := hβ.continuous
    have := hβ.continuous_fderiv (by simp)
    fun_prop⟩
  have htag (y : ℂ) (k : Sigma Z) :
      HasFDerivAt (fun w => joinSamples F (w,k)) (joinSamples D (y,k)) y := by
    rcases k with ⟨i,k⟩
    exact (((hj i).differentiable (by simp)) (y,(P i k).2)).hasFDerivAt.comp (f := fun w : ℂ => (w,(P i k).2)) y
      (hasFDerivAt_prodMk_left y (P i k).2)
  obtain ⟨b,c,hb,hbc,htest⟩ := approximate_tests (joinMaps X) (joinMaps v) (joinSamples F)
    (joinSamples G) (joinSamples D) htag hε
  let φ (y x : ℂ) := c y * (β x * b (x-y))
  have hφ (y : ℂ) : ContDiff ℝ ∞ (φ y) :=
    contDiff_const.mul (hβ.mul (hb.comp (contDiff_id.sub contDiff_const)))
  have hsub (y : ℂ) : tsupport (φ y) ⊆ tsupport β := by
    apply closure_mono
    intro x hx
    contrapose! hx
    simp [φ, Function.notMem_support.mp hx, Function.mem_support]
  refine ⟨c.support, φ, fun y _ => ⟨hφ y,hβc.of_isClosed_subset (isClosed_tsupport _) (hsub y),
    hsub y,hsector y⟩, ?_⟩
  intro i p hp
  let Hᵢ := chartRep H (n i)
  let target := fun q : Chart (n i) => β q.1 * Hᵢ q
  let term := fun y (q : Chart (n i)) => φ y q.1 * Hᵢ (y,q.2)
  let tensor := fun q => ∑ y ∈ c.support, term y q
  have ht (y : ℂ) : ContDiff ℝ ∞ (term y) :=
    ((hφ y).comp contDiff_fst).mul ((hj i).comp (contDiff_const.prodMk contDiff_snd))
  have hor (d : Chart (n i)) (hd : ‖d‖ ≤ 1) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
      dist (probe target p d l) (probe tensor p d l) < ε := by
    let k : Z i := (⟨p,hp⟩, ⟨d, by simpa using hd⟩, ⟨l,hl⟩)
    have h := htest ⟨i,k⟩
    rw [show probe target p d l = _ from probe_bump Hᵢ β (hj i) hβ p d l,
      show probe tensor p d l = _ from probe_sum c.support term ht p d l]
    simp_rw [show ∀ y, probe (term y) p d l = _ from fun y =>
      probe_sample Hᵢ β b (hj i) hβ hb p d l y (c y)]
    exact h
  constructor
  · simpa [probe, target, tensor, term, Hᵢ, chartRep] using hor 0 (by simp) 1 (by simp)
  · intro d hd
    simpa [probe, target, tensor, term, Hᵢ, chartRep] using hor d hd 0 (by simp)


/-- **Local tensor approximation with first derivatives.** Choose an open sampling
window U containing the support of the tag cutoff β. A single finite subset of U
works on all the given compact labelled charts. Residual coefficients are the
actual sampled functions H y, in the ordinary full-sector core. Only measurability
and locality of those slices inside U and joint smoothness of the representatives
are required. A direction supported on one particle slot tests that slot even
at coincidences. For n = 0 the derivative test still includes both tag directions. -/
theorem exists_local_tensor (H : ℂ → Conf → ℝ) (U : Set ℂ) (hU : IsOpen U)
    (hlocal : ∀ y ∈ U, Measurable (H y) ∧ ∃ R, IsLocal R (H y))
    (hH : ∀ n, ContDiff ℝ ∞ (chartRep H n))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hwindow : tsupport β ⊆ U)
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ∀ i, Set (Chart (n i)))
    (hK : ∀ i, IsCompact (K i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℂ) (φ : ℂ → ℂ → ℝ), (↑s : Set ℂ) ⊆ U ∧
      (∀ y ∈ s, ContDiff ℝ ∞ (φ y) ∧ HasCompactSupport (φ y) ∧
        tsupport (φ y) ⊆ tsupport β ∧ H y ∈ Csector) ∧
      ∀ i, ∀ p ∈ K i,
        let target := fun q : Chart (n i) => β q.1 * chartRep H (n i) q
        let tensor := fun q : Chart (n i) => ∑ y ∈ s, φ y q.1 * H y (ofTuple q.2)
        dist (target p) (tensor p) < ε ∧
          ∀ d : Chart (n i), ‖d‖ ≤ 1 →
            dist (fderiv ℝ target p d) (fderiv ℝ tensor p d) < ε := by
  classical
  obtain ⟨γ, hγ, _, hγsupp, hγone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU (isClosed_tsupport β) hwindow
  let H' (y : ℂ) (ξ : Conf) := γ y * H y ξ
  have hs (y : ℂ) (hy : y ∈ U) : H y ∈ Csector :=
    ⟨(hlocal y hy).1, (hlocal y hy).2, fun j =>
      (hH j).comp (contDiff_const.prodMk contDiff_id)⟩
  have hsc (y : ℂ) : H' y ∈ Csector := by
    by_cases hy : y ∈ U
    · exact smul_mem_Csector (γ y) (hs y hy)
    · have hz : γ y = 0 := Function.notMem_support.mp (hγsupp ▸ hy)
      rw [show H' y = (0 : Conf → ℝ) by funext ξ; simp [H', hz]]
      exact zero_mem_Csector
  have hH' (j : ℕ) : ContDiff ℝ ∞ (chartRep H' j) := (hγ.comp contDiff_fst).mul (hH j)
  obtain ⟨s, φ, hφ, happ⟩ := tensor_from_samples H' hsc hH' β hβ hβc n K hK hε
  let φ' (y x : ℂ) := φ y x * γ y
  let s' := s.filter (· ∈ U)
  refine ⟨s', φ', fun y hy => (Finset.mem_filter.mp hy).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨hys, hyU⟩ := Finset.mem_filter.mp hy
    obtain ⟨h₁,h₂,h₃,_⟩ := hφ y hys
    exact ⟨h₁.mul contDiff_const, h₂.mul_right, tsupport_mul_subset_left.trans h₃, hs y hyU⟩
  · intro i p hp
    have htarget : (fun q : Chart (n i) => β q.1 * chartRep H' (n i) q) =
        fun q => β q.1 * chartRep H (n i) q := by
      funext q
      by_cases hq : q.1 ∈ tsupport β
      · simp [chartRep, H', (hγone _).mp hq]
      · simp [image_eq_zero_of_notMem_tsupport hq]
    have htensor : (fun q : Chart (n i) => ∑ y ∈ s, φ y q.1 * H' y (ofTuple q.2)) =
        fun q => ∑ y ∈ s', φ' y q.1 * H y (ofTuple q.2) := by
      funext q
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ U
      · simp [hy, H', φ', mul_assoc]
      · have hz : γ y = 0 := Function.notMem_support.mp (hγsupp ▸ hy)
        simp [hy, H', hz]
    have ha := happ i p hp
    dsimp only at ha ⊢
    simpa only [congrFun htarget p, congrFun htensor p, htarget, htensor] using ha

end
end Ginibre.Dyn.LocalTensorApprox
