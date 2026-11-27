import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2PartialFourierRange

/-! The variational fibres of the partial Fourier transform of the coupled form. -/

noncomputable section

-- The nested product and L² carriers require more time for typeclass and
-- definitional equality checks than the default elaboration budget.
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.Dirichlet
open Ginibre.ConfSpace
open InnerProductSpace
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexInnerProductSpace RealInnerProductSpace

structure FibreData where
  resolvent : ℂ → (r : ℝ) → 0 < r → CV →L[ℂ] CV
  semigroup : ℂ → ℝ≥0 → CV →L[ℂ] CV

def FibrePin (A : FibreData) : Prop :=
  (∀ (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV), ∃ u : CD,
    A.resolvent k r hr f = inclC u ∧ ∀ v : CD,
      (r : ℂ) * inner ℂ (inclC v) (inclC u) + fibreEnergy k v u =
        inner ℂ (inclC v) f) ∧
  (∀ k, A.semigroup k 0 = 1) ∧
  (∀ k s t, A.semigroup k (s+t) = A.semigroup k s * A.semigroup k t) ∧
  (∀ k t f, ‖A.semigroup k t f‖ ≤ ‖f‖) ∧
  (∀ k f, Continuous (fun t => A.semigroup k t f)) ∧
  (∀ (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV),
    A.resolvent k r hr f =
      ∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • A.semigroup k t.toNNReal f)

def F1JointResolvent (U : FourierData) (A : FibreData) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℂ 2 M), ∀ᵐ ξ ∂tag,
    U.value (complexify M (JF.resolvent r hr) f) ξ =
      A.resolvent (angular ξ) r hr (U.value f ξ)

def F1FrequencyContinuity (A : FibreData) : Prop :=
  (∀ (r : ℝ) (hr : 0 < r) (f j : CV),
    Continuous (fun k => inner ℂ f (A.resolvent k r hr j))) ∧
  ∀ (r : ℝ) (f j : Conf → ℂ), 0 < r → Measurable f → Measurable j →
    (∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) →
    Continuous (fun k =>
      ∫ t in Ioi (0 : ℝ), Real.exp (-r*t) •
        (∫ w, star (f (Y 0 w)) * phase k (disp t.toNNReal w) *
          j (Y t.toNNReal w) ∂baseLaw))

private local instance : NormedAddCommGroup CD := WithLp.instProdNormedAddCommGroup 2 D D
private local instance : NormedSpace ℝ CD := WithLp.instProdNormedSpace 2 ℝ D D

open private inclC_ae splitInclC shiftCLM shiftCLM_apply commonLp occLp tagLp tagLp_ae
  packLp packLp_ae packVal splitPackVal fourierRange_iff_slots
  from Ginibre.Fluct.T2PartialFourierGraph
open private inclFieldCLM commonFieldCLM occFieldCLM shiftedFieldCLM recoverDomainPair
  norm_recoverDomainPair
  from Ginibre.Fluct.T2PartialFourierRange

private abbrev TagSlot := Lp Grad 2 ν
private abbrev OccSlot := Lp Grad 2 νs

private def fibreTag (k : ℂ) : CD →L[ℝ] TagSlot :=
  shiftedFieldCLM k - commonFieldCLM

private theorem tag_eq (k : ℂ) (u : CD) : fibreTag k u = tagLp k u := rfl

private theorem fibreEnergy_slots (k : ℂ) (v u : CD) :
    fibreEnergy k v u = (1 / 2 : ℂ) *
      (inner ℂ (fibreTag k v) (fibreTag k u) +
        inner ℂ (occFieldCLM v) (occFieldCLM u)) := by
  unfold fibreEnergy
  congr 1
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [tagLp_ae k v, tagLp_ae k u] with x hv hu
    change tagLp k v x = _ at hv
    change tagLp k u x = _ at hu
    rw [tag_eq, tag_eq, hv, hu]
  · apply integral_congr_ae
    filter_upwards [packLp_ae νs (occ v.ofLp.1) (occ v.ofLp.2),
      packLp_ae νs (occ u.ofLp.1) (occ u.ofLp.2)] with x hv hu
    change occFieldCLM v x = _ at hv
    change occFieldCLM u x = _ at hu
    rw [hv, hu]
    rfl

private def fibreScale (c : ℂ) (u : CD) : CD :=
  WithLp.toLp 2 (c.re • u.ofLp.1 - c.im • u.ofLp.2,
    c.im • u.ofLp.1 + c.re • u.ofLp.2)

private theorem incl_scale (c : ℂ) (u : CD) : inclC (fibreScale c u) = c • inclC u := by
  apply Lp.ext
  filter_upwards [inclC_ae (fibreScale c u), inclC_ae u, Lp.coeFn_smul c (inclC u),
    Lp.coeFn_sub (c.re • RF.incl u.ofLp.1) (c.im • RF.incl u.ofLp.2),
    Lp.coeFn_add (c.im • RF.incl u.ofLp.1) (c.re • RF.incl u.ofLp.2),
    Lp.coeFn_smul c.re (RF.incl u.ofLp.1), Lp.coeFn_smul c.im (RF.incl u.ofLp.2),
    Lp.coeFn_smul c.im (RF.incl u.ofLp.1), Lp.coeFn_smul c.re (RF.incl u.ofLp.2)]
    with x h₁ h₂ hs hsub hadd hrr hii hir hri
  rw [h₁, hs, Pi.smul_apply, h₂]
  unfold valueC fibreScale
  simp only [map_sub, map_add, map_smul, hsub, hadd, Pi.sub_apply,
    Pi.add_apply, hrr, hii, hir, hri, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]
    exact add_comm _ _

private theorem packLp_scale {A : Type*} [MeasurableSpace A] (m : Measure A)
    (c : ℂ) (a b : Lp ℂ 2 m) :
    packLp m (c.re • a - c.im • b, c.im • a + c.re • b) = c • packLp m (a,b) := by
  apply Lp.ext
  filter_upwards [packLp_ae m (c.re • a - c.im • b) (c.im • a + c.re • b),
    packLp_ae m a b, Lp.coeFn_smul c (packLp m (a,b)),
    Lp.coeFn_sub (c.re • a) (c.im • b), Lp.coeFn_add (c.im • a) (c.re • b),
    Lp.coeFn_smul c.re a, Lp.coeFn_smul c.im b, Lp.coeFn_smul c.im a, Lp.coeFn_smul c.re b]
    with x hp hq hs hx hy hrr hii hir hri
  rw [hp, hs, Pi.smul_apply, hq, hx, hy, Pi.sub_apply, Pi.add_apply, hrr, hii, hir, hri]
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packGrad, Pi.smul_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem common_scale (c : ℂ) (u : CD) :
    commonFieldCLM (fibreScale c u) = c • commonFieldCLM u := by
  change packLp ν (common (c.re • u.ofLp.1 - c.im • u.ofLp.2),
    common (c.im • u.ofLp.1 + c.re • u.ofLp.2)) =
    c • packLp ν (common u.ofLp.1, common u.ofLp.2)
  simpa only [map_add, map_sub, map_smul] using
    packLp_scale ν c (common u.ofLp.1) (common u.ofLp.2)

private theorem occ_scale (c : ℂ) (u : CD) :
    occFieldCLM (fibreScale c u) = c • occFieldCLM u := by
  change packLp νs (occ (c.re • u.ofLp.1 - c.im • u.ofLp.2),
    occ (c.im • u.ofLp.1 + c.re • u.ofLp.2)) =
    c • packLp νs (occ u.ofLp.1, occ u.ofLp.2)
  simpa only [map_add, map_sub, map_smul] using
    packLp_scale νs c (occ u.ofLp.1) (occ u.ofLp.2)

private theorem tag_scale (k c : ℂ) (u : CD) :
    fibreTag k (fibreScale c u) = c • fibreTag k u := by
  change (shiftCLM k).compLpL 2 ν (inclC (fibreScale c u)) -
    commonFieldCLM (fibreScale c u) = c •
    ((shiftCLM k).compLpL 2 ν (inclC u) - commonFieldCLM u)
  rw [incl_scale, common_scale, map_smul, smul_sub]

private theorem incl_injective : Function.Injective (inclC : CD → CV) := by
  intro u v h
  apply (WithLp.equiv 2 (D × D)).injective
  apply Prod.ext
  · apply RF.injective
    change RF.incl u.ofLp.1 = RF.incl v.ofLp.1
    rw [← (splitInclC u).1, ← (splitInclC v).1, h]
  · apply RF.injective
    change RF.incl u.ofLp.2 = RF.incl v.ofLp.2
    rw [← (splitInclC u).2, ← (splitInclC v).2, h]

open private embed_parts from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem fibreIncl_dense : DenseRange (inclC : CD → CV) := by
  intro f
  let z : Lp ℝ 2 ν × Lp ℝ 2 ν :=
    (Complex.reCLM.compLpL 2 ν f, Complex.imCLM.compLpL 2 ν f)
  have hz : packVal ν z = f := embed_parts ν f
  rw [← hz]
  have h : DenseRange (fun p : D × D => (RF.incl p.1, RF.incl p.2)) :=
    RF.dense.prodMap RF.dense
  have hmem := image_closure_subset_closure_image (packVal ν).continuous
    (s := Set.range (fun p : D × D => (RF.incl p.1, RF.incl p.2))) ⟨z, h z, rfl⟩
  apply closure_mono _ hmem
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨WithLp.toLp 2 u, rfl⟩

-- The shifted graph is given its own Hilbert norm. The two derivative
-- coordinates are scaled so that the ambient inner product has the factor 1/2.
private abbrev FibreHilbert := WithLp 2 (CV × WithLp 2 (TagSlot × OccSlot))

private theorem realLp_inner_of_complex {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
    (h : ∀ x y : E, inner ℝ x y = (inner ℂ x y).re)
    {m : Measure Ω} (x y : Lp E 2 m) :
    inner ℝ x y = (inner ℂ x y).re := by
  rw [L2.inner_def, L2.inner_def]
  change _ = Complex.reCLM (∫ ω, inner ℂ (x ω) (y ω) ∂m)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner x y)]
  exact integral_congr_ae (Eventually.of_forall fun ω => h (x ω) (y ω))

private theorem realCV_inner (x y : CV) :
    inner ℝ x y = (inner ℂ x y).re :=
  realLp_inner_of_complex (fun a b : ℂ => by rw [Complex.inner, RCLike.inner_apply]) x y

private theorem realGrad_inner (a b : Grad) :
    inner ℝ a b = (inner ℂ a b).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Complex.add_re]
  simp [Complex.inner, RCLike.inner_apply]

private theorem realSlot_inner {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} (x y : Lp Grad 2 m) :
    inner ℝ x y = (inner ℂ x y).re :=
  realLp_inner_of_complex realGrad_inner x y

private theorem complex_inner_re_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) :
    (inner ℂ x y).re = (inner ℂ y x).re := inner_re_symm (𝕜 := ℂ) x y

private theorem complex_inner_self_re {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

private def derivativeWeight : ℝ := (Real.sqrt 2)⁻¹

private theorem derivativeWeight_mul : derivativeWeight * derivativeWeight = 1 / 2 := by
  unfold derivativeWeight
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private def fibreGraphMap (k : ℂ) : CD →L[ℝ] FibreHilbert :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ CV (WithLp 2 (TagSlot × OccSlot))).symm.toContinuousLinearMap.comp
    (inclFieldCLM.prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ TagSlot OccSlot).symm.toContinuousLinearMap.comp
        ((derivativeWeight • fibreTag k).prod (derivativeWeight • occFieldCLM))))

private theorem graphMap_eq (k : ℂ) (u : CD) :
    fibreGraphMap k u = WithLp.toLp 2 (inclC u, WithLp.toLp 2
      (derivativeWeight • fibreTag k u, derivativeWeight • occFieldCLM u)) := rfl

private def fibreUndo (k : ℂ) : FibreHilbert →L[ℝ]
    WithLp 2 (Ginibre.Dyn.RelativeForm.Weighted × Ginibre.Dyn.RelativeForm.Weighted) :=
  let P := WithLp.fstL 2 ℝ CV (WithLp 2 (TagSlot × OccSlot))
  let Q := WithLp.sndL 2 ℝ CV (WithLp 2 (TagSlot × OccSlot))
  let Q₁ := WithLp.fstL 2 ℝ TagSlot OccSlot
  let Q₂ := WithLp.sndL 2 ℝ TagSlot OccSlot
  let S := ((shiftCLM k).compLpL 2 ν).restrictScalars ℝ
  recoverDomainPair.comp (P.prod
    ((S.comp P -
      Real.sqrt 2 • Q₁.comp Q).prod
      (Real.sqrt 2 • Q₂.comp Q)))

private theorem fibreUndo_graph (k : ℂ) (u : CD) :
    fibreUndo k (fibreGraphMap k u) = recoverDomainPair (inclC u, commonLp u, occLp u) := by
  rw [graphMap_eq]
  change recoverDomainPair (inclC u,
    (shiftCLM k).compLpL 2 ν (inclC u) - Real.sqrt 2 • (derivativeWeight • fibreTag k u),
    Real.sqrt 2 • (derivativeWeight • occFieldCLM u)) = _
  rw [smul_smul, smul_smul]
  have h : Real.sqrt 2 * derivativeWeight = 1 := mul_inv_cancel₀ (by positivity)
  rw [h, one_smul, one_smul]
  congr 1
  rw [tag_eq]
  simp only [tagLp, sub_sub_cancel]
  rfl

private theorem fibreGraph_antilipschitz (k : ℂ) :
    AntilipschitzWith ‖fibreUndo k‖₊ (fibreGraphMap k) := by
  apply ContinuousLinearMap.antilipschitz_of_bound
  intro u
  rw [← norm_recoverDomainPair u, ← fibreUndo_graph k u]
  exact (fibreUndo k).le_opNorm _

private abbrev fibreGraph (k : ℂ) : Submodule ℝ FibreHilbert := (fibreGraphMap k).range

private theorem fibreGraph_closed (k : ℂ) : IsClosed (fibreGraph k : Set FibreHilbert) :=
  (fibreGraph_antilipschitz k).isClosed_range (fibreGraphMap k).uniformContinuous

private instance (k : ℂ) : CompleteSpace (fibreGraph k) :=
  (fibreGraph_closed k).completeSpace_coe

local instance (k : ℂ) : InnerProductSpace ℝ (fibreGraph k) :=
  Submodule.innerProductSpace (fibreGraph k)

private def graphRep (k : ℂ) (u : CD) : fibreGraph k :=
  ⟨fibreGraphMap k u, ⟨u, rfl⟩⟩

private theorem graphRep_injective (k : ℂ) : Function.Injective (graphRep k) :=
  fun _ _ h => (fibreGraph_antilipschitz k).injective
    (congrArg (fun z : fibreGraph k => z.val) h)

private theorem graphRep_surjective (k : ℂ) : Function.Surjective (graphRep k) := by
  intro z
  obtain ⟨u, hu⟩ := z.property
  exact ⟨u, Subtype.ext hu⟩

private def graphValue (k : ℂ) : fibreGraph k →L[ℝ] CV :=
  (WithLp.fstL 2 ℝ CV (WithLp 2 (TagSlot × OccSlot))).comp (fibreGraph k).subtypeL

private theorem graphValue_coord (k : ℂ) (u : CD) :
    graphValue k (graphRep k u) = inclC u := rfl

private def graphDerivative (k : ℂ) : fibreGraph k →L[ℝ] WithLp 2 (TagSlot × OccSlot) :=
  (WithLp.sndL 2 ℝ CV (WithLp 2 (TagSlot × OccSlot))).comp (fibreGraph k).subtypeL

private def tiltedClosedForm (k : ℂ) : ClosedForm CV (fibreGraph k) where
  incl := graphValue k
  injective := by
    intro x y h
    obtain ⟨u, rfl⟩ := graphRep_surjective k x
    obtain ⟨v, rfl⟩ := graphRep_surjective k y
    exact congrArg (graphRep k) (incl_injective h)
  dense := by
    intro f
    apply closure_mono _ (fibreIncl_dense f)
    rintro _ ⟨u, rfl⟩
    exact ⟨graphRep k u, rfl⟩
  energy := ContinuousLinearMap.toLinearMap₁₂
    ((innerSL ℝ).bilinearComp (graphDerivative k) (graphDerivative k))
  nonneg := by
    intro x
    exact real_inner_self_nonneg (x := graphDerivative k x)
  graph_inner := by
    intro u v
    change inner ℝ (u.val : FibreHilbert) v.val =
      inner ℝ (graphValue k u) (graphValue k v) +
      inner ℝ (graphDerivative k u) (graphDerivative k v)
    rw [WithLp.prod_inner_apply]
    rfl

private theorem tilted_energy (k : ℂ) (v u : CD) :
    (tiltedClosedForm k).energy (graphRep k u) (graphRep k v) =
      (fibreEnergy k v u).re := by
  rw [fibreEnergy_slots]
  change inner ℝ (WithLp.toLp 2
    (derivativeWeight • fibreTag k u, derivativeWeight • occFieldCLM u))
    (WithLp.toLp 2 (derivativeWeight • fibreTag k v, derivativeWeight • occFieldCLM v)) = _
  rw [WithLp.prod_inner_apply]
  simp only [real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc derivativeWeight, derivativeWeight_mul, realSlot_inner]
  change (1 / 2 : ℝ) * (inner ℂ (fibreTag k u) (fibreTag k v)).re +
    (1 / 2 : ℝ) * (inner ℂ (occFieldCLM u) (occFieldCLM v)).re = _
  rw [complex_inner_re_comm (fibreTag k u) (fibreTag k v),
    complex_inner_re_comm (occFieldCLM u) (occFieldCLM v)]
  norm_num [Complex.mul_re]
  ring

private def fibreSolve (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) : CD :=
  (graphRep_surjective k ((tiltedClosedForm k).solve r hr f)).choose

private theorem fibreSolve_rep (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) :
    graphRep k (fibreSolve k r hr f) = (tiltedClosedForm k).solve r hr f :=
  (graphRep_surjective k ((tiltedClosedForm k).solve r hr f)).choose_spec

private theorem fibreSolve_re (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) (v : CD) :
    r * (inner ℂ (inclC v) (inclC (fibreSolve k r hr f))).re +
      (fibreEnergy k v (fibreSolve k r hr f)).re = (inner ℂ (inclC v) f).re := by
  have h := (tiltedClosedForm k).solve_spec r hr f (graphRep k v)
  rw [← fibreSolve_rep k r hr f, tilted_energy] at h
  change (fibreEnergy k v (fibreSolve k r hr f)).re +
    r * inner ℝ (inclC (fibreSolve k r hr f)) (inclC v) = inner ℝ f (inclC v) at h
  simp only [realCV_inner] at h
  rwa [add_comm, complex_inner_re_comm (inclC (fibreSolve k r hr f)), complex_inner_re_comm f] at h

private theorem energy_scale_left (k c : ℂ) (v u : CD) :
    fibreEnergy k (fibreScale c v) u = star c * fibreEnergy k v u := by
  simp only [fibreEnergy_slots, tag_scale, occ_scale, inner_smul_left]
  change _ = (starRingEnd ℂ) c * _
  ring

private theorem energy_scale_right (k c : ℂ) (v u : CD) :
    fibreEnergy k v (fibreScale c u) = c * fibreEnergy k v u := by
  simp only [fibreEnergy_slots, tag_scale, occ_scale, inner_smul_right]
  ring

private theorem fibreSolve_spec (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) (v : CD) :
    (r : ℂ) * inner ℂ (inclC v) (inclC (fibreSolve k r hr f)) +
      fibreEnergy k v (fibreSolve k r hr f) = inner ℂ (inclC v) f := by
  have hre := fibreSolve_re k r hr f v
  have him := fibreSolve_re k r hr f (fibreScale Complex.I v)
  rw [incl_scale, inner_smul_left, inner_smul_left, energy_scale_left] at him
  simp only [Complex.star_def, Complex.conj_I, Complex.neg_re,
    Complex.I_re, Complex.I_im, Complex.mul_re, zero_mul, zero_sub,
    neg_mul, neg_neg] at him
  exact Complex.ext (by simpa [Complex.mul_re] using hre) (by simpa [Complex.mul_im] using him)

private theorem fibreSolve_unique (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) {u : CD}
    (h : ∀ v : CD, (r : ℂ) * inner ℂ (inclC v) (inclC u) + fibreEnergy k v u =
        inner ℂ (inclC v) f) : u = fibreSolve k r hr f := by
  apply graphRep_injective k
  rw [fibreSolve_rep]
  apply (tiltedClosedForm k).solve_unique hr
  intro v
  obtain ⟨v, rfl⟩ := graphRep_surjective k v
  rw [tilted_energy]
  change (fibreEnergy k v u).re + r * inner ℝ (inclC u) (inclC v) =
    inner ℝ f (inclC v)
  simp only [realCV_inner]
  rw [add_comm, complex_inner_re_comm (inclC u), complex_inner_re_comm f]
  simpa [Complex.mul_re] using congrArg Complex.re (h v)

private theorem fibreSolve_scale (k : ℂ) (r : ℝ) (hr : 0 < r) (c : ℂ) (f : CV) :
    fibreSolve k r hr (c • f) = fibreScale c (fibreSolve k r hr f) := by
  symm
  apply fibreSolve_unique
  intro v
  simp only [incl_scale, inner_smul_right, energy_scale_right]
  rw [mul_left_comm (r : ℂ) c, ← mul_add, fibreSolve_spec]

private theorem tilted_resolvent_value (k : ℂ) (r : ℝ) (hr : 0 < r) (g : CV) :
    (tiltedClosedForm k).resolvent r hr g = inclC (fibreSolve k r hr g) := by
  have h := congrArg (graphValue k) (fibreSolve_rep k r hr g)
  rw [graphValue_coord] at h
  exact h.symm

private theorem tilted_resolvent_scale (k : ℂ) (r : ℝ) (hr : 0 < r) (c : ℂ) (f : CV) :
    (tiltedClosedForm k).resolvent r hr (c • f) = c • (tiltedClosedForm k).resolvent r hr f := by
  rw [tilted_resolvent_value, tilted_resolvent_value, fibreSolve_scale, incl_scale]

private theorem semigroup_scale_of_resolvent {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : ClosedForm CV G)
    (hR : ∀ (r : ℝ) (hr : 0 < r) (c : ℂ) (x : CV), F.resolvent r hr (c • x) = c • F.resolvent r hr x)
    (t : ℝ≥0) (c : ℂ) (x : CV) : F.semigroup t (c • x) = c • F.semigroup t x := by
  let L : CV →L[ℝ] CV := c • ContinuousLinearMap.id ℝ CV
  have hc (r : ℝ) (hr : 0 < r) : Commute L (F.resolvent r hr) :=
    ContinuousLinearMap.ext fun y => (hR r hr c y).symm
  have hsmul (a : ℝ) (T : CV →L[ℝ] CV) (h : Commute L T) : Commute L (a • T) := by
    apply ContinuousLinearMap.ext
    intro y
    change L (a • T y) = a • T (L y)
    rw [map_smul]
    exact congrArg (fun z : CV => a • z)
      (congrArg (fun (S : CV →L[ℝ] CV) => S y) h.eq)
  have hA (n : ℕ) : Commute L (F.approx n t) := by
    unfold ClosedForm.approx ClosedForm.generator ClosedForm.J
    have h : Commute L ((t : ℝ) • (((n : ℝ) + 1) •
        ((((n : ℝ) + 1) • F.resolvent ((n : ℝ) + 1) (by positivity)) - 1))) :=
      hsmul _ _ (hsmul _ _ ((hsmul _ _ (hc _ _)).sub_right (Commute.one_right _)))
    exact h.exp_right
  have he (n : ℕ) : F.approx n t (c • x) = L (F.approx n t x) :=
    (congrArg (fun (T : CV →L[ℝ] CV) => T x) (hA n).eq).symm
  exact tendsto_nhds_unique ((F.tendsto_approx t (c • x)).congr he)
    (L.continuous.continuousAt.tendsto.comp (F.tendsto_approx t x))

private def complexLift (T : CV →L[ℝ] CV) (h : ∀ c : ℂ, ∀ x, T (c • x) = c • T x) :
    CV →L[ℂ] CV where
  toFun := T
  map_add' := T.map_add
  map_smul' := h
  cont := T.continuous

/-- Canonical fibres, with the Hilbert norm of the shifted graph at each frequency. -/
def fibreData : FibreData where
  resolvent k r hr := complexLift ((tiltedClosedForm k).resolvent r hr)
    (tilted_resolvent_scale k r hr)
  semigroup k t := complexLift ((tiltedClosedForm k).semigroup t)
    (fun c x => semigroup_scale_of_resolvent (tiltedClosedForm k) (tilted_resolvent_scale k) t c x)

theorem fibreData_resolvent_spec (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) :
    ∃! u : CD, fibreData.resolvent k r hr f = inclC u ∧ ∀ v : CD,
      (r : ℂ) * inner ℂ (inclC v) (inclC u) + fibreEnergy k v u =
        inner ℂ (inclC v) f := by
  refine ⟨fibreSolve k r hr f, ⟨?_, fibreSolve_spec k r hr f⟩, fun _ h => fibreSolve_unique k r hr f h.2⟩
  exact tilted_resolvent_value k r hr f

theorem ginInf_fibrePin : FibrePin fibreData := by
  refine ⟨fun k r hr f => (fibreData_resolvent_spec k r hr f).exists, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    apply ContinuousLinearMap.ext
    intro f
    change (tiltedClosedForm k).semigroup 0 f = f
    rw [(tiltedClosedForm k).semigroup_zero]
    rfl
  · intro k s t
    apply ContinuousLinearMap.ext
    intro f
    change (tiltedClosedForm k).semigroup (s + t) f =
      (tiltedClosedForm k).semigroup s ((tiltedClosedForm k).semigroup t f)
    rw [(tiltedClosedForm k).semigroup_add]
    rfl
  · exact fun k t f => (tiltedClosedForm k).semigroup_bound t f
  · exact fun k f => (tiltedClosedForm k).semigroup_continuous f
  · exact fun k _ hr f => ((tiltedClosedForm k).laplace_semigroup hr f).symm

private theorem shiftCLM_coords (k z : ℂ) :
    shiftCLM k z = k.re • shiftCLM 1 z + k.im • shiftCLM Complex.I z := by
  simp only [shiftCLM_apply]
  ext j
  fin_cases j <;> (simp [freqShift, Complex.real_smul]; ring)

private theorem shiftedField_coords (k : ℂ) :
    shiftedFieldCLM k =
      k.re • shiftedFieldCLM 1 + k.im • shiftedFieldCLM Complex.I := by
  apply ContinuousLinearMap.ext
  intro u
  let x := inclC u
  change (shiftCLM k).compLpL 2 ν x =
    k.re • (shiftCLM 1).compLpL 2 ν x + k.im • (shiftCLM Complex.I).compLpL 2 ν x
  apply Lp.ext
  filter_upwards [(shiftCLM k).coeFn_compLpL x, (shiftCLM 1).coeFn_compLpL x,
    (shiftCLM Complex.I).coeFn_compLpL x,
    Lp.coeFn_add (k.re • (shiftCLM 1).compLpL 2 ν x)
      (k.im • (shiftCLM Complex.I).compLpL 2 ν x),
    Lp.coeFn_smul k.re ((shiftCLM 1).compLpL 2 ν x),
    Lp.coeFn_smul k.im ((shiftCLM Complex.I).compLpL 2 ν x)] with η hk h₁ h₂ ha hr hi
  rw [hk, ha, Pi.add_apply, hr, hi, Pi.smul_apply, Pi.smul_apply, h₁, h₂]
  exact shiftCLM_coords k (x η)

private theorem continuous_fibreTag : Continuous fibreTag := by
  change Continuous (fun k => shiftedFieldCLM k - commonFieldCLM)
  have h : Continuous (fun k : ℂ => k.re • shiftedFieldCLM 1 +
      k.im • shiftedFieldCLM Complex.I - commonFieldCLM) :=
    ((Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)).sub continuous_const
  convert h using 1
  ext1 k
  exact congrArg (fun A => A - commonFieldCLM) (shiftedField_coords k)

private def fixedForm (r : ℝ) (k : ℂ) : CD →L[ℝ] CD →L[ℝ] ℝ :=
  r • (innerSL ℝ).bilinearComp inclFieldCLM inclFieldCLM +
    (1 / 2 : ℝ) • ((innerSL ℝ).bilinearComp (fibreTag k) (fibreTag k) +
      (innerSL ℝ).bilinearComp occFieldCLM occFieldCLM)

private theorem fixedForm_apply (r : ℝ) (k : ℂ) (u v : CD) :
    fixedForm r k u v =
      r * (inner ℂ (inclC v) (inclC u)).re + (fibreEnergy k v u).re := by
  rw [fibreEnergy_slots]
  change r * inner ℝ (inclC u) (inclC v) +
    (1 / 2 : ℝ) * (inner ℝ (fibreTag k u) (fibreTag k v) +
      inner ℝ (occFieldCLM u) (occFieldCLM v)) = _
  simp only [realCV_inner, realSlot_inner]
  rw [complex_inner_re_comm (inclC u), complex_inner_re_comm (fibreTag k u), complex_inner_re_comm (occFieldCLM u)]
  norm_num [Complex.mul_re]

private theorem fibreGraphMap_norm (k : ℂ) (u : CD) :
    ‖fibreGraphMap k u‖ ^ 2 = ‖inclC u‖ ^ 2 + (fibreEnergy k u u).re := by
  have h := (tiltedClosedForm k).graph_norm_sq (graphRep k u)
  rw [tilted_energy] at h
  exact h

private theorem fibreEnergy_self (k : ℂ) (u : CD) :
    (fibreEnergy k u u).re =
      (1 / 2 : ℝ) * (‖fibreTag k u‖ ^ 2 + ‖occFieldCLM u‖ ^ 2) := by
  rw [fibreEnergy_slots]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.mul_re, Complex.add_re, complex_inner_self_re, complex_inner_self_re]
  simp

private theorem fixedForm_coercive (r : ℝ) (hr : 0 < r) (k : ℂ) :
    IsCoercive (fixedForm r k) := by
  let C := ‖fibreUndo k‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 r / C^2, div_pos (lt_min zero_lt_one hr) (sq_pos_of_pos hC), fun u => ?_⟩
  have hu : ‖u‖ ≤ C * ‖fibreGraphMap k u‖ := by
    rw [← norm_recoverDomainPair u, ← fibreUndo_graph k u]
    refine ((fibreUndo k).le_opNorm _).trans ?_
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hs : ‖u‖^2 ≤ C^2 * ‖fibreGraphMap k u‖^2 := by
    rw [← mul_pow]
    gcongr
  have he : 0 ≤ (fibreEnergy k u u).re := by rw [fibreEnergy_self]; positivity
  rw [fixedForm_apply, complex_inner_self_re, mul_assoc, ← sq]
  calc
    min 1 r / C ^ 2 * ‖u‖ ^ 2 ≤
        min 1 r / C ^ 2 * (C^2 * ‖fibreGraphMap k u‖^2) := by gcongr
    _ = min 1 r * ‖fibreGraphMap k u‖^2 := by field_simp
    _ ≤ r * ‖inclC u‖ ^ 2 + (fibreEnergy k u u).re := by
      rw [fibreGraphMap_norm, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (mul_le_of_le_one_left he (min_le_left _ _))

private def inclAdjoint : CV →L[ℝ] CD :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := CD) (F := CV) inclFieldCLM

private theorem continuous_bilinear_pullback {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) {A : ℂ → E →L[ℝ] H} (hA : Continuous A) :
    Continuous (fun k => B.bilinearComp (A k) (A k)) := by
  let flip₁ : (E →L[ℝ] H →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (H →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.flipₗᵢ ℝ E H ℝ
  let flip₂ : (E →L[ℝ] E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  have hB : Continuous (fun k => B.comp (A k)) := hA.const_clm_comp B
  have hflip : Continuous (fun k => flip₁ (B.comp (A k))) := flip₁.continuous.comp hB
  exact flip₂.continuous.comp (hflip.clm_comp hA)

private theorem continuous_fixedForm (r : ℝ) : Continuous (fixedForm r) := by
  have htag := continuous_bilinear_pullback (E := CD) (H := TagSlot)
    (innerSL ℝ) (A := fibreTag) continuous_fibreTag
  have hocc : Continuous (fun _ : ℂ => (innerSL ℝ).bilinearComp occFieldCLM occFieldCLM) :=
    continuous_const
  have hval : Continuous (fun _ : ℂ => r • (innerSL ℝ).bilinearComp inclFieldCLM inclFieldCLM) :=
    continuous_const
  exact hval.add ((htag.add hocc).const_smul (1 / 2 : ℝ))

private def coerciveUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (h : IsCoercive B) : (E →L[ℝ] E)ˣ :=
  h.continuousLinearEquivOfBilin.toUnit

private theorem coerciveUnit_val {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (h : IsCoercive B) :
    (coerciveUnit B h : E →L[ℝ] E) = continuousLinearMapOfBilin (𝕜 := ℝ) (E := E) B :=
  rfl

private theorem coerciveUnit_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (h : IsCoercive B) (x : E) :
    Ring.inverse (continuousLinearMapOfBilin (𝕜 := ℝ) (E := E) B) x =
      h.continuousLinearEquivOfBilin.symm x := by
  rw [← coerciveUnit_val B h, Ring.inverse_unit]
  rfl

private theorem continuous_bilinInverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {B : ℂ → E →L[ℝ] E →L[ℝ] ℝ}
    (hc : Continuous B) (hB : ∀ k, IsCoercive (B k)) :
    Continuous (fun p : ℂ × E => (hB p.1).continuousLinearEquivOfBilin.symm p.2) := by
  let R : (E →L[ℝ] ℝ) →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun k => continuousLinearMapOfBilin (𝕜 := ℝ) (E := E) (B k)
  have hL : Continuous L := hc.const_clm_comp R
  have hi : Continuous (fun k => Ring.inverse (L k)) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    let U := coerciveUnit (B k) (hB k)
    have hU : (U : E →L[ℝ] E) = L k := coerciveUnit_val _ _
    have hAt : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (L k) :=
      hU ▸ NormedRing.inverse_continuousAt U
    exact hAt.comp hL.continuousAt
  have hp : Continuous (fun p : ℂ × E => Ring.inverse (L p.1) p.2) :=
    (hi.comp continuous_fst).clm_apply continuous_snd
  exact hp.congr fun p => coerciveUnit_inverse (B p.1) (hB p.1) p.2

private theorem eq_bilinSolve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B) (x y : E)
    (h : ∀ v, B x v = inner ℝ y v) :
    x = hB.continuousLinearEquivOfBilin.symm y := by
  apply hB.continuousLinearEquivOfBilin.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (hB.unique_continuousLinearEquivOfBilin fun v => (h v).symm).symm

private theorem fibreSolve_fixed (r : ℝ) (hr : 0 < r) (k : ℂ) (f : CV) :
    fibreSolve k r hr f =
      (fixedForm_coercive r hr k).continuousLinearEquivOfBilin.symm (inclAdjoint f) := by
  apply eq_bilinSolve (E := CD)
  intro v
  rw [fixedForm_apply, inclAdjoint, ContinuousLinearMap.adjoint_inner_left]
  change _ = inner ℝ f (inclC v)
  rw [realCV_inner]
  exact (fibreSolve_re k r hr f v).trans (complex_inner_re_comm (inclC v) f)

private theorem continuous_fibreSolve (r : ℝ) (hr : 0 < r) :
    Continuous (fun p : ℂ × CV => fibreSolve p.1 r hr p.2) := by
  have h := continuous_bilinInverse (E := CD) (B := fixedForm r) (continuous_fixedForm r)
    (fixedForm_coercive r hr)
  have hp : Continuous (fun p : ℂ × CV => (p.1, inclAdjoint p.2)) :=
    continuous_fst.prodMk (inclAdjoint.continuous.comp continuous_snd)
  exact (h.comp hp).congr fun p => (fibreSolve_fixed r hr p.1 p.2).symm

private theorem continuous_leftSection {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (F : A × B → C) (hF : Continuous F) (b : B) : Continuous (fun a => F (a,b)) :=
  hF.comp (continuous_id.prodMk continuous_const)

theorem ginInf_fibreFrequencyContinuity (r : ℝ) (hr : 0 < r) (f j : CV) :
    Continuous (fun k => inner ℂ f (fibreData.resolvent k r hr j)) := by
  have h (k : ℂ) : fibreData.resolvent k r hr j = inclC (fibreSolve k r hr j) :=
    tilted_resolvent_value k r hr j
  simp only [h]
  have hu := continuous_leftSection (A := ℂ) (B := CV) (C := CD)
    (fun p => fibreSolve p.1 r hr p.2) (continuous_fibreSolve r hr) j
  have hv : Continuous (fun k => inclC (fibreSolve k r hr j)) := inclFieldCLM.continuous.comp hu
  exact continuous_const.inner hv

private theorem fibreSolve_value_bound (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) :
    ‖inclC (fibreSolve k r hr f)‖ ≤ r⁻¹ * ‖f‖ := by
  rw [← tilted_resolvent_value]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using (tiltedClosedForm k).resolvent_bound r hr f)

private theorem fibreSolve_gradient_bound (k : ℂ) (r : ℝ) (hr : 0 < r) (f : CV) :
    ‖fibreTag k (fibreSolve k r hr f)‖ ≤ Real.sqrt (2 / r) * ‖f‖ ∧
      ‖occFieldCLM (fibreSolve k r hr f)‖ ≤ Real.sqrt (2 / r) * ‖f‖ := by
  let u := fibreSolve k r hr f
  let a := ‖fibreTag k u‖
  let b := ‖occFieldCLM u‖
  have h := fibreSolve_re k r hr f u
  rw [fibreEnergy_self, complex_inner_self_re] at h
  have hle : (inner ℂ (inclC u) f).re ≤ r⁻¹ * ‖f‖ * ‖f‖ :=
    (re_inner_le_norm (𝕜 := ℂ) (inclC u) f).trans
    (mul_le_mul_of_nonneg_right (fibreSolve_value_bound k r hr f) (norm_nonneg f))
  have h₀ : 0 ≤ r * ‖inclC u‖^2 := by positivity
  have h₁ : ((Real.sqrt (2 / r)) * ‖f‖) ^ 2 = (2 / r) * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hab : a ^ 2 + b ^ 2 ≤ (2 / r) * ‖f‖ ^ 2 := by
    change r * ‖inclC u‖^2 + 1/2 * (a^2+b^2) = _ at h
    have hmain : (1/2 : ℝ) * (a^2+b^2) ≤ r⁻¹ * ‖f‖ * ‖f‖ := by
      linarith only [h, hle, h₀]
    calc
      a^2 + b^2 = 2 * ((1/2 : ℝ) * (a^2+b^2)) := by ring
      _ ≤ 2 * (r⁻¹ * ‖f‖ * ‖f‖) := mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hn : 0 ≤ Real.sqrt (2 / r) * ‖f‖ := by positivity
  constructor
  · change a ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) hn).mp
    linarith only [hab, h₁, sq_nonneg b]
  · change b ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) hn).mp
    linarith only [hab, h₁, sq_nonneg a]

private def fibreSolutionField (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) (ξ : ℂ) : CD :=
  fibreSolve (angular ξ) r hr (F ξ)

private theorem continuous_angular : Continuous angular :=
  (continuous_id : Continuous (id : ℂ → ℂ)).const_smul (2 * Real.pi)

private theorem measurable_apply_pair {E H G : Type*}
    [TopologicalSpace E] [TopologicalSpace H] [TopologicalSpace G]
    (S : E × H → G) (hS : Continuous S) (a : ℂ → E) (b : ℂ → H)
    (ha : AEStronglyMeasurable a tag) (hb : AEStronglyMeasurable b tag) :
    AEStronglyMeasurable (fun ξ => S (a ξ, b ξ)) tag :=
  hS.comp_aestronglyMeasurable (ha.prodMk hb)

private theorem fibreSolutionField_measurable (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    AEStronglyMeasurable (fibreSolutionField r hr F) tag := by
  let S : ℂ × CV → CD := fun p => fibreSolve p.1 r hr p.2
  have hS : Continuous S := continuous_fibreSolve r hr
  have hk : AEStronglyMeasurable angular tag := continuous_angular.aestronglyMeasurable
  have hF : AEStronglyMeasurable (fun ξ => F ξ) tag := Lp.aestronglyMeasurable F
  exact measurable_apply_pair (E := ℂ) (H := CV) (G := CD) S hS angular (fun ξ => F ξ) hk hF

private theorem fibreSolution_value_memLp (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    MemLp (fun ξ => inclC (fibreSolutionField r hr F ξ)) 2 tag := by
  have huv := inclFieldCLM.continuous.comp_aestronglyMeasurable (fibreSolutionField_measurable r hr F)
  exact ((Lp.memLp F).norm.const_mul r⁻¹).mono' huv
    (.of_forall fun ξ => fibreSolve_value_bound (angular ξ) r hr (F ξ))

private theorem continuous_apply_pair {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : ℂ → E →L[ℝ] H) (hA : Continuous A) : Continuous (fun p : ℂ × E => A p.1 p.2) :=
  (hA.comp continuous_fst).clm_apply continuous_snd

private theorem fibreSolution_tag_measurable (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    AEStronglyMeasurable (fun ξ => fibreTag (angular ξ) (fibreSolutionField r hr F ξ)) tag := by
  let G : ℂ × CD → TagSlot := fun p => fibreTag p.1 p.2
  have hG : Continuous G := continuous_apply_pair (E := CD) (H := TagSlot) fibreTag continuous_fibreTag
  have hk : AEStronglyMeasurable angular tag := continuous_angular.aestronglyMeasurable
  exact measurable_apply_pair (E := ℂ) (H := CD) (G := TagSlot) G hG angular
    (fibreSolutionField r hr F) hk (fibreSolutionField_measurable r hr F)

private theorem fibreSolution_tag_memLp (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    MemLp (fun ξ => fibreTag (angular ξ) (fibreSolutionField r hr F ξ)) 2 tag :=
  ((Lp.memLp F).norm.const_mul (Real.sqrt (2 / r))).mono'
    (fibreSolution_tag_measurable r hr F)
    (.of_forall fun ξ => (fibreSolve_gradient_bound (angular ξ) r hr (F ξ)).1)

private theorem fibreSolution_occ_memLp (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    MemLp (fun ξ => occFieldCLM (fibreSolutionField r hr F ξ)) 2 tag := by
  have huz := occFieldCLM.continuous.comp_aestronglyMeasurable (fibreSolutionField_measurable r hr F)
  exact ((Lp.memLp F).norm.const_mul (Real.sqrt (2 / r))).mono' huz
    (.of_forall fun ξ => (fibreSolve_gradient_bound (angular ξ) r hr (F ξ)).2)

/-- A measurable field of variational solutions has all three slots in the
frequency `L²` spaces, with bounds independent of frequency. -/
private theorem fibreSolution_slots (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag) :
    ∃ (f : Lp CV 2 tag) (b : Lp TagSlot 2 tag) (z : Lp OccSlot 2 tag),
      (∀ᵐ ξ ∂tag,
        f ξ = inclC (fibreSolve (angular ξ) r hr (F ξ)) ∧
        b ξ = fibreTag (angular ξ) (fibreSolve (angular ξ) r hr (F ξ)) ∧
        z ξ = occFieldCLM (fibreSolve (angular ξ) r hr (F ξ))) ∧
      FourierRange f b z := by
  let u := fibreSolutionField r hr F
  have hf := fibreSolution_value_memLp r hr F
  have hb := fibreSolution_tag_memLp r hr F
  have hz := fibreSolution_occ_memLp r hr F
  let f := hf.toLp _
  let b := hb.toLp _
  let z := hz.toLp _
  have heq : ∀ᵐ ξ ∂tag, f ξ = inclC (u ξ) ∧ b ξ = tagLp (angular ξ) (u ξ) ∧
      z ξ = occLp (u ξ) := by
    filter_upwards [hf.coeFn_toLp, hb.coeFn_toLp, hz.coeFn_toLp] with ξ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  exact ⟨f, b, z, heq, (fourierRange_iff_slots f b z).2
    ⟨u, fibreSolutionField_measurable r hr F, heq⟩⟩

open private spatialPack spatialPack_iff reassoc packVal_ae from Ginibre.Fluct.T2PartialFourierGraph
open private inner_parts rePart imPart complexifyReal complexifyReal_apply
  from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem packVal_inner_re {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (a b c d : Lp ℝ 2 m) :
    (inner ℂ (packVal m (a,b)) (packVal m (c,d))).re =
      inner ℝ a c + inner ℝ b d := by
  rw [inner_parts]
  simp only [rePart, imPart]
  rw [(splitPackVal m a b).1, (splitPackVal m a b).2,
    (splitPackVal m c d).1, (splitPackVal m c d).2]
  simp [Complex.mul_re]

private theorem packGrad_inner_re (a b c d : ℂ) :
    (inner ℂ (packGrad a b) (packGrad c d)).re = inner ℝ a c + inner ℝ b d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re, Complex.inner, Complex.inner]
  simp [packGrad, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem packLp_inner_re {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (a b c d : Lp ℂ 2 m) :
    (inner ℂ (packLp m (a,b)) (packLp m (c,d))).re =
      inner ℝ a c + inner ℝ b d := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  change Complex.reCLM (∫ x, inner ℂ (packLp m (a,b) x) (packLp m (c,d) x) ∂m) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (packLp m (a,b)) (packLp m (c,d))),
    ← integral_add (L2.integrable_inner a c) (L2.integrable_inner b d)]
  apply integral_congr_ae
  filter_upwards [packLp_ae m a b, packLp_ae m c d] with x h₁ h₂
  rw [h₁, h₂]
  exact packGrad_inner_re _ _ _ _

private def packedJoint (u v : JD) :=
  spatialPack (Ginibre.Dyn.CoupledForm.coupledTriple u, Ginibre.Dyn.CoupledForm.coupledTriple v)

private theorem rawJoint_iff_packed (f : Lp ℂ 2 M) (b : Lp Grad 2 M) (z : Lp Grad 2 (tag.prod νs)) :
    RawJointTriple f b z ↔ ∃ u v : JD, packedJoint u v = (f,b,z) := by
  change RawJointTriple (f,b,z).1 (f,b,z).2.1 (f,b,z).2.2 ↔ _
  rw [spatialPack_iff, ← Ginibre.Dyn.CoupledForm.coupledForm_graph]
  constructor
  · rintro ⟨q, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, h⟩
    exact ⟨u, v, (congrArg spatialPack (Prod.ext hu hv)).trans h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨_, ⟨mem_range_self _, mem_range_self _⟩, h⟩

private theorem integratedFibrePairing (U : FourierData) (r : ℝ) (u v s t : JD) :
    let q := packedJoint s t
    let p := packedJoint u v
    r * (inner ℂ (U.value q.1) (U.value p.1)).re +
      (1/2 : ℝ) * ((inner ℂ (U.mark q.2.1) (U.mark p.2.1)).re +
        (inner ℂ (U.rest q.2.2) (U.rest p.2.2)).re) =
      (JF.energy u s + r * inner ℝ (JF.incl u) (JF.incl s)) +
      (JF.energy v t + r * inner ℝ (JF.incl v) (JF.incl t)) := by
  dsimp only
  rw [U.value.inner_map_map (packedJoint s t).1 (packedJoint u v).1,
    U.mark.inner_map_map (packedJoint s t).2.1 (packedJoint u v).2.1,
    U.rest.inner_map_map (packedJoint s t).2.2 (packedJoint u v).2.2]
  change r * (inner ℂ (packVal M (JF.incl s, JF.incl t))
      (packVal M (JF.incl u, JF.incl v))).re +
    (1/2 : ℝ) * ((inner ℂ
      (packLp M (Ginibre.Dyn.CoupledForm.tagDer s, Ginibre.Dyn.CoupledForm.tagDer t))
      (packLp M (Ginibre.Dyn.CoupledForm.tagDer u, Ginibre.Dyn.CoupledForm.tagDer v))).re +
      (inner ℂ
      (packLp (tag.prod νs) (reassoc (Ginibre.Dyn.CoupledForm.otherDer s),
        reassoc (Ginibre.Dyn.CoupledForm.otherDer t)))
      (packLp (tag.prod νs) (reassoc (Ginibre.Dyn.CoupledForm.otherDer u),
        reassoc (Ginibre.Dyn.CoupledForm.otherDer v)))).re) = _
  rw [packVal_inner_re, packLp_inner_re, packLp_inner_re,
    reassoc.inner_map_map, reassoc.inner_map_map,
    Ginibre.Dyn.CoupledForm.coupledForm_energy_eq, Ginibre.Dyn.CoupledForm.coupledForm_energy_eq,
    real_inner_comm (JF.incl s), real_inner_comm (JF.incl t),
    real_inner_comm (Ginibre.Dyn.CoupledForm.tagDer s),
    real_inner_comm (Ginibre.Dyn.CoupledForm.tagDer t),
    real_inner_comm (Ginibre.Dyn.CoupledForm.otherDer s),
    real_inner_comm (Ginibre.Dyn.CoupledForm.otherDer t)]
  ring

private theorem integratedFibreRhs (U : FourierData) (f : Lp ℂ 2 M) (s t : JD) :
    (inner ℂ (U.value (packedJoint s t).1) (U.value f)).re =
      inner ℝ (Complex.reCLM.compLpL 2 M f) (JF.incl s) +
      inner ℝ (Complex.imCLM.compLpL 2 M f) (JF.incl t) := by
  rw [U.value.inner_map_map (packedJoint s t).1 f]
  change (inner ℂ (packVal M (JF.incl s, JF.incl t)) f).re = _
  conv_lhs => rw [← embed_parts M f]
  change (inner ℂ (packVal M (JF.incl s, JF.incl t))
    (packVal M (Complex.reCLM.compLpL 2 M f, Complex.imCLM.compLpL 2 M f))).re = _
  rw [packVal_inner_re, real_inner_comm (JF.incl s), real_inner_comm (JF.incl t)]

private theorem integral_variational (r : ℝ) (hr : 0 < r) (F : Lp CV 2 tag)
    (f : Lp CV 2 tag) (b : Lp TagSlot 2 tag) (z : Lp OccSlot 2 tag)
    (h : ∀ᵐ ξ ∂tag,
      f ξ = inclC (fibreSolve (angular ξ) r hr (F ξ)) ∧
      b ξ = fibreTag (angular ξ) (fibreSolve (angular ξ) r hr (F ξ)) ∧
      z ξ = occFieldCLM (fibreSolve (angular ξ) r hr (F ξ)))
    (testF : Lp CV 2 tag) (testB : Lp TagSlot 2 tag) (testZ : Lp OccSlot 2 tag)
    (htest : FourierRange testF testB testZ) :
    (r : ℂ) * inner ℂ testF f + (1 / 2 : ℂ) * (inner ℂ testB b + inner ℂ testZ z) =
      inner ℂ testF F := by
  obtain ⟨v, _, hv⟩ := (fourierRange_iff_slots _ _ _).1 htest
  have hp : ∀ᵐ ξ ∂tag,
      (r : ℂ) * inner ℂ (testF ξ) (f ξ) +
        (1 / 2 : ℂ) * (inner ℂ (testB ξ) (b ξ) + inner ℂ (testZ ξ) (z ξ)) =
      inner ℂ (testF ξ) (F ξ) := by
    filter_upwards [h, hv] with ξ h₁ h₂
    rcases h₁ with ⟨hf, hb, hz⟩
    rcases h₂ with ⟨hf', hb', hz'⟩
    have ho : occLp (v ξ) = occFieldCLM (v ξ) := rfl
    rw [hf, hb, hz, hf', hb', hz', ← tag_eq, ho]
    simpa only [fibreEnergy_slots] using fibreSolve_spec (angular ξ) r hr (F ξ) (v ξ)
  simp only [L2.inner_def (μ := tag)]
  have hF := L2.integrable_inner (𝕜 := ℂ) testF f
  have hB := L2.integrable_inner (𝕜 := ℂ) testB b
  have hZ := L2.integrable_inner (𝕜 := ℂ) testZ z
  conv_lhs =>
    rw [← integral_add hB hZ]
    simp only [← smul_eq_mul]
    rw [← integral_smul, ← integral_smul]
  let a : ℂ → ℂ := fun x => inner ℂ (testF x) (f x)
  let b' : ℂ → ℂ := fun x => inner ℂ (testB x) (b x)
  let c : ℂ → ℂ := fun x => inner ℂ (testZ x) (z x)
  change (∫ x, (r : ℂ) * a x ∂tag) + (∫ x, (1/2 : ℂ) * (b' x + c x) ∂tag) = _
  have ha : Integrable (fun x => (r : ℂ) * a x) tag := hF.const_mul _
  have hbc : Integrable (fun x => (1/2 : ℂ) * (b' x + c x)) tag := (hB.add hZ).const_mul _
  rw [← integral_add ha hbc]
  exact integral_congr_ae hp

/-- Partial Fourier transformation decomposes the actual coupled resolvent
into the canonical variational fibres for every positive resolvent rate. -/
theorem ginInf_f1JointResolvent : F1JointResolvent fourierData fibreData := by
  intro r hr f
  let U := fourierData
  have hU : F1PartialFourierClosure U := t2PartialFourierClosure
  have hU := hU.2.2.2.2
  obtain ⟨F, B, Z, hslots, hRange⟩ := fibreSolution_slots r hr (U.value f)
  have hRaw : RawJointTriple (U.value.symm F) (U.mark.symm B) (U.rest.symm Z) := by
    apply (hU _ _ _).2
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hRange
  obtain ⟨u, v, huv⟩ := (rawJoint_iff_packed _ _ _).1 hRaw
  have hF : U.value (packedJoint u v).1 = F := by rw [huv]; exact U.value.apply_symm_apply F
  have hB : U.mark (packedJoint u v).2.1 = B := by rw [huv]; exact U.mark.apply_symm_apply B
  have hZ : U.rest (packedJoint u v).2.2 = Z := by rw [huv]; exact U.rest.apply_symm_apply Z
  have hvar (s t : JD) :
      (JF.energy u s + r * inner ℝ (JF.incl u) (JF.incl s)) +
        (JF.energy v t + r * inner ℝ (JF.incl v) (JF.incl t)) =
      inner ℝ (Complex.reCLM.compLpL 2 M f) (JF.incl s) +
        inner ℝ (Complex.imCLM.compLpL 2 M f) (JF.incl t) := by
    have hTest :=
      (hU (packedJoint s t).1 (packedJoint s t).2.1 (packedJoint s t).2.2).1
        ((rawJoint_iff_packed _ _ _).2 ⟨s, t, by simp⟩)
    have h := integral_variational r hr (U.value f) F B Z hslots _ _ _ hTest
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp only [hhalf, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    rw [← integratedFibrePairing U r u v s t, ← integratedFibreRhs U f s t]
    rw [hF, hB, hZ]
    exact hre
  have hu : u = JF.solve r hr (Complex.reCLM.compLpL 2 M f) :=
    JF.solve_unique hr fun s => by simpa using hvar s 0
  have hv : v = JF.solve r hr (Complex.imCLM.compLpL 2 M f) :=
    JF.solve_unique hr fun t => by simpa using hvar 0 t
  have he : (packedJoint u v).1 = complexify M (JF.resolvent r hr) f := by
    change packVal M (JF.incl u, JF.incl v) = _
    rw [hu, hv]
    change _ = complexifyReal M (JF.resolvent r hr) f
    rw [complexifyReal_apply]
    rfl
  change ∀ᵐ ξ ∂tag, U.value (complexify M (JF.resolvent r hr) f) ξ =
    fibreData.resolvent (angular ξ) r hr (U.value f ξ)
  rw [← he, hF]
  filter_upwards [hslots] with ξ hx
  exact hx.1.trans (tilted_resolvent_value (angular ξ) r hr (U.value f ξ)).symm

end Ginibre.Fluct.T2
