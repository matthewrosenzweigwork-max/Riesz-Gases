import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.PalmReflectionDensity
import Ginibre.Dirichlet.ScalarLaplaceUniqueness

/-! The Palm spectral and density identifications for the T2 contracts. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal RealInnerProductSpace ComplexInnerProductSpace Topology
open Ginibre.ConfSpace
open Ginibre.Dyn
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.BoundedResolventSpectrum
open Ginibre.Fluct.T2.Core
open RelativeForm (V)
open PalmVarianceCoefficient (squareRootValue zeta_mem_graph zeta_orthogonal)
open Palm (rotateRelative orthogonalPullback_value orthogonalPullback_commonDer orthogonalPullback_occDer)
open GinibrePalmRot

def specMeasure (e : ℂ) : Measure ℝ := Ginibre.Dyn.PalmVarianceCoefficient.sigma e
def invRateMoment (e : ℂ) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal r⁻¹ ∂(specMeasure e).restrict (Ioi 0)
def c : ℝ := (invRateMoment 1).toReal

/-- Every witness of the closed physical E4 endpoint has the canonical half-inverse
vector and its scalar rate measure. T2PalmPins must discharge this identification. -/
def E4WitnessPin : Prop :=
  ∀ (K : Ginibre.Dyn.RelativeForm.V →ₗ.[ℝ] Ginibre.Dyn.RelativeForm.V)
    (ζ : ℂ →ₗ[ℝ] Ginibre.Dyn.RelativeForm.V) (σ : ℂ → Measure ℝ),
    Ginibre.Dyn.VarianceT3.VarianceData RF K ζ σ →
    ζ = Ginibre.Dyn.PalmVarianceCoefficient.zeta ∧ σ = specMeasure

def Offset : Prop :=
  invRateMoment 1 < ⊤ ∧
  (∀ e : ℂ, ‖e‖ = 1 → invRateMoment e = invRateMoment 1) ∧
  Tendsto (fun t : ℝ≥0 => msd t - 2 * d * (t : ℝ)) atTop (𝓝 (4 * c))

def meanValue (u : D) : ℝ := ∫ η, RF.incl u η ∂ν

def Poisson (e : ℂ) (u : D) : Prop :=
  meanValue u = 0 ∧ ∀ j : D, RF.energy u j = inner ℝ (force e) (RF.incl j)

def occEnergy (u : D) (η : Conf) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖occ u (η,z)‖ ^ 2) ∂η.toMeasure
def gamma (u : D) (η : Conf) : ℝ := ‖common u η‖ ^ 2 + (occEnergy u η).toReal
def rateDensity (e : ℂ) (u : D) (η : Conf) : ℝ :=
  ‖e - common u η‖ ^ 2 + (occEnergy u η).toReal

def DensityPin (e : ℂ) (u : D) : Prop :=
  (∀ᵐ η ∂ν, occEnergy u η < ⊤) ∧ Integrable (rateDensity e u) ν ∧
  Measurable (rateDensity e u)

def DensityPinAll : Prop := ∀ (e : ℂ) (u : D), DensityPin e u

def RateMean : Prop :=
  ∀ (e : ℂ) (u : D), ‖e‖ = 1 → Poisson e u →
    DensityPin e u ∧ (∫ η, rateDensity e u η ∂ν) = d

private abbrev Jstar := RF.incl.adjoint
private abbrev Rone := resolventOne RF

private theorem incl_adjoint_eq (x : V) : RF.incl (Jstar x) = Rone x := by
  rw [Rone, resolventOne, resolvent_one_eq_incl_adjoint]
  rfl

section HalfRoot

variable (A : V →ₗ.[ℝ] V) (hA : HalfGraph RF A)

include hA

private theorem halfDomain (u : D) : RF.incl u ∈ A.domain := hA.1.choose u

private theorem halfRange : (A.domain : Set V) = range RF.incl :=
  hA.1.choose_spec.1

private theorem halfSymm (x y : A.domain) :
    inner ℝ (A x) (y : V) = inner ℝ (x : V) (A y) :=
  ((hA.2.2 (x : V) (A x)).mpr ⟨x, rfl, rfl⟩ y).symm

private def halfValue : D →L[ℝ] V :=
  LinearMap.mkContinuous
    (A.toFun.comp (RF.incl.toLinearMap.codRestrict A.domain (halfDomain A hA))) 1
    (fun u => by
      change ‖A ⟨RF.incl u, halfDomain A hA u⟩‖ ≤ 1 * ‖u‖
      have h := hA.1.choose_spec.2 u u
      rw [real_inner_self_eq_norm_sq] at h
      have hg := RF.graph_inner u u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h] at hg
      nlinarith [norm_nonneg (A ⟨RF.incl u, halfDomain A hA u⟩), norm_nonneg u,
        sq_nonneg ‖RF.incl u‖])

private theorem halfValue_apply (u : D) :
    halfValue A hA u = A ⟨RF.incl u, halfDomain A hA u⟩ := rfl

private theorem halfEnergy (u v : D) :
    RF.energy u v = inner ℝ (halfValue A hA u) (halfValue A hA v) :=
  hA.1.choose_spec.2 u v

private def boundedHalf : V →L[ℝ] V := (halfValue A hA).comp Jstar

private theorem boundedHalf_apply (x : V) :
    boundedHalf A hA x =
      A ⟨Rone x, (incl_adjoint_eq x) ▸ halfDomain A hA (Jstar x)⟩ := by
  change halfValue A hA (Jstar x) = _
  rw [halfValue_apply]
  congr 1
  exact Subtype.ext (incl_adjoint_eq x)

private theorem boundedHalf_square_graph (x : V) :
    (boundedHalf A hA x, x - Rone x) ∈ A.graph := by
  rw [LinearPMap.mem_graph_iff]
  apply (hA.2.2 _ _).mp
  intro w
  obtain ⟨v, hv⟩ : (w : V) ∈ range RF.incl :=
    halfRange A hA ▸ w.property
  have hw : halfValue A hA v = A w := by
    rw [halfValue_apply]
    congr 1
    exact Subtype.ext hv
  rw [← hw]
  change inner ℝ (halfValue A hA (Jstar x)) (halfValue A hA v) = _
  rw [← halfEnergy, ← hv, inner_sub_left, ← incl_adjoint_eq]
  have h := RF.graph_inner (Jstar x) v
  rw [ContinuousLinearMap.adjoint_inner_left] at h
  linarith only [h]

private theorem boundedHalf_comm_domain (x : A.domain) :
    boundedHalf A hA (x : V) = Rone (A x) := by
  obtain ⟨y, hy, hAy⟩ := (LinearPMap.mem_graph_iff A).mp (boundedHalf_square_graph A hA (x : V))
  change (y : V) = boundedHalf A hA (x : V) at hy
  change A y = (x : V) - Rone (x : V) at hAy
  obtain ⟨u, hu⟩ : (y : V) ∈ range RF.incl := halfRange A hA ▸ y.property
  have hval : halfValue A hA u = A y := by
    rw [halfValue_apply]
    congr 1
    exact Subtype.ext hu
  have hs : u = RF.solve 1 zero_lt_one (A x) := by
    apply RF.solve_unique zero_lt_one
    intro v
    rw [one_mul, halfEnergy A hA u v, hval, hAy, hu, hy, inner_sub_left]
    change inner ℝ (x : V) (halfValue A hA v) -
      inner ℝ (Rone (x : V)) (halfValue A hA v) + _ = _
    rw [boundedHalf_apply, halfValue_apply]
    have h₁ := halfSymm A hA x ⟨RF.incl v, halfDomain A hA v⟩
    have h₂ := halfSymm A hA
      ⟨Rone (x : V), (incl_adjoint_eq (x : V)) ▸ halfDomain A hA (Jstar (x : V))⟩
      ⟨RF.incl v, halfDomain A hA v⟩
    change inner ℝ (A x) (RF.incl v) =
      inner ℝ (x : V) (A ⟨RF.incl v, halfDomain A hA v⟩) at h₁
    change _ = inner ℝ (Rone (x : V)) (A ⟨RF.incl v, halfDomain A hA v⟩) at h₂
    rw [← h₁, ← h₂]
    ring
  rw [← hy, ← hu, hs]
  rfl

private theorem boundedHalf_sq :
    boundedHalf A hA * boundedHalf A hA = Rone - Rone * Rone := by
  ext1 x
  obtain ⟨y, hy, hAy⟩ := (LinearPMap.mem_graph_iff A).mp (boundedHalf_square_graph A hA x)
  change (y : V) = boundedHalf A hA x at hy
  change A y = x - Rone x at hAy
  change boundedHalf A hA (boundedHalf A hA x) = Rone x - Rone (Rone x)
  rw [← hy, boundedHalf_comm_domain A hA y, hAy, map_sub]

private theorem boundedHalf_positive : (boundedHalf A hA).IsPositive := by
  have hfirst (x y : V) : inner ℝ (boundedHalf A hA x) (Rone y) =
      inner ℝ (Rone x) (boundedHalf A hA y) := by
    rw [boundedHalf_apply A hA x, boundedHalf_apply A hA y]
    exact halfSymm A hA
      ⟨Rone x, (incl_adjoint_eq x) ▸ halfDomain A hA (Jstar x)⟩
      ⟨Rone y, (incl_adjoint_eq y) ▸ halfDomain A hA (Jstar y)⟩
  constructor
  · intro x y
    change inner ℝ (boundedHalf A hA x) y = inner ℝ x (boundedHalf A hA y)
    obtain ⟨u, hu, hau⟩ := (LinearPMap.mem_graph_iff A).mp (boundedHalf_square_graph A hA x)
    obtain ⟨v, hv, hav⟩ := (LinearPMap.mem_graph_iff A).mp (boundedHalf_square_graph A hA y)
    change (u : V) = boundedHalf A hA x at hu
    change (v : V) = boundedHalf A hA y at hv
    change A u = x - Rone x at hau
    change A v = y - Rone y at hav
    have hx : Rone x + A u = x := by rw [hau, add_sub_cancel]
    have hy : Rone y + A v = y := by rw [hav, add_sub_cancel]
    calc
      _ = inner ℝ (boundedHalf A hA x) (Rone y + A v) := by rw [hy]
      _ = inner ℝ (Rone x + A u) (boundedHalf A hA y) := by
        rw [inner_add_right, inner_add_left, hfirst, ← hu, ← hv, halfSymm A hA u v]
      _ = _ := by rw [hx]
  · intro x
    change 0 ≤ inner ℝ (boundedHalf A hA x) x
    obtain ⟨u, hu, hau⟩ := (LinearPMap.mem_graph_iff A).mp (boundedHalf_square_graph A hA x)
    change (u : V) = boundedHalf A hA x at hu
    change A u = x - Rone x at hau
    have hx : Rone x + A u = x := by rw [hau, add_sub_cancel]
    have h₂ : 0 ≤ inner ℝ (boundedHalf A hA x) (A u) := by
      rw [← hu]
      exact hA.2.1 u
    have h₁ : 0 ≤ inner ℝ (boundedHalf A hA x) (Rone x) := by
      rw [hfirst, boundedHalf_apply]
      exact hA.2.1 _
    calc
      0 ≤ inner ℝ (boundedHalf A hA x) (Rone x + A u) := by
        rw [inner_add_right]
        exact add_nonneg h₁ h₂
      _ = _ := by rw [hx]

end HalfRoot

open private embed_parts rePart_embed rePart from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem complexify_mul_eq (S T : V →L[ℝ] V) :
    complexify ν (S*T) = complexify ν S * complexify ν T := by
  ext1 z
  conv_lhs => rw [← embed_parts ν z]
  conv_rhs => rw [← embed_parts ν z]
  simp only [map_add, map_smul, mul_apply_eq_comp, complexify_embed]

private theorem bounded_positive_eq_of_sq {S T : V →L[ℝ] V}
    (hS : S.IsPositive) (hT : T.IsPositive) (hs : S*S = T*T) : S = T := by
  let _ : ContinuousFunctionalCalculus ℝ (CV →L[ℂ] CV) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus (A := CV →L[ℂ] CV)
  have hroot (U : CV →L[ℂ] CV) (hU : U.IsPositive) :
      cfc Real.sqrt (U*U) = U := by
    calc
      _ = cfc (Real.sqrt ∘ fun x : ℝ => x^2) U := by
        rw [cfc_comp Real.sqrt (fun x : ℝ => x^2) U hU.isSelfAdjoint
          Real.continuous_sqrt.continuousOn (continuous_id.pow 2).continuousOn,
          cfc_pow_id (R := ℝ) U 2 hU.isSelfAdjoint, pow_two]
      _ = cfc (id : ℝ → ℝ) U := by
        apply cfc_congr'
        intro x hx
        have hx0 : 0 ≤ x := SpectrumRestricts.nnreal_iff.mp hU.spectrumRestricts x hx
        exact Real.sqrt_sq hx0
      _ = U := cfc_id ℝ U hU.isSelfAdjoint
  have h₁ := hroot (complexify ν S) (complexify_isPositive ν S hS)
  have h₂ := hroot (complexify ν T) (complexify_isPositive ν T hT)
  have he : complexify ν S = complexify ν T := by
    calc
      _ = cfc Real.sqrt (complexify ν (S*S)) := by rw [complexify_mul_eq, h₁]
      _ = _ := by rw [hs, complexify_mul_eq, h₂]
  ext1 x
  have hx := DFunLike.congr_fun he (embed ν x)
  simp only [complexify_embed] at hx
  exact (rePart_embed ν (S x)).symm.trans
    ((congrArg (rePart ν) hx).trans (rePart_embed ν (T x)))

open private adjoint_dense from Ginibre.Dirichlet.BoundedResolventSpectrum

/-- The positive self-adjoint half-graph of the pinned ordinary relative form is unique. -/
theorem halfGraph_eq_canonical {A : V →ₗ.[ℝ] V} (hA : HalfGraph RF A) :
    A = PalmVarianceCoefficient.K := by
  let B := PalmVarianceCoefficient.K
  have hB := PalmVarianceCoefficient.halfGraph_relativeForm
  have hbounded : boundedHalf A hA = boundedHalf B hB :=
    bounded_positive_eq_of_sq (boundedHalf_positive A hA) (boundedHalf_positive B hB)
      ((boundedHalf_sq A hA).trans (boundedHalf_sq B hB).symm)
  have hf : (halfValue A hA : D → V) = (halfValue B hB : D → V) :=
    (adjoint_dense RF).equalizer (halfValue A hA).continuous (halfValue B hB).continuous
      (funext fun x => DFunLike.congr_fun hbounded x)
  have hval (u : D) := congrFun hf u
  have hd : A.domain = B.domain := SetLike.coe_injective
    ((halfRange A hA).trans (halfRange B hB).symm)
  apply LinearPMap.ext hd
  intro z hzA hzB
  obtain ⟨u, rfl⟩ : z ∈ range RF.incl := halfRange A hA ▸ hzA
  exact hval u

open private measure_eq_of_power_moments compactify restore measurable_compactify
  measurable_restore restore_compactify from Ginibre.Dirichlet.ScalarLaplaceUniqueness

/-- Finite measures supported on positive rates are determined by their integer
Laplace samples, including the mass at time zero. -/
theorem rateMeasure_eq_of_laplace_nat {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ (Iic 0) = 0) (h₂ : μ₂ (Iic 0) = 0)
    (h : ∀ n : ℕ, (∫ r, Real.exp (-(n : ℝ) * r) ∂μ₁) =
      ∫ r, Real.exp (-(n : ℝ) * r) ∂μ₂) :
    μ₁ = μ₂ := by
  have hpos {m : Measure ℝ} (hm : m (Iic 0) = 0) : ∀ᵐ r ∂m, 0 < r :=
    (ae_iff (p := fun r : ℝ => 0 < r)).mpr (by simpa only [not_lt, Set.Iic] using hm)
  have hmoment (m : Measure ℝ) (hm : m (Iic 0) = 0) (n : ℕ) :
      (∫ x : UnitInterval, (x : ℝ)^n ∂m.map compactify) =
      ∫ r, Real.exp (-(n : ℝ) * r) ∂m := by
    have hc : Continuous (fun x : UnitInterval => (x : ℝ)^n) := continuous_subtype_val.pow n
    rw [integral_map measurable_compactify.aemeasurable hc.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hpos hm] with r hr
    change Real.exp (-max r 0) ^ n = _
    rw [max_eq_left hr.le, ← Real.exp_nat_mul]
    congr 1
    ring
  have he : μ₁.map compactify = μ₂.map compactify :=
    measure_eq_of_power_moments fun n => (hmoment μ₁ h₁ n).trans
      ((h n).trans (hmoment μ₂ h₂ n).symm)
  have hrestore (m : Measure ℝ) (hm : m (Iic 0) = 0) :
      (m.map compactify).map restore = m := by
    rw [Measure.map_map measurable_restore measurable_compactify]
    calc
      _ = m.map id := Measure.map_congr ((hpos hm).mono fun _ hr => restore_compactify hr.le)
      _ = m := Measure.map_id
  rw [← hrestore μ₁ h₁, ← hrestore μ₂ h₂, he]

/-- Pin every E4 witness, including the arbitrary half-graph in its force equation. -/
theorem e4WitnessPin : E4WitnessPin := by
  intro K ζ σ h
  have hK := halfGraph_eq_canonical h.1
  subst K
  have hζ : ζ = PalmVarianceCoefficient.zeta := by
    ext1 e
    obtain ⟨hd, hb, ho⟩ := h.2.1 e
    exact PalmVarianceCoefficient.zeta_unique e (ζ e)
      ((LinearPMap.mem_graph_iff _).mpr ⟨⟨ζ e,hd⟩,rfl,hb⟩) ho
  subst ζ
  refine ⟨rfl, funext fun e => ?_⟩
  have hσ := h.2.2.1 e
  let _ : IsFiniteMeasure (σ e) := hσ.1
  apply rateMeasure_eq_of_laplace_nat hσ.2.1 (PalmVarianceCoefficient.sigma_nonpositive_null e)
  intro n
  have ha := hσ.2.2.2 (n : ℝ≥0)
  have hb := PalmVarianceCoefficient.zeta_semigroup_eq_integral e (n : ℝ≥0)
  exact ha.symm.trans hb

/-- The closed physical E4 variance data with the canonical ordinary spectral witnesses. -/
theorem ginInf_canonicalVarianceData :
    VarianceT3.VarianceData RF PalmVarianceCoefficient.K PalmVarianceCoefficient.zeta specMeasure := by
  obtain ⟨K, ζ, σ, h⟩ := T6Final.ginInf_E4Endpoint
  have hK := halfGraph_eq_canonical h.1
  obtain ⟨hζ,hσ⟩ := e4WitnessPin K ζ σ h
  rwa [← hK, ← hζ, ← hσ]

private theorem measurable_occEnergy (u : D) : Measurable (occEnergy u) :=
  (((Lp.stronglyMeasurable (occ u)).measurable).norm.pow_const 2).ennreal_ofReal.lintegral_kernel_prod_right'
    (κ := Ginibre.ConfSpace.Campbell.confKernel)

private theorem lintegral_occEnergy (u : D) :
    (∫⁻ η, occEnergy u η ∂ν) = ENNReal.ofReal (‖occ u‖^2) := by
  change (∫⁻ η, GinInst.psum (fun p => ENNReal.ofReal (‖occ u p‖^2)) η ∂ν) = _
  rw [← GinInst.ginMarkingId _ (((Lp.stronglyMeasurable (occ u)).measurable).norm.pow_const 2).ennreal_ofReal]
  have hi : Integrable (fun p => ‖occ u p‖^2) νs :=
    (Lp.memLp (occ u)).integrable_norm_pow (p := 2) (by decide)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => (real_inner_self_eq_norm_sq _).symm

private theorem ae_occEnergy_finite (u : D) : ∀ᵐ η ∂ν, occEnergy u η < ⊤ :=
  ae_lt_top' (measurable_occEnergy u).aemeasurable
    ((lintegral_occEnergy u).trans_ne ENNReal.ofReal_ne_top)

private theorem integrable_occEnergy_toReal (u : D) : Integrable (fun η => (occEnergy u η).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top (measurable_occEnergy u).aemeasurable
    ((lintegral_occEnergy u).trans_ne ENNReal.ofReal_ne_top)

private theorem commonRate_ae (e : ℂ) (u : D) :
    (Lp.const 2 ν e - common u : Lp ℂ 2 ν) =ᵐ[ν] fun η => e - common u η := by
  filter_upwards [Lp.coeFn_sub (Lp.const 2 ν e) (common u), Lp.coeFn_const 2 ν e] with η h h'
  simpa only [Pi.sub_apply, Function.const_apply, h'] using h

private theorem integrable_commonRate (e : ℂ) (u : D) :
    Integrable (fun η => ‖e - common u η‖^2) ν :=
  ((Lp.memLp (Lp.const 2 ν e - common u)).integrable_norm_pow (p := 2) (by decide)).congr
    ((commonRate_ae e u).mono fun _ h => congrArg (fun z => ‖z‖^2) h)

theorem densityPinAll : DensityPinAll := by
  intro e u
  have hm : Measurable (rateDensity e u) := by
    unfold rateDensity
    exact ((measurable_const.sub (Lp.stronglyMeasurable (common u)).measurable).norm.pow_const 2).add
      (measurable_occEnergy u).ennreal_toReal
  exact ⟨ae_occEnergy_finite u, (integrable_commonRate e u).add (integrable_occEnergy_toReal u), hm⟩

theorem integral_rateDensity_eq_cellAction (e : ℂ) (u : D) :
    (∫ η, rateDensity e u η ∂ν) = RelativeForm.cellAction e u := by
  change (∫ η, ‖e - common u η‖^2 + (occEnergy u η).toReal ∂ν) = _
  rw [integral_add (integrable_commonRate e u) (integrable_occEnergy_toReal u),
    integral_toReal (measurable_occEnergy u).aemeasurable (ae_occEnergy_finite u),
    lintegral_occEnergy, ENNReal.toReal_ofReal (sq_nonneg _), RelativeForm.cellAction]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [commonRate_ae e u] with η hη
  rw [hη, real_inner_self_eq_norm_sq]

/-- For a witness of the stated weak Poisson equation, the form square root
equals the canonical half-inverse of the force. -/
theorem squareRootValue_eq_zeta_of_poisson {e : ℂ} {u : D} (h : Poisson e u) :
    squareRootValue u = PalmVarianceCoefficient.zeta e := by
  let K := PalmVarianceCoefficient.K
  have hK := PalmVarianceCoefficient.halfGraph_relativeForm
  have pair (w : K.domain) : inner ℝ (squareRootValue u) (K w) =
      inner ℝ (force e) (w : V) := by
    obtain ⟨j,hj⟩ : (w : V) ∈ range RF.incl := hK.1.choose_spec.1 ▸ w.property
    have hw : K w = squareRootValue j :=
      K.mem_graph_snd_inj (K.mem_graph w) (PalmVarianceCoefficient.squareRootValue_mem_graph j) hj.symm
    rw [hw, ← PalmVarianceCoefficient.squareRootValue_inner, h.2 j, hj]
  apply PalmVarianceCoefficient.zeta_unique
  · rw [LinearPMap.mem_graph_iff]
    exact (hK.2.2 _ _).mp pair
  · intro w hw
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff K).mp
      (PalmVarianceCoefficient.squareRootValue_mem_graph u)
    have hh := (hK.2.2 (w : V) 0).mpr ⟨w,rfl,hw⟩ y
    change K y = squareRootValue u at hy'
    rw [real_inner_comm, ← hy', hh, inner_zero_left]

theorem rateMean : RateMean := by
  intro e u he hu
  refine ⟨densityPinAll e u, ?_⟩
  rw [integral_rateDensity_eq_cellAction, PalmVarianceCoefficient.cellAction_square_completion,
    squareRootValue_eq_zeta_of_poisson hu, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, ← PalmVarianceCoefficient.dDir_eq_norm_sub]
  exact PalmVarianceCoefficient.dDir_eq_dCoef e he

section Rotation

open GinibrePalm (palmLaw)
open GinibreLimit.Invariance (mapConf)
open RelativeForm (incl_injective force_pairing forceLp)

private def rotateValuePart (a : Circle) : V →ₗᵢ[ℝ] V :=
  Lp.compMeasurePreservingₗᵢ ℝ (rotConf a) (measurePreserving_rotConf_palmLaw a)

private theorem rotIso_inv (a : Circle) : (rotIso a).symm = rotIso a⁻¹ := by
  ext z
  change (rotation a).symm z = (a⁻¹ : Circle) * z
  have h := rotation_inv_symm_apply a⁻¹ z
  rwa [inv_inv] at h

private theorem rotateValuePart_right_inv (a : Circle) (f : V) :
    rotateValuePart a (rotateValuePart a⁻¹ f) = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_rotConf_palmLaw a)).trans ?_
  have h := (measurePreserving_rotConf_palmLaw a).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_rotConf_palmLaw a⁻¹))
  refine h.trans (ae_of_all _ fun η => congrArg f ?_)
  change mapConf (rotIso a⁻¹) (mapConf (rotIso a) η) = η
  rw [← rotIso_inv, mapConf_symm_mapConf]

/-- The Palm value pullback by a plane rotation is onto and isometric. -/
def rotateValue (a : Circle) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.ofLinearIsometry (rotateValuePart a) (rotateValuePart a⁻¹).toLinearMap
    (LinearMap.ext (rotateValuePart_right_inv a))
    (LinearMap.ext fun f => by
      change rotateValuePart a⁻¹ (rotateValuePart a f) = f
      simpa only [inv_inv] using rotateValuePart_right_inv a⁻¹ f)

theorem ae_rotateValue (a : Circle) (f : V) :
    rotateValue a f =ᵐ[ν] f ∘ rotConf a :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_rotConf_palmLaw a)

theorem rotateRelative_incl (a : Circle) (u : D) :
    RF.incl (rotateRelative a u) = rotateValue a (RF.incl u) :=
  Lp.ext ((orthogonalPullback_value (rotation a) u).trans (ae_rotateValue a _).symm)

theorem rotateRelative_common (a : Circle) (u : D) :
    common (rotateRelative a u) =ᵐ[ν]
      fun η => (rotation a).symm (common u (rotConf a η)) :=
  orthogonalPullback_commonDer (rotation a) u

theorem rotateRelative_occ (a : Circle) (u : D) :
    occ (rotateRelative a u) =ᵐ[νs]
      fun p => (rotation a).symm (occ u (markedIsoEquiv (rotIso a) p)) :=
  orthogonalPullback_occDer (rotation a) u

theorem rotateRelative_surjective (a : Circle) : Surjective (rotateRelative a) := by
  intro u
  refine ⟨rotateRelative a⁻¹ u, incl_injective ?_⟩
  change RF.incl (rotateRelative a (rotateRelative a⁻¹ u)) = RF.incl u
  rw [rotateRelative_incl, rotateRelative_incl]
  exact rotateValuePart_right_inv a _

theorem rotateRelative_energy (a : Circle) (u v : D) :
    RF.energy (rotateRelative a u) (rotateRelative a v) = RF.energy u v := by
  have hh := RF.graph_inner (rotateRelative a u) (rotateRelative a v)
  rw [rotateRelative_incl, rotateRelative_incl, (rotateValue a).inner_map_map,
    LinearIsometry.inner_map_map (𝕜 := ℝ) (E := D) (E' := D)] at hh
  linarith [RF.graph_inner u v]

theorem rotateValue_resolvent (a : Circle) (r : ℝ) (hr : 0 < r) (f : V) :
    rotateValue a (RF.resolvent r hr f) =
      RF.resolvent r hr (rotateValue a f) := by
  have h : rotateRelative a (RF.solve r hr f) = RF.solve r hr (rotateValue a f) := by
    apply RF.solve_unique hr
    intro v
    obtain ⟨v, rfl⟩ := rotateRelative_surjective a v
    simpa only [rotateRelative_incl, rotateRelative_energy, (rotateValue a).inner_map_map] using
      RF.solve_spec r hr f v
  change _ = RF.incl (RF.solve r hr (rotateValue a f))
  rw [← h, rotateRelative_incl]
  rfl

/-- A force direction transforms by the inverse rotation under value pullback. -/
theorem rotateValue_force (a : Circle) (e : ℂ) :
    rotateValue a (force e) = force ((rotation a).symm e) := by
  apply RF.dense.eq_of_inner_left ℝ
  intro u
  obtain ⟨v, rfl⟩ := rotateRelative_surjective a u
  rw [rotateRelative_incl, (rotateValue a).inner_map_map]
  rw [← rotateRelative_incl, force_pairing, force_pairing]
  congr 1
  let L := rotation a
  have hd := orthogonalPullback_commonDer L v
  have he : inner ℝ (Lp.const 2 ν (L.symm e)) (common (rotateRelative a v)) =
      ∫ η, inner ℝ e (common v (rotConf a η)) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 ν (L.symm e), hd] with η h₁ h₂
    change common (rotateRelative a v) η = L.symm (common v (rotConf a η)) at h₂
    rw [h₁, Function.const_apply, h₂, L.symm.inner_map_map]
  rw [he, (measurePreserving_rotConf_palmLaw a).integral_comp'
    (fun η => inner ℝ e (common v η)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 ν e] with η hη
  rw [hη, Function.const_apply]

open private formCfcAlg from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem rotateValue_resolventOne_pow (a : Circle) (n : ℕ) (f : V) :
    rotateValue a ((Rone ^ n) f) = (Rone ^ n) (rotateValue a f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    congr 1
    exact rotateValue_resolvent a 1 zero_lt_one f

theorem rotateValue_scalarMeasure (a : Circle) (f : V) :
    scalarMeasure RF (rotateValue a f) = scalarMeasure RF f := by
  apply measure_eq_of_power_moments
  intro n
  change (∫ r, (coord ^ n) r ∂scalarMeasure RF (rotateValue a f)) =
    ∫ r, (coord ^ n) r ∂scalarMeasure RF f
  rw [integral_scalarMeasure, integral_scalarMeasure]
  have hp : formCfc RF (coord ^ n) = Rone ^ n := by
    change formCfcAlg RF (coord ^ n) = _
    rw [map_pow]
    exact congrArg (fun x : V →L[ℝ] V => x ^ n) (formCfc_coord RF)
  rw [hp, ← rotateValue_resolventOne_pow, (rotateValue a).inner_map_map]

theorem rotateValue_semigroup (a : Circle) (t : ℝ≥0) (f : V) :
    rotateValue a (RF.semigroup t f) = RF.semigroup t (rotateValue a f) := by
  let U := rotateValue a
  have hdiag (v : V) : inner ℝ (U v) (RF.semigroup t (U v)) = inner ℝ v (RF.semigroup t v) := by
    rw [inner_semigroup_eq_integral, inner_semigroup_eq_integral, spectralMeasure, spectralMeasure,
      rotateValue_scalarMeasure]
  apply ext_inner_left ℝ
  intro x
  obtain ⟨v, rfl⟩ := U.surjective x
  change inner ℝ (U v) (U (RF.semigroup t f)) = _
  rw [U.inner_map_map]
  have h := hdiag (v + f)
  rw [map_add U] at h
  simp only [map_add, inner_add_left, inner_add_right, hdiag] at h
  have hc (x y : V) : inner ℝ y (RF.semigroup t x) = inner ℝ x (RF.semigroup t y) := by
    rw [← RF.semigroup_symm t y x, real_inner_comm x (RF.semigroup t y)]
  rw [hc (U v) (U f), hc v f] at h
  linarith

/-- Rate measures of unit directional forces agree. -/
theorem forceSigma_eq_unit (e : ℂ) (he : ‖e‖ = 1) :
    PalmVarianceCoefficient.forceSigma e = PalmVarianceCoefficient.forceSigma 1 := by
  let a : Circle := ⟨e, by simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using he⟩
  have h : (rotation a).symm e = 1 := by
    apply (rotation a).injective
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply, mul_one]
  have hs := rotateValue_scalarMeasure a (force e)
  rw [rotateValue_force, h] at hs
  exact congrArg (fun μ : Measure UnitInterval => μ.map decay) hs.symm

end Rotation

private theorem ae_specMeasure_pos (e : ℂ) : ∀ᵐ r ∂specMeasure e, 0 < r :=
  (ae_iff (p := fun r : ℝ => 0 < r)).mpr
    (by simp only [not_lt]; exact PalmVarianceCoefficient.sigma_nonpositive_null e)

private theorem measurable_ofReal_inv : Measurable (fun r : ℝ => ENNReal.ofReal r⁻¹) :=
  ENNReal.measurable_ofReal.comp measurable_inv

/-- The closed E4 rate measure is recovered by inverse weighting of the force measure. -/
theorem specMeasure_eq_inverse_weight (e : ℂ) :
    specMeasure e =
      (PalmVarianceCoefficient.forceSigma e).withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹) := by
  rw [PalmVarianceCoefficient.forceSigma_eq_weighted]
  change specMeasure e = ((specMeasure e).withDensity ENNReal.ofReal).withDensity _
  have hrate : ∀ᵐ r ∂(specMeasure e).withDensity ENNReal.ofReal, 0 < r :=
    (withDensity_absolutelyContinuous (specMeasure e) ENNReal.ofReal).ae_le (ae_specMeasure_pos e)
  have hp : (fun r : ℝ => ENNReal.ofReal r⁻¹) =ᵐ[(specMeasure e).withDensity ENNReal.ofReal]
      fun r => (ENNReal.ofReal r)⁻¹ :=
    hrate.mono fun r hr => ENNReal.ofReal_inv_of_pos hr
  rw [withDensity_congr_ae hp, withDensity_inv_same ENNReal.measurable_ofReal]
  · exact (ae_specMeasure_pos e).mono fun _ hr => ne_of_gt (ENNReal.ofReal_pos.mpr hr)
  · exact ae_of_all _ fun _ => ENNReal.ofReal_ne_top

/-- The manuscript's inverse square of the force rate is the inverse first
moment of the canonical half-inverse measure. -/
theorem invRateMoment_eq_forceInverseSquare (e : ℂ) :
    invRateMoment e =
      ∫⁻ r, ENNReal.ofReal (r⁻¹ ^ 2) ∂(PalmVarianceCoefficient.forceSigma e).restrict (Ioi 0) := by
  unfold invRateMoment
  rw [specMeasure_eq_inverse_weight, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ measurable_ofReal_inv measurable_ofReal_inv]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (s := Ioi (0 : ℝ)) (μ := PalmVarianceCoefficient.forceSigma e)
    measurableSet_Ioi] with r hr
  change 0 < r at hr
  change ENNReal.ofReal r⁻¹ * ENNReal.ofReal r⁻¹ = ENNReal.ofReal (r⁻¹ ^ 2)
  rw [pow_two, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]

theorem specMeasure_eq_unit (e : ℂ) (he : ‖e‖ = 1) : specMeasure e = specMeasure 1 := by
  rw [specMeasure_eq_inverse_weight e, specMeasure_eq_inverse_weight 1, forceSigma_eq_unit e he]

theorem invRateMoment_eq_unit (e : ℂ) (he : ‖e‖ = 1) :
    invRateMoment e = invRateMoment 1 := by
  unfold invRateMoment
  rw [specMeasure_eq_unit e he]

/-- Inverse weighting after the Poisson equation recovers precisely the
positive-rate spectral mass of the corrector. -/
theorem invRateMoment_eq_positive_mass_of_poisson {e : ℂ} {u : D} (hu : Poisson e u) :
    invRateMoment e = spectralMeasure RF (RF.incl u) (Ioi 0) := by
  have hweight : specMeasure e = (spectralMeasure RF (RF.incl u)).withDensity ENNReal.ofReal := by
    unfold specMeasure PalmVarianceCoefficient.sigma
    rw [← squareRootValue_eq_zeta_of_poisson hu]
    exact spectralMeasure_halfGraph_weights RF (PalmVarianceCoefficient.squareRootValue_mem_graph u)
  rw [invRateMoment, hweight, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal measurable_ofReal_inv]
  have he : (fun r : ℝ => ENNReal.ofReal r * ENNReal.ofReal r⁻¹) =ᵐ[
      (spectralMeasure RF (RF.incl u)).restrict (Ioi 0)] fun _ => 1 := by
    filter_upwards [ae_restrict_mem (μ := spectralMeasure RF (RF.incl u)) measurableSet_Ioi]
      with r hr
    change 0 < r at hr
    rw [ENNReal.ofReal_inv_of_pos hr,
      ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) ENNReal.ofReal_ne_top]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he, lintegral_const, one_mul, Measure.restrict_apply_univ]

/-- For a given centered Poisson witness, the only difference from the full
norm formula is the spectral mass at rate zero. -/
theorem c_eq_norm_sq_iff_noZeroRateMass_of_poisson {u : D} (hu : Poisson 1 u) :
    c = ‖RF.incl u‖^2 ↔ spectralMeasure RF (RF.incl u) (Iic 0) = 0 := by
  let m := spectralMeasure RF (RF.incl u)
  have hs : m (Ioi (0 : ℝ)) + m (Iic 0) = m univ := by
    simpa only [compl_Ioi] using (measure_add_measure_compl (μ := m) (s := Ioi (0 : ℝ))
      measurableSet_Ioi)
  have hm := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm
  have ht : (m univ).toReal = ‖RF.incl u‖^2 := by
    dsimp only [m]
    rw [spectralMeasure_mass, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [ht] at hm
  rw [c, invRateMoment_eq_positive_mass_of_poisson hu]
  change (m (Ioi 0)).toReal = _ ↔ m (Iic 0) = 0
  constructor
  · intro h
    have hz : (m (Iic 0)).toReal = 0 := by linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  · intro h
    rw [h, ENNReal.toReal_zero, add_zero] at hm
    exact hm

/-- The coefficient equals the corrector's squared norm when its value has zero
projection onto the kernel of the ordinary form. -/
theorem c_eq_norm_sq_of_poisson_orthogonal {u : D} (hu : Poisson 1 u)
    (ho : ∀ w : PalmVarianceCoefficient.K.domain, PalmVarianceCoefficient.K w = 0 →
      inner ℝ (RF.incl u) (w : V) = 0) :
    c = ‖RF.incl u‖^2 := by
  exact (c_eq_norm_sq_iff_noZeroRateMass_of_poisson hu).mpr
    (spectralMeasure_nonpositive_null_of_orthogonal RF (RF.incl u) ho)

/-- Residual kernel condition for the norm formula for all centered correctors. -/
def CenteredPoissonNoZeroRateMass : Prop :=
  ∀ u : D, Poisson 1 u → spectralMeasure RF (RF.incl u) (Iic 0) = 0

/-- The remaining finiteness obligation of the exact real offset target. -/
def FiniteInverseRateMoment : Prop := invRateMoment 1 < ⊤

/-- The remaining norm assertion for all centered trials is precisely the
absence of a zero-rate atom in each trial's value spectral measure. -/
theorem centeredPoisson_normSq_iff :
    (∀ u : D, Poisson 1 u → c = ‖RF.incl u‖^2) ↔ CenteredPoissonNoZeroRateMass :=
  ⟨fun h u hu => (c_eq_norm_sq_iff_noZeroRateMass_of_poisson hu).mp (h u hu),
    fun h u hu => (c_eq_norm_sq_iff_noZeroRateMass_of_poisson hu).mpr (h u hu)⟩

private theorem horizontalInverseRateMoment_ne_zero : invRateMoment 1 ≠ 0 := by
  intro h
  let σ := specMeasure 1
  have hpos := ae_specMeasure_pos 1
  have hres : σ.restrict (Ioi 0) = σ :=
    Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hpos
  change (∫⁻ r, ENNReal.ofReal r⁻¹ ∂σ.restrict (Ioi 0)) = 0 at h
  rw [hres] at h
  have hz := (lintegral_eq_zero_iff measurable_ofReal_inv).mp h
  have hf : ∀ᵐ r ∂σ, False := by
    filter_upwards [hpos, hz] with r hr hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr))) hz
  have hzero : σ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hf)
  have hforce := (PalmVarianceCoefficient.sigma_firstMoment 1).2
  change (∫ r, r ∂σ) = ‖(1 : ℂ)‖ ^ 2 / 2 at hforce
  rw [hzero, integral_zero_measure, norm_one] at hforce
  norm_num at hforce

/-- The offset coefficient is positive whenever its inverse moment is finite.
The force has nonzero spectral mass independently of the quartic coefficient. -/
theorem c_pos_iff_finiteInverseRateMoment : 0 < c ↔ FiniteInverseRateMoment := by
  exact ENNReal.toReal_pos_iff.trans
    (and_iff_right (pos_iff_ne_zero.mpr horizontalInverseRateMoment_ne_zero))

theorem finiteInverseRateMoment_of_poisson {u : D} (hu : Poisson 1 u) :
    FiniteInverseRateMoment := by
  change invRateMoment 1 < ⊤
  rw [invRateMoment_eq_positive_mass_of_poisson hu]
  exact measure_lt_top _ _

section OffsetProof

open private countedRoot_eq_rootLaw from Ginibre.Dyn.VarianceT3
open private integratedKernel_integrable from Ginibre.Dyn.PhysicalEndpointVariance

private theorem integratedKernel_eq_offsetKernel (t : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (t : ℝ) * (1 - VarianceT3.Fkernel ((t : ℝ)*r)) =
      (1 - Real.exp (-(t : ℝ)*r)) * r⁻¹ := by
  rcases eq_or_lt_of_le t.coe_nonneg with h | h
  · simp [← h]
  · have hp : -((t : ℝ)*r) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.ne' hr.ne')
    have hi₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun s : ℝ => Real.exp (-s*((t : ℝ)*r))) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).intervalIntegrable _ _
    have ha : 1 - VarianceT3.Fkernel ((t : ℝ)*r) =
        ∫ s in (0 : ℝ)..1, Real.exp (-s*((t : ℝ)*r)) := by
      unfold VarianceT3.Fkernel
      rw [intervalIntegral.integral_sub hi₁ hi₂]
      simp
    rw [ha]
    simp_rw [show ∀ s : ℝ, -s * ((t : ℝ)*r) = s * (-((t : ℝ)*r)) by intro; ring]
    rw [intervalIntegral.integral_comp_mul_right Real.exp hp, zero_mul, one_mul,
      integral_exp, Real.exp_zero, smul_eq_mul]
    rw [show -(t : ℝ)*r = -((t : ℝ)*r) by ring]
    field_simp
    ring

/-- The positive-rate integral of the finite-time offset, before taking its real part. -/
def truncatedInverseRateMoment (e : ℂ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal ((1 - Real.exp (-(t : ℝ)*r)) * r⁻¹) ∂(specMeasure e).restrict (Ioi 0)

/-- E4's directional variance identity evaluated on the canonical witnesses. -/
theorem directionalVariance_sub_linear (e : ℂ) (he : ‖e‖ = 1) (t : ℝ≥0) :
    VarianceT3.v e t - d * (t : ℝ) = 2 * (truncatedInverseRateMoment e t).toReal := by
  let σ := specMeasure e
  let _ : IsFiniteMeasure σ := PalmVarianceCoefficient.sigma_finite e
  let f (r : ℝ) := VarianceT3.Fkernel ((t : ℝ)*r)
  have hf : Integrable f σ := integratedKernel_integrable e t
  have h₀ := (ginInf_canonicalVarianceData.2.2.2.2 e he).2.1 t
  have hv : VarianceT3.v e t = (t : ℝ) - 2 * (t : ℝ) * (∫ r, f r ∂σ) :=
    h₀.2.2.2.1.trans (congrArg ((t : ℝ) - ·) h₀.2.2.2.2.1)
  have hmass : (∫ _ : ℝ, (1 : ℝ) ∂σ) = ‖PalmVarianceCoefficient.zeta e‖ ^ 2 := by
    rw [integral_const, measureReal_def, smul_eq_mul, mul_one]
    change (PalmVarianceCoefficient.sigma e univ).toReal = _
    rw [PalmVarianceCoefficient.sigma_mass, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hD : d = 1 - 2 * ‖PalmVarianceCoefficient.zeta e‖ ^ 2 :=
    (PalmVarianceCoefficient.dDir_eq_dCoef e he).symm.trans (PalmVarianceCoefficient.dDir_unit e he)
  have hlin : VarianceT3.v e t - d * (t : ℝ) = 2 * (∫ r, (t : ℝ) * (1 - f r) ∂σ) := by
    rw [hv, hD, integral_const_mul, integral_sub (integrable_const 1) hf, hmass]
    ring
  have hae : (fun r => (t : ℝ)*(1-f r)) =ᵐ[σ]
      fun r => (1 - Real.exp (-(t : ℝ)*r)) * r⁻¹ :=
    (ae_specMeasure_pos e).mono fun _ hr => integratedKernel_eq_offsetKernel t hr
  have hi : Integrable (fun r => (t : ℝ)*(1-f r)) σ :=
    ((integrable_const 1).sub hf).const_mul _
  have hge : ∀ᵐ r ∂σ, 0 ≤ (1 - Real.exp (-(t : ℝ)*r)) * r⁻¹ :=
    (ae_specMeasure_pos e).mono fun r hr =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) hr.le))) (inv_nonneg.mpr hr.le)
  have hres : (specMeasure e).restrict (Ioi 0) = σ :=
    Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) (ae_specMeasure_pos e)
  rw [hlin, integral_congr_ae hae, truncatedInverseRateMoment, hres,
    ← ofReal_integral_eq_lintegral_ofReal (hi.congr hae) hge,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hge)]

theorem msd_eq_planarVar (t : ℝ≥0) : msd t = VarianceT3.planarVar t := by
  unfold msd VarianceT3.planarVar
  rw [countedRoot_eq_rootLaw]
  rfl

/-- Planar excess variance uses two equal direction measures. -/
theorem msd_sub_linear (t : ℝ≥0) :
    msd t - 2 * d * (t : ℝ) = 4 * (truncatedInverseRateMoment 1 t).toReal := by
  have h₁ : ‖(1 : ℂ)‖ = 1 := norm_one
  have h₂ : ‖Complex.I‖ = 1 := Complex.norm_I
  have hi₁ := ((ginInf_canonicalVarianceData.2.2.2.2 1 h₁).2.1 t).1
  have hi₂ := ((ginInf_canonicalVarianceData.2.2.2.2 Complex.I h₂).2.1 t).1
  have hm : truncatedInverseRateMoment Complex.I t = truncatedInverseRateMoment 1 t := by
    unfold truncatedInverseRateMoment
    rw [specMeasure_eq_unit _ h₂]
  rw [msd_eq_planarVar, VarianceT3.planarVar_eq t hi₁ hi₂]
  linarith [directionalVariance_sub_linear 1 h₁ t,
    (directionalVariance_sub_linear Complex.I h₂ t).trans (congrArg (fun r : ℝ≥0∞ => 2 * r.toReal) hm)]

private theorem monotone_truncatedIntegrand {r : ℝ} (hr : 0 < r) :
    Monotone fun t : ℝ≥0 => ENNReal.ofReal ((1 - Real.exp (-(t : ℝ)*r)) * r⁻¹) := by
  intro a b hab
  have hh : (a : ℝ) ≤ b := hab
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hr.le)
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hh) hr.le

/-- The extended-real offset converges without any integrability or gap hypothesis. -/
theorem tendsto_truncatedInverseRateMoment (e : ℂ) :
    Tendsto (truncatedInverseRateMoment e) atTop (𝓝 (invRateMoment e)) := by
  have hpos : ∀ᵐ r ∂(specMeasure e).restrict (Ioi 0), 0 < r :=
    ae_restrict_mem (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hm : Monotone (truncatedInverseRateMoment e) := by
    intro a b hab
    exact lintegral_mono_ae (hpos.mono fun _ hr => monotone_truncatedIntegrand hr hab)
  have hnat : Tendsto (fun n : ℕ => truncatedInverseRateMoment e n) atTop
      (𝓝 (invRateMoment e)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.const_sub 1
        |>.mul measurable_inv |>.ennreal_ofReal).aemeasurable
    · exact hpos.mono fun _ hr => (monotone_truncatedIntegrand hr).comp Nat.mono_cast
    · filter_upwards [hpos] with r hr
      change 0 < r at hr
      have hs : Tendsto (fun n : ℕ => -(n : ℝ) * r) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          ((tendsto_mul_const_atTop_of_pos hr).mpr
            (tendsto_natCast_atTop_atTop (R := ℝ)))).congr (fun n => (neg_mul (n : ℝ) r).symm)
      have h := ((Real.tendsto_exp_atBot.comp hs).const_sub 1).mul_const r⁻¹
      simp only [sub_zero, one_mul] at h
      exact (ENNReal.continuous_ofReal.tendsto _).comp h
  have hsup : (⨆ t : ℝ≥0, truncatedInverseRateMoment e t) =
      ⨆ n : ℕ, truncatedInverseRateMoment e n := by
    apply le_antisymm
    · apply iSup_le
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (hm hn).trans (le_iSup (fun n : ℕ => truncatedInverseRateMoment e n) n)
    · exact iSup_le fun n => le_iSup (truncatedInverseRateMoment e) n
  have he : (⨆ n : ℕ, truncatedInverseRateMoment e n) = invRateMoment e :=
    iSup_eq_of_tendsto (f := fun n : ℕ => truncatedInverseRateMoment e n)
      (hm.comp Nat.mono_cast) hnat
  rw [← he, ← hsup]
  exact tendsto_atTop_iSup hm

/-- The exact Offset contract reduces to finiteness of the single inverse moment. -/
theorem offset_iff_finiteInverseRateMoment : Offset ↔ FiniteInverseRateMoment := by
  refine ⟨fun h => h.1, fun hf => ⟨hf, invRateMoment_eq_unit, ?_⟩⟩
  simp_rw [msd_sub_linear]
  change Tendsto (fun t => 4 * (truncatedInverseRateMoment 1 t).toReal) atTop
    (𝓝 (4 * (invRateMoment 1).toReal))
  exact ((ENNReal.tendsto_toReal hf.ne).comp (tendsto_truncatedInverseRateMoment 1)).const_mul 4

end OffsetProof

end Ginibre.Fluct.T2
