import Ginibre.Dyn.FullEnvironmentIdentification
import Ginibre.Dyn.EnvironmentRowIdentification

/-! The stationary physical environment law with the semigroup of the
ordinary closed relative form. -/

set_option autoImplicit false

noncomputable section

namespace Ginibre.Dyn.FullEnvironmentEndpoint

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.DiffusionUniqueness (ev)
open Ginibre.Dirichlet.DiffusionReversal (shift seg revSeg ShiftLaw)
open RelativeDomainProjection (EnvPath envPath envKernel K)
open FullEnvironmentIdentification
  (BoundedBorelTest nestedValue NestedSemigroupTarget envLaw envMarkov)
open RootLaw (rootLaw countedWindow)
open JointCovariance (rootKernel centerKernel)
open JointCoupledIdentification (Pxy)
open CoupledCoordinates (M)

private theorem measurable_shift (s : ℝ≥0) : Measurable (shift (X := Conf) s) :=
  (ContinuousMap.continuous_precomp
    (⟨fun t => s + t, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable

/-- The whole shifted path row is the mixture of future rows at its time-`s` marginal. -/
theorem envShift_rows (s : ℝ≥0) :
    envKernel.map (shift s) =ᵐ[palmLaw] (envKernel ∘ₖ K s) := by
  let : IsMarkovKernel (envKernel.map (shift s)) :=
    Kernel.IsMarkovKernel.map _ (measurable_shift s)
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]
  apply lintegral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self
    (FullEnvironmentIdentification.envShiftLaw s B hB)] with η hη
  have he : Measurable (ev (X := Conf) s) := ContinuousMap.measurable_eval s
  rw [Kernel.map_apply _ (measurable_shift s), Measure.map_apply (measurable_shift s) hB,
    Kernel.comp_apply' _ _ _ hB, show K s η = (envKernel η).map (ev s) from
      Kernel.map_apply _ he η, lintegral_map (envKernel.measurable_coe hB) he]
  exact hη

private abbrev Observation := ℝ≥0 × BoundedBorelTest

private def pathProduct (s : ℝ≥0) (xs : List Observation) (w : EnvPath) : ℝ :=
  (xs.map fun p => p.2.toFun (w (p.1-s))).prod

private theorem pathProduct_measurable (s : ℝ≥0) (xs : List Observation) :
    Measurable (pathProduct s xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih =>
    exact (p.2.measurable.comp (ContinuousMap.measurable_eval (p.1-s))).mul ih

private theorem pathProduct_bounded (s : ℝ≥0) (xs : List Observation) :
    ∃ C : ℝ, ∀ w, ‖pathProduct s xs w‖ ≤ C := by
  induction xs with
  | nil => exact ⟨1, fun _ => by simp [pathProduct]⟩
  | cons p xs ih =>
    obtain ⟨B, hB⟩ := p.2.bounded
    obtain ⟨C, hC⟩ := ih
    refine ⟨B*C, fun w => ?_⟩
    change ‖p.2.toFun (w (p.1-s)) * pathProduct s xs w‖ ≤ B*C
    rw [norm_mul]
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (w (p.1-s)))
    exact mul_le_mul (hB _) (hC w) (norm_nonneg _) hB₀

private theorem pathProduct_integrable (s : ℝ≥0) (xs : List Observation)
    (μ : Measure EnvPath) [IsFiniteMeasure μ] :
    Integrable (pathProduct s xs) μ := by
  obtain ⟨B, hB⟩ := pathProduct_bounded s xs
  exact Integrable.of_bound (pathProduct_measurable s xs).aestronglyMeasurable B (.of_forall hB)

private theorem pathProduct_shift {s t : ℝ≥0} (hst : s ≤ t) (xs : List Observation)
    (hxs : ∀ p ∈ xs, t ≤ p.1) (w : EnvPath) :
    pathProduct t xs (shift (t-s) w) = pathProduct s xs w := by
  unfold pathProduct
  congr 1
  apply List.map_congr_left
  intro p hp
  change p.2.toFun (w (t-s+(p.1-t))) = p.2.toFun (w (p.1-s))
  rw [add_comm, tsub_add_tsub_cancel (hxs p hp) hst]

private theorem ae_ae_K (s : ℝ≥0) {p : Conf → Prop} (hp : ∀ᵐ η ∂palmLaw, p η) :
    ∀ᵐ η ∂palmLaw, ∀ᵐ x ∂K s η, p x :=
  Measure.ae_ae_of_ae_comp (κ := K s) (μ := palmLaw)
    (by rw [show (K s) ∘ₘ palmLaw = palmLaw from FullEnvironmentIdentification.envKernel_invariant s]
        exact hp)

private theorem memLp_mul_test (f : BoundedBorelTest) (v : RelativeForm.V) :
    MemLp (fun η => f.toFun η * v η) 2 palmLaw := by
  obtain ⟨C, hC⟩ := f.bounded
  refine (Lp.memLp v).of_le_mul (c := C)
    (f.measurable.aestronglyMeasurable.mul (Lp.stronglyMeasurable v).aestronglyMeasurable)
    (.of_forall fun η => ?_)
  change ‖f.toFun η * v η‖ ≤ C * ‖v η‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC η) (norm_nonneg _)

private theorem integrate_cons {s t : ℝ≥0} (hst : s ≤ t) (f : BoundedBorelTest)
    (xs : List Observation) (ht : ∀ p ∈ xs, t ≤ p.1) :
    ∀ᵐ η ∂palmLaw,
      (∫ w, pathProduct s ((t,f)::xs) w ∂envKernel η) =
        ∫ x, f.toFun x * (∫ w, pathProduct t xs w ∂envKernel x) ∂K (t-s) η := by
  let d := t-s
  let H := pathProduct t ((t,f)::xs)
  have hH (w : EnvPath) : H w = f.toFun (w 0) * pathProduct t xs w := by
    simp [H, pathProduct]
  have hshift (w : EnvPath) : pathProduct s ((t,f)::xs) w = H (shift d w) := by
    rw [hH, pathProduct_shift hst xs ht]
    change f.toFun (w d) * pathProduct s xs w = f.toFun (w (d+0)) * pathProduct s xs w
    rw [add_zero]
  filter_upwards [envShift_rows d,
    ae_ae_K d FullEnvironmentIdentification.envKernel_normal] with η hrow hnormal
  have hmap : (envKernel η).map (shift d) = (envKernel ∘ₖ K d) η :=
    (Kernel.map_apply _ (measurable_shift d) η).symm.trans hrow
  have hi : Integrable H ((envKernel ∘ₖ K d) η) :=
    pathProduct_integrable t ((t,f)::xs) _
  calc
    _ = ∫ w, H (shift d w) ∂envKernel η := integral_congr_ae (.of_forall hshift)
    _ = ∫ w, H w ∂((envKernel ∘ₖ K d) η) := by
      rw [← hmap, integral_map (measurable_shift d).aemeasurable
        (pathProduct_measurable t ((t,f)::xs)).aestronglyMeasurable]
    _ = ∫ x, ∫ w, H w ∂envKernel x ∂K d η := Kernel.integral_comp hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hnormal] with x hx
      rw [← integral_const_mul]
      exact integral_congr_ae (hx.mono fun w hw => by rw [hH, hw])

private theorem nested_ae (xs : List Observation) (s : ℝ≥0)
    (hs : ∀ p ∈ xs, s ≤ p.1) (hxs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ᵐ η ∂palmLaw, (∫ w, pathProduct s xs w ∂envKernel η) = nestedValue s xs η := by
  induction xs generalizing s with
  | nil =>
    have h := (memLp_const (1 : ℝ) (μ := palmLaw) (p := 2)).coeFn_toLp
    filter_upwards [h] with η hη
    change (∫ _ : EnvPath, (1 : ℝ) ∂envKernel η) = _
    simp only [nestedValue, integral_const, smul_eq_mul, mul_one, probReal_univ]
    exact hη.symm
  | cons p xs ih =>
    obtain ⟨t,f⟩ := p
    have hst : s ≤ t := hs (t,f) (by simp)
    obtain ⟨ht, htail⟩ := List.pairwise_cons.mp hxs
    let v := nestedValue t xs
    let g (η : Conf) := f.toFun η * v η
    have hg : MemLp g 2 palmLaw := memLp_mul_test f v
    let gLp := hg.toLp g
    have hc : nestedValue s ((t,f)::xs) = RelativeForm.relativeForm.semigroup (t-s) gLp := by
      rw [nestedValue]
    have hrep : (fun x : Conf => f.toFun x *
        (∫ w, pathProduct t xs w ∂envKernel x)) =ᵐ[palmLaw] (fun x : Conf => gLp x) := by
      filter_upwards [ih t ht htail, hg.coeFn_toLp] with x hx hgx
      rw [hx, show gLp x = g x from hgx]
    filter_upwards [integrate_cons hst f xs ht, ae_ae_K (t-s) hrep,
      EnvironmentRowIdentification.kernelRepresents (t-s) gLp] with η hη hrow hsemi
    rw [hη, hc, hsemi]
    exact integral_congr_ae hrow

/-- The pinned ordinary semigroup gives every ordered bounded-Borel
finite-dimensional mixed moment, rowwise and under the stationary law. -/
theorem ginInf_nestedSemigroup : NestedSemigroupTarget := by
  intro xs hxs
  have hx (w : EnvPath) :
      pathProduct 0 xs w = (xs.map fun p => p.2.toFun (w p.1)).prod := by
    simp [pathProduct]
  have hae := nested_ae xs 0 (fun _ _ => zero_le) hxs
  refine ⟨hae.mono fun η hη => (integral_congr_ae (.of_forall fun w => (hx w).symm)).trans hη, ?_⟩
  simp_rw [← hx]
  have hi : Integrable (pathProduct 0 xs) (envKernel ∘ₘ palmLaw) :=
    pathProduct_integrable 0 xs _
  rw [FullEnvironmentIdentification.envLaw_eq_bind]
  change (∫ w, pathProduct 0 xs w ∂(envKernel ∘ₘ palmLaw)) = _
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  simpa only [Kernel.const_apply] using integral_congr_ae hae

/-- The physical stationary environment and its ordinary relative semigroup. -/
def D2c : Prop :=
  countedWindow (Metric.ball (0 : ℂ) 1) = rootLaw ∧
  IsMarkovKernel envKernel ∧ IsProbabilityMeasure envLaw ∧
  envLaw = palmLaw.bind envKernel ∧
  (∀ᵐ η ∂palmLaw, ∀ᵐ w ∂envKernel η, w 0 = η) ∧
  (∀ᵐ q ∂M, (Pxy q).map envPath = envKernel q.2) ∧
  (∀ r : ℝ≥0, palmLaw.bind (K r) = palmLaw ∧
    (palmLaw ⊗ₘ K r).map Prod.swap = palmLaw ⊗ₘ K r) ∧
  (∀ s t : ℝ≥0, ∀ᵐ η ∂palmLaw, (K t ∘ₖ K s) η = K (s+t) η) ∧
  envMarkov ∧ ShiftLaw envKernel palmLaw ∧
  (∀ s : ℝ≥0, envLaw.map (shift s) = envLaw) ∧
  (∀ T : ℝ≥0, envLaw.map (revSeg T) = envLaw.map (seg T)) ∧
  (∀ (r : ℝ≥0) (f : RelativeForm.V),
    (fun η => RelativeForm.relativeForm.semigroup r f η) =ᵐ[palmLaw] ClosedForm.act (K r) f)

/-- All conclusions of the frozen environment contract with the upstream
coupled-path and covariance statements already discharged. -/
theorem ginInf_environmentIdentification : D2c := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ :=
    FullEnvironmentIdentification.ginInf_environmentPath
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,
    EnvironmentRowIdentification.kernelRepresents⟩

/-- The D3 clauses used in the frozen dependency-form contract. -/
def D3Projection : Prop :=
  IsMarkovKernel rootKernel ∧
  (∀ᵐ q ∂M, centerKernel q = rootKernel q.2) ∧
  (∀ᵐ η ∂palmLaw, ∀ᵐ w ∂rootKernel η, w 0 = (0,η))

/-- The frozen D2c target in the original dependency form. -/
def FullEnvironmentTarget : Prop :=
  JointCoupledIdentification.pathTarget → D3Projection → D2c

theorem ginInf_fullEnvironmentIdentification : FullEnvironmentTarget :=
  fun _ _ => ginInf_environmentIdentification

end Ginibre.Dyn.FullEnvironmentEndpoint
