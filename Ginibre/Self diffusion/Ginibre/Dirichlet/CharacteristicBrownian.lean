import Ginibre.Dirichlet.GeneratorMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! Characteristic functions of joint Brownian increments and the deterministic
finite-variation step in the exponential martingale argument. -/

noncomputable section

namespace Ginibre.Dirichlet.CharacteristicBrownian

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open MeasureTheory.Measure (infinitePi infinitePi_map_curry)
open scoped ENNReal NNReal Topology BigOperators

section Gaussian

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The variance parameter is time, including the degenerate time zero. -/
def gaussianProduct (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

/-- The ordinary Euclidean pairing, expressed on the plain finite product. -/
def frequency (θ x : ι → ℝ) : ℝ := ∑ i, θ i * x i

/-- Half the squared Euclidean length of the frequency. -/
def halfSq (θ : ι → ℝ) : ℝ := (∑ i, (θ i)^2) / 2

def phase (θ x : ι → ℝ) : ℂ :=
  Complex.exp ((frequency θ x : ℂ) * Complex.I)

theorem norm_phase (θ x : ι → ℝ) : ‖phase θ x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem continuous_phase (θ : ι → ℝ) : Continuous (phase θ) := by
  unfold phase frequency
  fun_prop

omit [Fintype ι] in
private theorem dual_single [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (i : ι) (r : ℝ) :
    L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i r) =
      L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1) * r := by
  have h := (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)).map_smul r (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, one_mul, ContinuousLinearMap.comp_apply, mul_comm r] using h

private theorem dual_frequency [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = frequency (fun i => L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)) x := by
  calc
    L x = ∑ i, L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i) (x i) :=
      (ContinuousLinearMap.sum_comp_single ℝ _ L x).symm
    _ = _ := Finset.sum_congr rfl fun i _ => dual_single L i (x i)

private theorem charFunDual_gaussianProduct [DecidableEq ι] (v : ℝ≥0) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (gaussianProduct v) L =
      Complex.exp (-(v : ℂ) * (halfSq (fun i =>
        L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)) : ℝ)) := by
  let θ (i : ι) := L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)
  have h (i : ι) : charFunDual (gaussianReal 0 v)
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) =
      Complex.exp (-(v : ℂ) * (θ i : ℂ)^2 / 2) := by
    rw [← show charFun (gaussianReal 0 v) (θ i) =
      charFunDual (gaussianReal 0 v) (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) by
        rw [charFun_apply_real, charFunDual_apply]
        apply integral_congr_ae
        exact .of_forall fun r => by
          change Complex.exp ((θ i : ℂ) * r * Complex.I) =
            Complex.exp ((L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i r) : ℂ) * Complex.I)
          rw [dual_single, Complex.ofReal_mul],
      charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    ring
  rw [gaussianProduct, charFunDual_pi]
  simp_rw [h]
  rw [← Complex.exp_sum]
  congr 1
  simp only [halfSq, θ, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- Equality of all restricted joint characteristic functions pins the exact
product law as an equality of finite measures, including null past events. -/
theorem restricted_gaussian_of_characteristic {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} {Y : Ω → (ι → ℝ)} (hY : Measurable Y) (v : ℝ≥0)
    (h : ∀ θ : ι → ℝ, (∫ w in A, phase θ (Y w) ∂P) =
      (P.real A : ℂ) * Complex.exp (-(v : ℂ) * (halfSq θ : ℝ))) :
    (P.restrict A).map Y = P A • gaussianProduct v := by
  classical
  let μ := (P.restrict A).map Y
  let ν := P A • (gaussianProduct v : Measure (ι → ℝ))
  have : IsFiniteMeasure μ := (P.restrict A).isFiniteMeasure_map Y
  have : IsProbabilityMeasure (gaussianProduct (ι := ι) v) := by
    unfold gaussianProduct
    infer_instance
  have : IsFiniteMeasure ν := ⟨by change P A * gaussianProduct (ι := ι) v univ < ⊤; simp⟩
  apply Measure.ext_of_charFunDual
  funext L
  let θ (i : ι) := L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i 1)
  have h₁ : charFunDual μ L = ∫ w in A, phase θ (Y w) ∂P := by
    rw [charFunDual_apply]
    have hc : Continuous (fun x : ι → ℝ => Complex.exp ((L x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
    calc
      _ = ∫ w in A, Complex.exp ((L (Y w) : ℂ) * Complex.I) ∂P :=
        integral_map hY.aemeasurable hc.aestronglyMeasurable
      _ = _ := integral_congr_ae (.of_forall fun w => by
        change Complex.exp ((L (Y w) : ℂ) * Complex.I) = phase θ (Y w)
        rw [phase, dual_frequency L])
  have h₂ : charFunDual ν L = (P.real A : ℂ) * charFunDual (gaussianProduct v) L := by
    simp only [ν, charFunDual_apply, integral_smul_measure, measureReal_def, Complex.real_smul]
  exact h₁.trans ((h θ).trans (by rw [h₂, charFunDual_gaussianProduct]))

/-- The product increment law also gives every restricted Fourier test. -/
theorem characteristic_of_restricted_gaussian {P : Measure Ω}
    {A : Set Ω} {Y : Ω → (ι → ℝ)} (hY : Measurable Y) {v : ℝ≥0}
    (h : (P.restrict A).map Y = P A • gaussianProduct v) (θ : ι → ℝ) :
    (∫ w in A, phase θ (Y w) ∂P) =
      (P.real A : ℂ) * Complex.exp (-(v : ℂ) * (halfSq θ : ℝ)) := by
  classical
  let L : StrongDual ℝ (ι → ℝ) := ∑ j, θ j • ContinuousLinearMap.proj j
  have hL (x : ι → ℝ) : L x = frequency θ x := by
    simp [L, frequency]
  have hθ (j : ι) : L (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) j 1) = θ j := by
    rw [hL, frequency, ContinuousLinearMap.single_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  have he := charFunDual_gaussianProduct v L
  simp_rw [hθ] at he
  calc
    _ = ∫ x, phase θ x ∂(P.restrict A).map Y :=
      (integral_map hY.aemeasurable (continuous_phase θ).aestronglyMeasurable).symm
    _ = (P.real A : ℂ) * (∫ x, phase θ x ∂gaussianProduct v) := by
      rw [h, integral_smul_measure, Complex.real_smul, measureReal_def]
    _ = _ := by
      congr 1
      simpa only [charFunDual_apply, hL, phase] using he

end Gaussian

section Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- Integrate a martingale increment against a bounded complex past multiplier. -/
theorem martingale_weighted_setIntegral {Z : ℝ≥0 → Ω → ℂ} (hZ : Martingale Z F P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    {g : Ω → ℂ} (hg : StronglyMeasurable[F s] g)
    {C : ℝ} (hC : ∀ᵐ w ∂P, ‖g w‖ ≤ C) :
    (∫ w in A, g w * Z t w ∂P) = ∫ w in A, g w * Z s w ∂P := by
  have hi (r : ℝ≥0) : Integrable (fun w => g w * Z r w) P := by
    apply ((hZ.integrable r).norm.const_mul C).mono'
      (((hg.mono (F.le s)).mul ((hZ.stronglyMeasurable r).mono (F.le r))).aestronglyMeasurable)
    filter_upwards [hC] with w hw
    change ‖g w * Z r w‖ ≤ C * ‖Z r w‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [← setIntegral_condExp (F.le s) (hi t) hA]
  have h := condExp_bilin_of_stronglyMeasurable_left
    (m := F s) (μ := P) (ContinuousLinearMap.mul ℝ ℂ) hg (hi t) (hZ.integrable t)
  apply setIntegral_congr_ae (F.le s A hA)
  filter_upwards [h, hZ.condExp_ae_eq hst] with w hw hw' _
  exact hw.trans (congrArg (g w * ·) hw')

private theorem frequency_sub {ι : Type*} [Fintype ι] (θ x y : ι → ℝ) :
    frequency θ (x-y) = frequency θ x - frequency θ y := by
  simp only [frequency, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem phase_zero {ι : Type*} [Fintype ι] (θ : ι → ℝ) : phase θ 0 = 1 := by
  simp [phase, frequency]

/-- The compensated exponential in the Markov sign. -/
def exponential {ι : Type*} [Fintype ι] (X : ℝ≥0 → Ω → (ι → ℝ)) (θ : ι → ℝ)
    (t : ℝ≥0) (w : Ω) : ℂ :=
  Complex.exp ((t : ℝ) * (halfSq θ : ℂ)) * phase θ (X t w)

/-- The reversible phase at the earlier time is a bounded past multiplier.
The compensated identity yields the joint Gaussian characteristic function. -/
theorem increment_characteristic {ι : Type*} [Fintype ι]
    {X : ℝ≥0 → Ω → (ι → ℝ)} (hX : Adapted F X)
    (h : ∀ θ, Martingale (exponential X θ) F P)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ w in A, phase θ (X t w - X s w) ∂P) =
      (P.real A : ℂ) * Complex.exp (-((t-s : ℝ≥0) : ℂ) * (halfSq θ : ℝ)) := by
  let g (w : Ω) := phase θ (-X s w)
  have hg : StronglyMeasurable[F s] g := by
    exact ((continuous_phase θ).measurable.comp ((hX s).neg)).stronglyMeasurable
  have hG : ∀ᵐ w ∂P, ‖g w‖ ≤ 1 := .of_forall fun w => (norm_phase _ _).le
  have hmul (r : ℝ≥0) (w : Ω) : g w * exponential X θ r w =
      Complex.exp ((r : ℝ) * (halfSq θ : ℂ)) * phase θ (X r w - X s w) := by
    rw [exponential, mul_left_comm]
    congr 1
    dsimp only [g]
    rw [show -X s w = 0 - X s w by simp, phase, phase, phase,
      ← Complex.exp_add, frequency_sub, frequency_sub]
    simp only [frequency, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub,
      Complex.ofReal_neg, Complex.ofReal_sub]
    congr 1
    ring
  have he := martingale_weighted_setIntegral (h θ) hst hA hg hG
  simp_rw [hmul, sub_self, phase_zero, setIntegral_const, 
    Complex.real_smul, integral_const_mul, mul_one] at he
  rw [mul_comm (P.real A : ℂ)] at he
  have he' : (∫ w in A, phase θ (X t w - X s w) ∂P) =
      Complex.exp (-((t : ℝ) * (halfSq θ : ℂ))) *
        (Complex.exp ((s : ℝ) * (halfSq θ : ℂ)) * (P.real A : ℂ)) := by
    rw [← he, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [he', ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  rw [NNReal.coe_sub hst]
  push_cast
  ring

/-- Conditional Lévy identity in the common filtration, in addition to its
form integrated over a past event. -/
theorem increment_condExp {ι : Type*} [Fintype ι]
    {X : ℝ≥0 → Ω → (ι → ℝ)} (hX : Adapted F X)
    (h : ∀ θ, Martingale (exponential X θ) F P)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    P[(fun w => phase θ (X t w - X s w)) | F s] =ᵐ[P]
      fun _ => Complex.exp (-((t-s : ℝ≥0) : ℂ) * (halfSq θ : ℝ)) := by
  let z := Complex.exp (-((t-s : ℝ≥0) : ℂ) * (halfSq θ : ℝ))
  have hp : Integrable (fun w => phase θ (X t w - X s w)) P :=
    Integrable.of_bound ((continuous_phase θ).measurable.comp
      (((hX t).mono (F.le t) le_rfl).sub ((hX s).mono (F.le s) le_rfl))).aestronglyMeasurable
        1 (.of_forall fun w => (norm_phase θ _).le)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hp
    (fun _ _ _ => (integrable_const z).integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_const, Complex.real_smul]
  exact (increment_characteristic hX h θ hst hA).symm

end Martingale

section Families

variable {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)

/-- The two planar coordinates, in the frozen real-imaginary order. -/
def coord (j : Fin 2) (z : ℂ) : ℝ := if j = 0 then z.re else z.im

theorem measurable_coord (j : Fin 2) : Measurable (coord j) := by
  have hc : Continuous (coord j) := by
    unfold coord
    split
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  exact hc.measurable

theorem coord_sub (j : Fin 2) (x y : ℂ) : coord j (x-y) = coord j x - coord j y := by
  by_cases h : j = 0 <;> simp [coord,h]

/-- Assemble the joint real vector for a finite set of distinct labels. -/
def array (B : ι → ℝ≥0 → Ω → ℂ) (A : Finset ι) (t : ℝ≥0) (w : Ω) (j : A × Fin 2) :=
  coord j.2 (B j.1 t w)

/-- Gaussian future increments against every event of a single common past. -/
def RestrictedIncrements (B : ι → ℝ≥0 → Ω → ℂ) : Prop :=
  ∀ (A : Finset ι) (s t : ℝ≥0), s ≤ t → ∀ C : Set Ω, MeasurableSet[F s] C →
    (P.restrict C).map (fun w (j : A × Fin 2) => coord j.2 (B j.1 t w - B j.1 s w)) =
      P C • gaussianProduct (t-s)

/-- Continuous Brownian drivers on a common filtration, with the full
finite-label increment law. -/
def BrownianFamily (B : ι → ℝ≥0 → Ω → ℂ) : Prop :=
  (∀ i, Adapted F (B i)) ∧
    (∀ᵐ w ∂P, ∀ i, B i 0 w = 0 ∧ Continuous (fun t => B i t w)) ∧
    RestrictedIncrements P F B

variable {P F}

theorem array_adapted {B : ι → ℝ≥0 → Ω → ℂ} (hB : ∀ i, Adapted F (B i)) (A : Finset ι) :
    Adapted F (array B A) := by
  intro t
  let : MeasurableSpace Ω := F t
  exact measurable_pi_iff.mpr fun j => (measurable_coord j.2).comp (hB j.1 t)

omit [MeasurableSpace Ω] in
private theorem array_sub (B : ι → ℝ≥0 → Ω → ℂ) (A : Finset ι) (s t : ℝ≥0) (w : Ω) :
    array B A t w - array B A s w = fun (j : A × Fin 2) => coord j.2 (B j.1 t w - B j.1 s w) := by
  funext j
  exact (coord_sub j.2 _ _).symm

/-- The joint exponential tests for each finite label set prove the full
finite-label Brownian law, including the variance-zero increment. -/
theorem brownianFamily_of_exponential [IsFiniteMeasure P]
    {B : ι → ℝ≥0 → Ω → ℂ} (hB : ∀ i, Adapted F (B i))
    (hc : ∀ᵐ w ∂P, ∀ i, B i 0 w = 0 ∧ Continuous (fun t => B i t w))
    (hM : ∀ (A : Finset ι) (θ : (A × Fin 2) → ℝ),
      Martingale (exponential (array B A) θ) F P) :
    BrownianFamily P F B := by
  refine ⟨hB,hc,fun A s t hst C hC => ?_⟩
  have hs := array_adapted hB A s
  have ht := array_adapted hB A t
  rw [show (fun w (j : A × Fin 2) => coord j.2 (B j.1 t w - B j.1 s w)) =
    (fun w => array B A t w - array B A s w) from funext (fun w => (array_sub B A s t w).symm)]
  exact restricted_gaussian_of_characteristic
    ((ht.mono (F.le t) le_rfl).sub (hs.mono (F.le s) le_rfl)) (t-s)
    (fun θ => increment_characteristic (array_adapted hB A) (hM A) θ hst hC)

end Families

section IndependentIncrements

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Sub E] [MeasurableSub₂ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- If all deterministic increment laws factor against a common past,
the increments along every ordered grid are independent. -/
theorem independentIncrements_of_restricted {X : ℝ≥0 → Ω → E} (hX : Adapted F X)
    (h : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {C : Set Ω}, MeasurableSet[F s] C →
      ∀ {D : Set E}, MeasurableSet D →
        P (C ∩ (fun w => X t w - X s w) ⁻¹' D) = P C * P ((fun w => X t w - X s w) ⁻¹' D)) :
    HasIndepIncrements X P := by
  intro n t ht
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro I S hS
  let D (i : Fin n) := (fun w => X (t i.succ) w - X (t i.castSucc) w) ⁻¹' S i
  change P (⋂ i ∈ I, D i) = ∏ i ∈ I, P (D i)
  revert hS
  refine I.induction_on_max (by simp) ?_
  intro i J hJ ih hS
  have hmem : i ∉ J := fun hi => (hJ i hi).false
  have hMeas : MeasurableSet[F (t i.castSucc)] (⋂ j ∈ J, D j) := by
    apply J.measurableSet_biInter
    intro j hj
    have hstep : j.succ ≤ i.castSucc := by exact Fin.le_iff_val_le_val.mpr (hJ j hj)
    have hj₁ := (hX (t j.succ)).mono (F.mono (ht hstep)) le_rfl
    have hj₂ := (hX (t j.castSucc)).mono
      (F.mono (ht ((Fin.castSucc_le_succ j).trans hstep))) le_rfl
    exact (hj₁.sub hj₂) (hS j (Finset.mem_insert_of_mem hj))
  rw [Finset.set_biInter_insert, Finset.prod_insert hmem, inter_comm,
    h (ht (Fin.castSucc_le_succ i)) hMeas (hS i (Finset.mem_insert_self _ _)),
    ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)), mul_comm]

end IndependentIncrements

section BrownianPathIndependence

variable {Ω ι κ V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Regroup an independent array along its first coordinate. -/
theorem independent_curry {X : ι → κ → Ω → V} (hX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : ι × κ) => X p.1 p.2) P) :
    iIndepFun (fun i w j => X i j w) P := by
  let μ i j := P.map (X i j)
  have (i : ι) (j : κ) : IsProbabilityMeasure (μ i j) :=
    (Measure.isProbabilityMeasure_map_iff (hX i j).aemeasurable).2 inferInstance
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun (p : ι × κ) => hX p.1 p.2)).mp h
  have he (i : ι) : P.map (fun w j => X i j w) = infinitePi (μ i) := by
    have hi := (iIndepFun_iff_map_fun_eq_infinitePi_map (hX i)).mp
      (h.precomp (g := fun j => (i,j)) (fun a b e => congrArg Prod.snd e))
    exact hi
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i =>
    measurable_pi_iff.mpr (hX i))).mpr ?_
  simp_rw [he]
  let e := MeasurableEquiv.curry ι κ V
  change P.map ((e : _ → _) ∘ (fun w (p : ι × κ) => X p.1 p.2 w)) = _
  rw [← Measure.map_map e.measurable (measurable_pi_iff.mpr fun p => hX p.1 p.2), hmap]
  exact infinitePi_map_curry μ

/-- Independence of the rows and of the coordinates inside each row gives
independence of the columns as entire vectors. -/
theorem independent_transpose {X : ι → κ → Ω → V} (hX : ∀ i j, Measurable (X i j))
    (h₁ : iIndepFun (fun i w j => X i j w) P) (h₂ : ∀ i, iIndepFun (X i) P) :
    iIndepFun (fun j w i => X i j w) P :=
  independent_curry (fun j i => hX i j)
    ((iIndepFun_uncurry' hX h₁ h₂).precomp (Equiv.prodComm κ ι).injective)

end BrownianPathIndependence

section Paths

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ι → ℝ≥0 → Ω → ℂ}

private def decode {I : Type*} (a : I × Fin 2 → ℝ) (i : I) : ℂ :=
  ⟨a (i,0), a (i,1)⟩

private theorem measurable_mk_complex {A : Type*} [MeasurableSpace A] {f g : A → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => (⟨f a,g a⟩ : ℂ)) := by
  have h (a : A) : (⟨f a,g a⟩ : ℂ) = Complex.equivRealProdCLM.symm (f a,g a) := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [funext h]
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hf.prodMk hg)

private theorem measurable_decode {I : Type*} (i : I) :
    Measurable (fun a : I × Fin 2 → ℝ => decode a i) :=
  measurable_mk_complex (measurable_pi_apply (i,0)) (measurable_pi_apply (i,1))

omit [MeasurableSpace Ω] in
private theorem decode_sub (A : Finset ι) (s t : ℝ≥0) (w : Ω) (i : A) :
    decode (array B A t w - array B A s w) i = B i t w - B i s w := by
  rw [array_sub]
  apply Complex.ext <;> simp [decode,coord]

private theorem joint_increment_independent (h : BrownianFamily P F B)
    (A : Finset ι) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun i : A => fun w => B i t w - B i s w) P := by
  let X (j : A × Fin 2) (w : Ω) := (array B A t w - array B A s w) j
  have hm (j : A × Fin 2) : Measurable (X j) :=
    (measurable_pi_apply j).comp (((array_adapted h.1 A t).mono (F.le t) le_rfl).sub
      ((array_adapted h.1 A s).mono (F.le s) le_rfl))
  have he := h.2.2 A s t hst univ MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,one_smul] at he
  have he' : P.map (fun w j => X j w) = gaussianProduct (t-s) :=
    (congrArg (fun f => P.map f) (funext (array_sub B A s t))).trans he
  have hj (j : A × Fin 2) : P.map (X j) = gaussianReal 0 (t-s) := by
    calc
      _ = (P.map (fun w j => X j w)).map (fun a => a j) :=
        (Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.mpr hm)).symm
      _ = _ := by rw [he']; exact (measurePreserving_eval (fun _ : A × Fin 2 => gaussianReal 0 (t-s)) j).map_eq
  have hi : iIndepFun X P := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (hm j).aemeasurable)).mpr (by rw [he']; simp_rw [hj]; rfl)
  have hc := independent_curry (fun (i : A) (j : Fin 2) => hm (i,j)) hi
  have hh := hc.comp (fun _ a => (⟨a 0,a 1⟩ : ℂ))
    (fun _ => measurable_mk_complex (measurable_pi_apply 0) (measurable_pi_apply 1))
  convert hh using 1
  funext i w
  exact (decode_sub (B := B) A s t w i).symm

private theorem array_independentIncrements (h : BrownianFamily P F B) (A : Finset ι) :
    HasIndepIncrements (array B A) P := by
  refine independentIncrements_of_restricted (array_adapted h.1 A) ?_
  intro s t hst C hC D hD
  let d (w : Ω) := array B A t w - array B A s w
  have hd : Measurable d := ((array_adapted h.1 A t).mono (F.le t) le_rfl).sub
    ((array_adapted h.1 A s).mono (F.le s) le_rfl)
  have hmap := h.2.2 A s t hst C hC
  have hmarg := h.2.2 A s t hst univ MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,one_smul] at hmarg
  have hmarg' : P.map d = gaussianProduct (t-s) :=
    (congrArg (fun f => P.map f) (funext (array_sub B A s t))).trans hmarg
  have hmap' : (P.restrict C).map d = P C • P.map d := by
    rw [hmarg']
    exact (congrArg (fun f => (P.restrict C).map f)
      (funext (array_sub B A s t))).trans hmap
  have hq := congrArg (fun Q : Measure (A × Fin 2 → ℝ) => Q D) hmap'
  simpa only [Measure.map_apply hd hD, Measure.restrict_apply (hd hD), inter_comm,
    Measure.smul_apply, smul_eq_mul] using hq

private theorem paths_independent_eval (h : BrownianFamily P F B) :
    iIndepFun (fun i w t => B i t w) P := by
  classical
  apply iIndepFun.iIndepFun_process (fun i t => (h.1 i t).mono (F.le t) le_rfl)
  intro A J
  let S := insert (0 : ℝ≥0) (Finset.univ.biUnion J)
  have hS : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨0,hS⟩)
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let grid (k : ℕ) : ℝ≥0 := (e ⟨min n k, Nat.lt_succ_of_le (min_le_left _ _)⟩).val
  have hg : Monotone grid := fun a b hab => e.monotone (Fin.le_iff_val_le_val.mpr (min_le_min_left n hab))
  have hg₀ : grid 0 = 0 := by
    have hb : (⟨min n 0, Nat.lt_succ_of_le (min_le_left n 0)⟩ : Fin (n+1)) ≤ e.symm ⟨0,hS⟩ := by
      simp
    have hle : grid 0 ≤ (e (e.symm ⟨0,hS⟩)).val := e.monotone hb
    exact le_antisymm (by simpa only [OrderIso.apply_symm_apply] using hle) zero_le
  let d (k : ℕ) (i : A) (w : Ω) := B i (grid (k+1)) w - B i (grid k) w
  have hd (k : ℕ) (i : A) : Measurable (d k i) :=
    ((h.1 i _).mono (F.le _) le_rfl).sub ((h.1 i _).mono (F.le _) le_rfl)
  have ht : iIndepFun (fun k w i => d k i w) P := by
    have he := ((array_independentIncrements h A).nat hg).comp
      (fun _ a i => decode a i) (fun _ => measurable_pi_iff.mpr measurable_decode)
    convert he using 1
    funext k w i
    exact (decode_sub (B := B) A (grid k) (grid (k+1)) w i).symm
  have hcol := independent_transpose hd ht (fun k => joint_increment_independent h A (hg (Nat.le_succ k)))
  have hmem (i : A) (j : J i) : j.val ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,j.property⟩)
  let idx (i : A) (j : J i) := (e.symm ⟨j.val,hmem i j⟩).val
  have hidx (i : A) (j : J i) : grid (idx i j) = j.val := by
    have hle : idx i j ≤ n := Nat.le_of_lt_succ (e.symm ⟨j.val,hmem i j⟩).isLt
    simp [grid,idx, min_eq_right hle]
  let evalSum (i : A) (a : ℕ → ℂ) (j : J i) := ∑ k ∈ Finset.range (idx i j), a k
  have hmeas i : Measurable (evalSum i) :=
    measurable_pi_iff.mpr fun j => (Finset.range (idx i j)).measurable_sum
      (fun k _ => (measurable_pi_apply k : Measurable (fun a : ℕ → ℂ => a k)))
  refine (hcol.comp evalSum hmeas).congr (fun i => h.2.1.mono fun w hw => ?_)
  funext j
  change (∑ k ∈ Finset.range (idx i j), (B i (grid (k+1)) w - B i (grid k) w)) = B i j.val w
  calc
    _ = B i (grid (idx i j)) w - B i (grid 0) w :=
      Finset.sum_range_sub (fun k => B i (grid k) w) (idx i j)
    _ = _ := by rw [hidx, hg₀, (hw i).1, sub_zero]

/-- The path-valued drivers can be chosen Borel and mutually independent. All
their evaluations agree with the original drivers on one full event. -/
theorem exists_independent_paths (h : BrownianFamily P F B) :
    ∃ W : ι → Ω → C(ℝ≥0,ℂ),
      (∀ i, Measurable (W i)) ∧ iIndepFun W P ∧
        ∀ᵐ w ∂P, ∀ i t, W i w t = B i t w := by
  classical
  let G := {w : Ω | ∀ i, B i 0 w = 0 ∧ Continuous (fun t => B i t w)}
  have hG : P Gᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (h.2.1.mono fun _ hw => not_not_intro hw)
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null hG
  let W (i : ι) (w : Ω) : C(ℝ≥0,ℂ) :=
    if hw : w ∈ N then ContinuousMap.const _ 0 else
      ⟨fun t => B i t w, (not_not.mp (fun ha => hw (hN ha)) i).2⟩
  have he (i : ι) (w : Ω) (t : ℝ≥0) : W i w t = Nᶜ.indicator (B i t) w := by
    by_cases hw : w ∈ N <;> simp [W,hw]
  have hw (i : ι) : Measurable (W i) := ContinuousMap.measurable_iff_eval.mpr fun t => by
    simp_rw [he]
    exact ((h.1 i t).mono (F.le t) le_rfl).indicator hNm.compl
  have hfull : ∀ᵐ w ∂P, ∀ i t, W i w t = B i t w :=
    (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun w hn i t => by simp [W,hn]
  refine ⟨W,hw,?_,hfull⟩
  have hi := (paths_independent_eval h).process_congr (fun i t =>
    hfull.mono fun _ q => (q i t).symm)
  rw [iIndepFun_iff_iIndep] at hi ⊢
  have hr : ContinuousMap.measurableSpace (X := ℝ≥0) (Y := ℂ) =
      MeasurableSpace.pi.comap (fun w : C(ℝ≥0,ℂ) => (w : ℝ≥0 → ℂ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, comp_def]
  simpa only [hr, MeasurableSpace.comap_comp, comp_def] using hi

end Paths

section Disintegration

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {m : Measure X} [SigmaFinite m] {K : Kernel X Ω} {initial : Ω → X}

omit [SigmaFinite m] in
/-- Testing a mixture at its time-zero state restricts the mixing measure
when each row starts at its own parameter. -/
theorem bind_initial_inter (hi : Measurable initial)
    (hstart : ∀ᵐ x ∂m, ∀ᵐ w ∂K x, initial w = x)
    {D : Set X} (hD : MeasurableSet D) {U : Set Ω} (hU : MeasurableSet U) :
    (m.bind K) (initial ⁻¹' D ∩ U) = ∫⁻ x in D, K x U ∂m := by
  rw [Measure.bind_apply ((hi hD).inter hU) K.aemeasurable, ← lintegral_indicator hD]
  apply lintegral_congr_ae
  filter_upwards [hstart] with x hx
  by_cases hxD : x ∈ D
  · rw [indicator_of_mem hxD]
    exact measure_congr (hx.mono fun w hw => by simp [hw,hxD])
  · rw [indicator_of_notMem hxD]
    exact measure_eq_zero_iff_ae_notMem.mpr (hx.mono fun w hw => by simp [hw,hxD])

/-- Disintegrate countably many restricted increment tests in one full
set of rows. The history is used through the allowed tests with the
initial-state event adjoined. -/
theorem ae_row_tests [Countable ι] (hi : Measurable initial)
    (hstart : ∀ᵐ x ∂m, ∀ᵐ w ∂K x, initial w = x)
    (U V : ι → Set Ω) (hU : ∀ j, MeasurableSet (U j)) (hV : ∀ j, MeasurableSet (V j))
    (c : ι → ℝ≥0∞)
    (h : ∀ (j : ι) (D : Set X), MeasurableSet D →
      (m.bind K) (initial ⁻¹' D ∩ (U j ∩ V j)) =
        c j * (m.bind K) (initial ⁻¹' D ∩ U j)) :
    ∀ᵐ x ∂m, ∀ j, K x (U j ∩ V j) = c j * K x (U j) := by
  rw [ae_all_iff]
  intro j
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (K.measurable_coe ((hU j).inter (hV j)))
    (measurable_const.mul (K.measurable_coe (hU j))) (fun D hD _ => ?_)
  have h' := h j D hD
  rw [bind_initial_inter hi hstart hD ((hU j).inter (hV j)),
    bind_initial_inter hi hstart hD (hU j)] at h'
  rw [lintegral_const_mul _ (K.measurable_coe (hU j))]
  exact h'

end Disintegration

section CommonRows

open MeasurableSpace

private def finiteInter {A : Type*} (g : ℕ → Set A) (s : Finset ℕ) : Set A := ⋂ n ∈ s, g n

private theorem finiteInter_isPiSystem {A : Type*} (g : ℕ → Set A) :
    IsPiSystem (range (finiteInter g)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s ∪ t, by ext x; simp [finiteInter,Finset.mem_union]; aesop⟩

private theorem finiteInter_generate {A : Type*} [MeasurableSpace A] [CountablyGenerated A] :
    MeasurableSpace.generateFrom (range (finiteInter (natGeneratingSequence A))) =
      ‹MeasurableSpace A› := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨s,rfl⟩
    exact s.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n
  · refine (generateFrom_natGeneratingSequence A).ge.trans ?_
    apply generateFrom_mono
    rintro _ ⟨n,rfl⟩
    exact ⟨{n},by simp [finiteInter]⟩

private theorem finiteInter_ext {A : Type*} [MeasurableSpace A] [CountablyGenerated A]
    {μ ν : Measure A} [IsFiniteMeasure μ]
    (h : ∀ s : Finset ℕ, μ (finiteInter (natGeneratingSequence A) s) =
      ν (finiteInter (natGeneratingSequence A) s)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (μ := μ) (ν := ν) (range (finiteInter (natGeneratingSequence A)))
    (fun _ : ℕ => (univ : Set A)) finiteInter_generate.symm (finiteInter_isPiSystem _) ?_
    (fun _ => ⟨∅,by simp [finiteInter]⟩) (fun _ => measure_ne_top _ _) ?_
  · exact iUnion_const (ι := ℕ) (univ : Set A)
  · rintro _ ⟨s,rfl⟩
    exact h s

variable {Ω X ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι] [Countable κ]
  {m : Measure X} [SigmaFinite m] {K : Kernel X Ω} [IsMarkovKernel K] {initial : Ω → X}
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ι → ℝ≥0 → Ω → ℂ}

/-- Disintegrate the exact product increment law simultaneously for every time
from a countable family. Both event classes are extended by finite-measure
uniqueness on their generating π-systems. -/
theorem ae_rows_restricted_on_times (q : κ → ℝ≥0)
    (hgen : ∀ j, @CountablyGenerated Ω (F (q j)))
    (hi : Measurable[F 0] initial)
    (hstart : ∀ᵐ x ∂m, ∀ᵐ w ∂K x, initial w = x)
    (hB : ∀ i t, Measurable (B i t)) (h : RestrictedIncrements (m.bind K) F B) :
    ∀ᵐ x ∂m, ∀ (A : Finset ι) (s t : κ), q s ≤ q t →
      ∀ C : Set Ω, MeasurableSet[F (q s)] C →
      ((K x).restrict C).map (fun w (j : A × Fin 2) =>
        coord j.2 (B j.1 (q t) w - B j.1 (q s) w)) =
        K x C • gaussianProduct (q t-q s) := by
  classical
  let J := {p : κ × κ // q p.1 ≤ q p.2}
  let T := Finset ι × J × Finset ℕ × Finset ℕ
  let g (s : κ) : ℕ → Set Ω := @natGeneratingSequence Ω (F (q s)) (hgen s)
  let C (j : T) := finiteInter (g j.2.1.val.1) j.2.2.1
  let D (A : Finset ι) (s : Finset ℕ) : Set (A × Fin 2 → ℝ) :=
    finiteInter (natGeneratingSequence _) s
  let Y (A : Finset ι) (s t : κ) (w : Ω) (j : A × Fin 2) :=
    coord j.2 (B j.1 (q t) w - B j.1 (q s) w)
  have hY (A : Finset ι) (s t : κ) : Measurable (Y A s t) :=
    measurable_pi_iff.mpr fun j => (measurable_coord j.2).comp
      ((hB j.1 (q t)).sub (hB j.1 (q s)))
  have hC (j : T) : MeasurableSet[F (q j.2.1.val.1)] (C j) := by
    let : MeasurableSpace Ω := F (q j.2.1.val.1)
    let : CountablyGenerated Ω := hgen j.2.1.val.1
    exact j.2.2.1.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n
  have hD (A : Finset ι) (l : Finset ℕ) : MeasurableSet (D A l) :=
    l.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n
  let U (j : T) := Y j.1 j.2.1.val.1 j.2.1.val.2 ⁻¹' D j.1 j.2.2.2
  let c (j : T) := gaussianProduct (q j.2.1.val.2-q j.2.1.val.1) (D j.1 j.2.2.2)
  have hU (j : T) : MeasurableSet (U j) := hY _ _ _ (hD _ _)
  have htest (j : T) (E : Set X) (hE : MeasurableSet E) :
      (m.bind K) (initial ⁻¹' E ∩ (C j ∩ U j)) =
        c j * (m.bind K) (initial ⁻¹' E ∩ C j) := by
    have hC' : MeasurableSet[F (q j.2.1.val.1)] (initial ⁻¹' E ∩ C j) :=
      ((hi.mono (F.mono zero_le) le_rfl) hE).inter (hC j)
    have hmap := h j.1 _ _ j.2.1.property _ hC'
    have hh := congrArg (fun μ : Measure (j.1 × Fin 2 → ℝ) => μ (D _ j.2.2.2)) hmap
    rw [Measure.map_apply (hY _ _ _) (hD _ _),Measure.restrict_apply (hU j),
      Measure.smul_apply,smul_eq_mul] at hh
    calc
      _ = (m.bind K) (U j ∩ (initial ⁻¹' E ∩ C j)) := congrArg (m.bind K) (by ac_rfl)
      _ = _ := hh.trans (mul_comm _ _)
  have hRow := ae_row_tests (hi.mono (F.le 0) le_rfl) hstart C U
    (fun j => F.le _ _ (hC j)) hU c htest
  filter_upwards [hRow] with x hx A s t hst E hE
  let j : J := ⟨(s,t),hst⟩
  let G := gaussianProduct (ι := A × Fin 2) (q t-q s)
  have : IsProbabilityMeasure G := by unfold G gaussianProduct; infer_instance
  have hDrow (l : Finset ℕ) :
      K x (E ∩ (Y A s t ⁻¹' D A l)) = G (D A l) * K x E := by
    let D' := Y A s t ⁻¹' D A l
    let μ := ((K x).restrict D').trim (F.le (q s))
    let ν := (G (D A l) • K x).trim (F.le (q s))
    have hEq : μ = ν := by
      let : MeasurableSpace Ω := F (q s)
      let : CountablyGenerated Ω := hgen s
      apply finiteInter_ext
      intro C'
      let C'' := finiteInter (g s) C'
      have hm : MeasurableSet C'' := hC (A,j,C',l)
      have he := hx (A,j,C',l)
      change μ C'' = ν C''
      rw [trim_measurableSet_eq _ hm,trim_measurableSet_eq _ hm,
        Measure.restrict_apply (F.le _ _ hm),Measure.smul_apply,smul_eq_mul]
      exact he
    have he := congrArg (fun ρ : @Measure Ω (F (q s)) => ρ E) hEq
    rw [trim_measurableSet_eq _ hE,trim_measurableSet_eq _ hE,
      Measure.restrict_apply (F.le _ _ hE),Measure.smul_apply,smul_eq_mul] at he
    exact he
  change ((K x).restrict E).map (Y A s t) = K x E • G
  have : IsFiniteMeasure (((K x).restrict E).map (Y A s t)) := Measure.isFiniteMeasure_map _ _
  apply finiteInter_ext
  intro l
  change ((K x).restrict E).map (Y A s t) (D A l) = (K x E • G) (D A l)
  rw [Measure.map_apply (hY _ _ _) (hD _ _),Measure.restrict_apply (hY _ _ _ (hD _ _)),
    Measure.smul_apply,smul_eq_mul,inter_comm,hDrow,mul_comm]

end CommonRows

section RealTimes

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ι → ℝ≥0 → Ω → ℂ}

private def rationalUpper (n : ℕ) (t : ℝ≥0) : ℚ≥0 :=
  (⌊(2 : ℝ≥0)^n * t⌋₊ + 1 : ℕ) / (2 : ℚ≥0)^n

private theorem rationalUpper_coe (n : ℕ) (t : ℝ≥0) :
    (rationalUpper n t : ℝ≥0) = AugmentedFiltration.upperDyadic n t := by
  simp only [rationalUpper, AugmentedFiltration.upperDyadic, NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast]
  rfl

private theorem rationalUpper_mono (n : ℕ) (s t : ℝ≥0) (h : s ≤ t) :
    (rationalUpper n s : ℝ≥0) ≤ (rationalUpper n t : ℝ≥0) := by
  simp only [rationalUpper, NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_left h (zero_le))) _)) zero_le

/-- Rational-time restricted product laws extend to all real times.
The earlier observation time is approached from above, so any event in
its past remains admissible without a right-continuity assumption. -/
theorem restrictedIncrements_of_rational {P : Measure Ω} [IsFiniteMeasure P]
    (hB : ∀ i t, Measurable (B i t)) (hc : ∀ᵐ w ∂P, ∀ i, Continuous (fun t => B i t w))
    (h : ∀ (A : Finset ι) (s t : ℚ≥0), (s:ℝ≥0) ≤ (t:ℝ≥0) →
      ∀ C : Set Ω, MeasurableSet[F (s:ℝ≥0)] C →
        (P.restrict C).map (fun w (j : A × Fin 2) =>
          coord j.2 (B j.1 (t:ℝ≥0) w - B j.1 (s:ℝ≥0) w)) =
          P C • gaussianProduct ((t:ℝ≥0)-(s:ℝ≥0))) :
    RestrictedIncrements P F B := by
  intro A s t hst C hC
  let q (n : ℕ) := (rationalUpper n s : ℝ≥0)
  let r (n : ℕ) := (rationalUpper n t : ℝ≥0)
  let Y (u v : ℝ≥0) (w : Ω) (j : A × Fin 2) := coord j.2 (B j.1 v w - B j.1 u w)
  have hY (u v : ℝ≥0) : Measurable (Y u v) := measurable_pi_iff.mpr fun j =>
    (measurable_coord j.2).comp ((hB j.1 v).sub (hB j.1 u))
  have hq : Tendsto q atTop (𝓝 s) := by simpa only [q, rationalUpper_coe] using
    AugmentedFiltration.upperDyadic_tendsto s
  have hr : Tendsto r atTop (𝓝 t) := by simpa only [r, rationalUpper_coe] using
    AugmentedFiltration.upperDyadic_tendsto t
  have hqr (n : ℕ) : q n ≤ r n := rationalUpper_mono n s t hst
  have hCs (n : ℕ) : MeasurableSet[F (q n)] C := F.mono
    (by simpa only [q, rationalUpper_coe] using (AugmentedFiltration.upperDyadic_lt_le n s).1.le) _ hC
  apply restricted_gaussian_of_characteristic (hY s t)
  intro θ
  let Φ (u v : ℝ≥0) (w : Ω) := phase θ (Y u v w)
  have hΦ (u v : ℝ≥0) : Measurable (Φ u v) := (continuous_phase θ).measurable.comp (hY u v)
  have hnorm (u v : ℝ≥0) (w : Ω) : ‖Φ u v w‖ = 1 := norm_phase _ _
  have hlim : Tendsto (fun n => ∫ w in C, Φ (q n) (r n) w ∂P) atTop
      (𝓝 (∫ w in C, Φ s t w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (μ := P.restrict C) (fun _ => 1)
      (fun n => (hΦ _ _).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun w => (hnorm _ _ w).le)
    filter_upwards [ae_restrict_of_ae hc] with w hw
    apply ((continuous_phase θ).continuousAt.tendsto).comp
    apply tendsto_pi_nhds.mpr
    intro j
    have h' := ((hw j.1).continuousAt.tendsto.comp hr).sub ((hw j.1).continuousAt.tendsto.comp hq)
    have hc' : Continuous (coord j.2) := by unfold coord; split <;> fun_prop
    exact hc'.continuousAt.tendsto.comp h'
  have he (n : ℕ) : (∫ w in C, Φ (q n) (r n) w ∂P) =
      (P.real C : ℂ) * Complex.exp (-((r n-q n : ℝ≥0) : ℂ) * (halfSq θ : ℝ)) :=
    characteristic_of_restricted_gaussian (hY _ _)
      (h A (rationalUpper n s) (rationalUpper n t) (hqr n) C (hCs n)) θ
  have hcont : Continuous (fun v : ℝ≥0 =>
      (P.real C : ℂ) * Complex.exp (-(v : ℂ) * (halfSq θ : ℝ))) := by
    fun_prop
  exact tendsto_nhds_unique hlim (((hcont.continuousAt.tendsto).comp (hr.sub hq)).congr (fun n => (he n).symm))

/-- The mixture law yields the Brownian future-increment law on one full
set of starting rows. Countable generation is used only at rational times. -/
theorem ae_rows_restricted [Countable ι] {m : Measure X} [SigmaFinite m]
    {K : Kernel X Ω} [IsMarkovKernel K] {initial : Ω → X}
    (hgen : ∀ q : ℚ≥0, @MeasurableSpace.CountablyGenerated Ω (F (q:ℝ≥0)))
    (hi : Measurable[F 0] initial)
    (hstart : ∀ᵐ x ∂m, ∀ᵐ w ∂K x, initial w = x)
    (hB : ∀ i t, Measurable (B i t))
    (hc : ∀ᵐ w ∂m.bind K, ∀ i, Continuous (fun t => B i t w))
    (h : RestrictedIncrements (m.bind K) F B) :
    ∀ᵐ x ∂m, RestrictedIncrements (K x) F B := by
  filter_upwards [ae_rows_restricted_on_times (fun q : ℚ≥0 => (q:ℝ≥0))
    hgen hi hstart hB h, Measure.ae_ae_of_ae_bind K.aemeasurable hc] with x hx hc'
  exact restrictedIncrements_of_rational hB hc' hx

/-- Replacing a completed past event by a raw representative preserves the
restricted law as an equality of measures. -/
theorem completed_restrictedIncrements {P : Measure Ω}
    (h : RestrictedIncrements P F B) (A : Finset ι) (s t : ℝ≥0) (hst : s ≤ t)
    (C : Set Ω) (hC : MeasurableSet[FiltrationTransportGeneric.completeAt P (F s)] C) :
    (P.restrict C).map (fun w (j : A × Fin 2) => coord j.2 (B j.1 t w - B j.1 s w)) =
      P C • gaussianProduct (t-s) := by
  obtain ⟨D,hD,hCD⟩ := hC
  rw [Measure.restrict_congr_set hCD, measure_congr hCD]
  exact h A s t hst D hD

end RealTimes

section CanonicalPast

open DiffusionUniqueness (Path ev past)

/-- For a rational horizon on continuous path space, the raw natural history
is generated by the rational evaluations up to that horizon. -/
theorem countablyGenerated_rational_past {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (t : ℚ≥0) : @MeasurableSpace.CountablyGenerated (Path X) (past (t:ℝ≥0)) := by
  let Q := {r : ℚ≥0 // (r:ℝ≥0) ≤ (t:ℝ≥0)}
  let Y (w : Path X) (r : Q) := ev (r.val:ℝ≥0) w
  let m : MeasurableSpace (Path X) := MeasurableSpace.pi.comap Y
  have he : past (t:ℝ≥0) = m := by
    apply le_antisymm
    · apply iSup_le
      intro s
      have hs (n : ℕ) :
          ((min t (rationalUpper n s.val) : ℚ≥0) : ℝ≥0) =
            min (t:ℝ≥0) (AugmentedFiltration.upperDyadic n s.val) := by
        rw [← rationalUpper_coe]
        rcases le_total t (rationalUpper n s.val) with h | h
        · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
        · rw [min_eq_right h,min_eq_right (by exact_mod_cast h)]
      let r (n : ℕ) : Q := ⟨min t (rationalUpper n s.val),
        by rw [hs]; exact min_le_left _ _⟩
      have hr : Tendsto (fun n => ((r n).val:ℝ≥0)) atTop (𝓝 s.val) := by
        have h₁ := (tendsto_const_nhds (x := (t:ℝ≥0)) (f := atTop (α := ℕ))).min
          (AugmentedFiltration.upperDyadic_tendsto s.val)
        rw [min_eq_right s.property] at h₁
        exact h₁.congr (fun n => (hs n).symm)
      let : MeasurableSpace (Path X) := m
      have hY : Measurable Y := Measurable.of_comap_le le_rfl
      apply Measurable.comap_le
      apply measurable_of_tendsto_metrizable (fun n => (measurable_pi_apply (r n)).comp hY)
      rw [tendsto_pi_nhds]
      exact fun w => w.continuous.continuousAt.tendsto.comp hr
    · apply Measurable.comap_le
      let : MeasurableSpace (Path X) := past (t:ℝ≥0)
      apply measurable_pi_iff.mpr
      intro r
      exact FiltrationTransportGeneric.history_eval ev r.property
  rw [he]
  exact MeasurableSpace.CountablyGenerated.comap Y

end CanonicalPast

section DeterministicFactor

open AbsolutelyContinuousOnInterval

/-- Complex-valued extension of Mathlib's absolute continuity of the primitive.
The same variation bound uses the integral of the norm on disjoint intervals. -/
private theorem complex_primitive_ac {g : ℝ → ℂ} {a b c : ℝ}
    (h : IntervalIntegrable g volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ r in c..x, g r) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) =>
    ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have hl : Tendsto (fun E => ∫⁻ x in s E, ‖g x‖ₑ ∂volume.restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero
      (ne_of_lt ((intervalIntegrable_iff.mp h).hasFiniteIntegral))
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero a b)
  have hz := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hl
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) ?_ hz
  have he : ∀ᶠ E in totalLengthFilter ⊓ 𝓟 (disjWithin a b), E ∈ disjWithin a b :=
    eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with ⟨n,I⟩ hnI
  obtain ⟨hnI1,hnI2⟩ := mem_ofPred_eq ▸ hnI
  simp only [comp_apply,s]
  rw [← integral_norm_eq_lintegral_enorm (h.aestronglyMeasurable_restrict_uIoc.restrict),
    integral_biUnion_finset _ (by simp +contextual [uIoc]) hnI2]
  · refine Finset.sum_le_sum (fun i hi => ?_)
    have h₁ : IntervalIntegrable g volume c (I i).1 := h.mono_set'
      (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hc (hnI1 i hi).1))
    have h₂ : IntervalIntegrable g volume c (I i).2 := h.mono_set'
      (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hc (hnI1 i hi).2))
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left h₁ h₂,
      Measure.restrict_restrict_of_subset (uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)),
      intervalIntegral.norm_integral_eq_norm_integral_uIoc, uIoc_comm (I i).2 (I i).1]
    exact norm_integral_le_integral_norm _
  · intro i hi
    unfold IntegrableOn
    have hs := uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)
    rw [Measure.restrict_restrict_of_subset hs]
    exact (show IntegrableOn (fun x => ‖g x‖) (uIoc a b) volume from h.def'.norm).mono_set hs

/-- Deterministic logarithmic derivative of the exponential of an L¹
time primitive. Both integrals here are ordinary Bochner integrals. -/
theorem exp_neg_primitive_sub {g : ℝ → ℂ} {T : ℝ}
    (hg : IntervalIntegrable g volume 0 T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Complex.exp (-(∫ r in 0..t, g r)) - Complex.exp (-(∫ r in 0..s, g r)) =
      -(∫ r in s..t, Complex.exp (-(∫ q in 0..r, g q)) * g r) := by
  let A (r : ℝ) := -(∫ q in (0 : ℝ)..r, g q)
  let V (r : ℝ) := Complex.exp (A r)
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    (complex_primitive_ac hg left_mem_uIcc).neg
  obtain ⟨R,hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA.continuousOn
  let C : ℝ≥0 := ⟨Real.exp R, (Real.exp_pos R).le⟩
  have hE : LipschitzOnWith C Complex.exp (Metric.closedBall 0 R) := by
    apply (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun z => Complex.exp z • (1 : ℂ →L[ℝ] ℂ))
    · exact fun z _ => (Complex.hasStrictFDerivAt_exp_real z).hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      change ‖Complex.exp z • (1 : ℂ →L[ℝ] ℂ)‖ ≤ Real.exp R
      rw [norm_smul, Complex.norm_exp]
      have hz' : z.re ≤ R := (Complex.re_le_norm z).trans (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (by simp)).trans (Real.exp_le_exp.mpr hz')
  have hV : AbsolutelyContinuousOnInterval V 0 T :=
    hE.comp_absolutelyContinuousOnInterval
      (fun x hx => by simpa [Metric.mem_closedBall,dist_zero_right] using hR x hx) hA
  let f (r : ℝ) := V r * g r
  have hf : IntervalIntegrable f volume 0 T :=
    hg.continuousOn_mul hV.continuousOn
  let U (r : ℝ) := V r + (∫ q in (0 : ℝ)..r, f q)
  have hU : AbsolutelyContinuousOnInterval U 0 T := hV.add (complex_primitive_ac hf left_mem_uIcc)
  have hd : ∀ᵐ r : ℝ, r ∈ uIcc 0 T → HasDerivAt U 0 r := by
    filter_upwards [hg.ae_hasDerivAt_integral,hf.ae_hasDerivAt_integral] with r hr hfr hr'
    have h : HasDerivAt U (V r * -g r + f r) r :=
      ((hr hr' 0 left_mem_uIcc).neg.cexp).add (hfr hr' 0 left_mem_uIcc)
    convert h using 1
    simp only [f,V]
    ring
  obtain ⟨c,hc⟩ := hU.const_of_ae_hasDerivAt_zero hd
  have ht' : t ∈ uIcc (0 : ℝ) T := mem_uIcc_of_le (hs.trans hst) ht
  have hs' : s ∈ uIcc (0 : ℝ) T := mem_uIcc_of_le hs (hst.trans ht)
  have he : U t = U s := (hc t ht').trans (hc s hs').symm
  have h₁ : IntervalIntegrable f volume 0 s := hf.mono_set'
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hs'))
  have h₂ : IntervalIntegrable f volume s t := hf.mono_set'
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs' ht'))
  change V t + (∫ q in (0 : ℝ)..t, f q) = V s + (∫ q in (0 : ℝ)..s, f q) at he
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at he
  change V t - V s = -(∫ q in s..t, f q)
  linear_combination he

end DeterministicFactor

section RiemannSums

private def grid (s t : ℝ) (n k : ℕ) : ℝ := s + (k : ℝ) * ((t-s)/(n+1 : ℕ))

private theorem grid_mono {s t : ℝ} (hst : s ≤ t) (n : ℕ) : Monotone (grid s t n) :=
  fun _ _ h => add_le_add (le_refl s) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (div_nonneg (sub_nonneg.mpr hst) (Nat.cast_nonneg (n+1))))

@[simp] private theorem grid_zero (s t : ℝ) (n : ℕ) : grid s t n 0 = s := by simp [grid]

@[simp] private theorem grid_last (s t : ℝ) (n : ℕ) : grid s t n (n+1) = t := by
  have hs : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  unfold grid
  rw [mul_comm, div_mul_cancel₀ _ hs, add_sub_cancel]

private theorem grid_step {s t : ℝ} (n k : ℕ) :
    grid s t n (k+1) - grid s t n k = (t-s)/(n+1 : ℕ) := by
  simp only [grid, Nat.cast_add,Nat.cast_one]
  ring

private def weightedSum (s t : ℝ) (n : ℕ) (v m : ℝ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), v (grid s t n k) * (m (grid s t n (k+1)) - m (grid s t n k))

private theorem weightedSum_error {s t : ℝ} (hst : s ≤ t) {a v z m : ℝ → ℂ}
    (ha : IntervalIntegrable a volume s t) (hv : ContinuousOn v (Icc s t)) (hz : ContinuousOn z (Icc s t))
    (hv_eq : ∀ u w, u ∈ Icc s t → w ∈ Icc s t → u ≤ w →
      v w - v u = -(∫ r in u..w, a r * v r))
    (hz_eq : ∀ u w, u ∈ Icc s t → w ∈ Icc s t → u ≤ w →
      z w - z u = m w - m u + ∫ r in u..w, a r * z r)
    {c : ℝ} (n : ℕ)
    (hbound : ∀ k < n+1, ∀ r ∈ Icc (grid s t n k) (grid s t n (k+1)),
      ‖v (grid s t n k) * z r - z (grid s t n (k+1)) * v r‖ ≤ c) :
    ‖v t * z t - v s * z s - weightedSum s t n v m‖ ≤
      c * (∫ r in s..t, ‖a r‖) := by
  let g := grid s t n
  have hg := grid_mono hst n
  have hh (k : ℕ) (hk : k ≤ n+1) : g k ∈ Icc s t :=
    ⟨by simpa [g] using hg (Nat.zero_le k), by simpa [g] using hg hk⟩
  let R (k : ℕ) (r : ℝ) := a r * (v (g k) * z r - z (g (k+1)) * v r)
  have hint (k : ℕ) (hk : k < n+1) : IntervalIntegrable a volume (g k) (g (k+1)) :=
    ha.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc ((uIcc_of_le hst).symm ▸ hh k hk.le)
        ((uIcc_of_le hst).symm ▸ hh (k+1) hk)))
  have hsum (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      (v (g (k+1)) * z (g (k+1)) - v (g k) * z (g k)) -
        v (g k) * (m (g (k+1)) - m (g k)) = ∫ r in g k..g (k+1), R k r := by
    have hk' := Finset.mem_range.mp hk
    have h₀ := hg (Nat.le_succ k)
    have hI : uIcc (g k) (g (k+1)) ⊆ Icc s t := by
      rw [uIcc_of_le h₀]
      exact Icc_subset_Icc (hh k hk'.le).1 (hh (k+1) hk').2
    have hI₁ := (hint k hk').mul_continuousOn (hz.mono hI)
    have hI₂ := (hint k hk').mul_continuousOn (hv.mono hI)
    have he : (∫ r in g k..g (k+1), R k r) =
        v (g k) * (∫ r in g k..g (k+1), a r * z r) -
          z (g (k+1)) * (∫ r in g k..g (k+1), a r * v r) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hI₁.const_mul _) (hI₂.const_mul _)]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [R]
      ring
    rw [he, ← sub_eq_iff_eq_add.mpr (hz_eq _ _ (hh k hk'.le) (hh (k+1) hk') h₀),
      ← neg_eq_iff_eq_neg.mpr (hv_eq _ _ (hh k hk'.le) (hh (k+1) hk') h₀)]
    ring
  have he : v t * z t - v s * z s - weightedSum s t n v m =
      ∑ k ∈ Finset.range (n+1), ∫ r in g k..g (k+1), R k r := by
    rw [← Finset.sum_congr rfl hsum, Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub (fun k => v (g k) * z (g k)) (n+1)]
    simp [g,weightedSum]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ∫ r in g k..g (k+1), c * ‖a r‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hm := hg (Nat.le_succ k)
      apply intervalIntegral.norm_integral_le_of_norm_le hm _ ((hint k hk').norm.const_mul c)
      filter_upwards with r hr
      change ‖a r * (v (g k) * z r - z (g (k+1)) * v r)‖ ≤ c * ‖a r‖
      rw [norm_mul,mul_comm c]
      exact mul_le_mul_of_nonneg_left (hbound k hk' r ⟨hr.1.le,hr.2⟩) (norm_nonneg _)
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => (hint k hk).norm.const_mul c),
        intervalIntegral.integral_const_mul]
      simp [g]

end RiemannSums

section ProductMartingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The usual left-point sums converge pathwise after subtracting the exact
finite-variation terms. The proof uses continuity on the closed time interval. -/
private theorem weightedSum_error_tendsto {s t : ℝ} (hst : s ≤ t) {a v z m : ℝ → ℂ}
    (ha : IntervalIntegrable a volume s t) (hv : ContinuousOn v (Icc s t)) (hz : ContinuousOn z (Icc s t))
    (hv_eq : ∀ u w, u ∈ Icc s t → w ∈ Icc s t → u ≤ w →
      v w - v u = -(∫ r in u..w, a r * v r))
    (hz_eq : ∀ u w, u ∈ Icc s t → w ∈ Icc s t → u ≤ w →
      z w - z u = m w - m u + ∫ r in u..w, a r * z r)
    {Cz Cv : ℝ} (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hbz : ∀ r ∈ Icc s t, ‖z r‖ ≤ Cz) (hbv : ∀ r ∈ Icc s t, ‖v r‖ ≤ Cv) :
    Tendsto (fun n => v t * z t - v s * z s - weightedSum s t n v m) atTop (𝓝 0) := by
  let J := ∫ r in s..t, ‖a r‖
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hst (fun _ _ => norm_nonneg _)
  have hV := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hv)
  have hZ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hz)
  have hmesh : Tendsto (fun n : ℕ => (t-s)/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t-s)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let η := ε / ((Cv+Cz)*J+1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δv,hδv,hv'⟩ := hV η hη
  obtain ⟨δz,hδz,hz'⟩ := hZ η hη
  filter_upwards [hmesh.eventually (gt_mem_nhds (lt_min hδv hδz))] with n hn
  have hg := grid_mono hst n
  have hi (k : ℕ) (hk : k ≤ n+1) : grid s t n k ∈ Icc s t :=
    ⟨by simpa using hg (Nat.zero_le k), by simpa using hg hk⟩
  have hbd (k : ℕ) (hk : k < n+1) (r : ℝ)
      (hr : r ∈ Icc (grid s t n k) (grid s t n (k+1))) :
      ‖v (grid s t n k) * z r - z (grid s t n (k+1)) * v r‖ ≤ (Cv+Cz)*η := by
    have h₁ := hi k hk.le
    have h₂ := hi (k+1) hk
    have hri : r ∈ Icc s t := ⟨h₁.1.trans hr.1, hr.2.trans h₂.2⟩
    have hl : dist (grid s t n k) r < δv := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      exact ((sub_le_sub_right hr.2 _).trans_lt (grid_step n k ▸
        (show (t-s)/((n+1 : ℕ) : ℝ) < δv from (mem_Iio.mp hn).trans_le (min_le_left _ _))))
    have hh : dist r (grid s t n (k+1)) < δz := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact ((sub_le_sub_left hr.1 _).trans_lt (grid_step n k ▸
        (show (t-s)/((n+1 : ℕ) : ℝ) < δz from (mem_Iio.mp hn).trans_le (min_le_right _ _))))
    have heV : ‖v (grid s t n k) - v r‖ ≤ η := (by
      simpa only [dist_eq_norm] using hv' _ h₁ _ hri hl : _ < η).le
    have heZ : ‖z r - z (grid s t n (k+1))‖ ≤ η := (by
      simpa only [dist_eq_norm] using hz' _ hri _ h₂ hh : _ < η).le
    rw [show v (grid s t n k) * z r - z (grid s t n (k+1)) * v r =
      v (grid s t n k) * (z r - z (grid s t n (k+1))) +
        z (grid s t n (k+1)) * (v (grid s t n k) - v r) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul]
    exact add_le_add (mul_le_mul (hbv _ h₁) heZ (norm_nonneg _) hCv)
      (mul_le_mul (hbz _ h₂) heV (norm_nonneg _) hCz)
  have hE := weightedSum_error hst ha hv hz hv_eq hz_eq n hbd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine hE.trans_lt ?_
  change (Cv+Cz)*η*J < ε
  calc
    (Cv+Cz)*η*J = ((Cv+Cz)*J*ε)/((Cv+Cz)*J+1) := by dsimp [η]; ring
    _ < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

/-- Multiply by the adapted finite-variation factor using only deterministic
left-point sums and the product estimates. The coefficient has integrable
total absolute time integral on every bounded interval. -/
theorem product_martingale {a : ℝ → Ω → ℂ} {V Z M : ℝ≥0 → Ω → ℂ}
    (hV : StronglyAdapted F V) (hZ : StronglyAdapted F Z) (hM : Martingale M F P)
    (hbound : ∀ T : ℝ≥0, ∃ Cz Cv : ℝ, 0 ≤ Cz ∧ 0 ≤ Cv ∧
      ∀ᵐ w ∂P, ∀ r ≤ T, ‖Z r w‖ ≤ Cz ∧ ‖V r w‖ ≤ Cv)
    (hvar : ∀ s t : ℝ≥0, Integrable (fun w => ∫ r in (s : ℝ)..(t : ℝ), ‖a r w‖) P)
    (hpaths : ∀ᵐ w ∂P, Continuous (fun r => V r w) ∧ Continuous (fun r => Z r w) ∧
      (∀ s t : ℝ≥0, IntervalIntegrable (fun r => a r w) volume s t) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        V t w - V s w = -(∫ r in (s : ℝ)..(t : ℝ), a r w * V r.toNNReal w) ∧
        Z t w - Z s w = M t w - M s w + (∫ r in (s : ℝ)..(t : ℝ), a r w * Z r.toNNReal w)) :
    Martingale (fun t w => V t w * Z t w) F P := by
  let Y (t : ℝ≥0) (w : Ω) := V t w * Z t w
  have hY : StronglyAdapted F Y := fun t => (hV t).mul (hZ t)
  have hI (t : ℝ≥0) : Integrable (Y t) P := by
    obtain ⟨Cz,Cv,hcz,hcv,hb⟩ := hbound t
    exact Integrable.of_bound ((hY t).mono (F.le t)).aestronglyMeasurable (Cv*Cz)
      (hb.mono fun w hw => by
        change ‖V t w * Z t w‖ ≤ Cv*Cz
        rw [norm_mul]
        exact mul_le_mul (hw t le_rfl).2 (hw t le_rfl).1 (norm_nonneg _) hcv)
  refine ⟨hY,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hI t)
    (fun _ _ _ => (hI s).integrableOn) (fun A hA _ => ?_)
    (hY s).aestronglyMeasurable).symm
  let g (n k : ℕ) := (grid (s : ℝ) (t : ℝ) n k).toNNReal
  have hrg (n : ℕ) (k : ℕ) (hk : k ≤ n+1) : s ≤ g n k ∧ g n k ≤ t := by
    have hm := grid_mono (show (s : ℝ) ≤ (t : ℝ) from hst) n
    exact ⟨by simpa [g] using Real.toNNReal_mono (hm (Nat.zero_le k)),
      by simpa [g] using Real.toNNReal_mono (hm hk)⟩
  let term (n k : ℕ) (w : Ω) :=
    V (g n k) w * (M (g n (k+1)) w - M (g n k) w)
  let S (n : ℕ) (w : Ω) := ∑ k ∈ Finset.range (n+1), term n k w
  obtain ⟨Cz,Cv,hCz,hCv,hbd⟩ := hbound t
  have hT (n k : ℕ) (hk : k < n+1) : Integrable (term n k) P := by
    let hD := (hM.integrable (g n (k+1))).sub (hM.integrable (g n k))
    apply (hD.norm.const_mul Cv).mono'
    · exact (((hV _).mono (F.le _)).mul
        (((hM.stronglyMeasurable _).mono (F.le _)).sub ((hM.stronglyMeasurable _).mono (F.le _)))).aestronglyMeasurable
    · filter_upwards [hbd] with w hw
      change ‖V (g n k) w * (M (g n (k+1)) w - M (g n k) w)‖ ≤ Cv * ‖M (g n (k+1)) w - M (g n k) w‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _ (hrg n k hk.le).2).2 (norm_nonneg _)
  have hS (n : ℕ) : Integrable (S n) P :=
    integrable_finsetSum _ fun k hk => hT n k (Finset.mem_range.mp hk)
  have hS0 (n : ℕ) : (∫ w in A, S n w ∂P) = 0 := by
    rw [show (∫ w in A, S n w ∂P) = ∑ k ∈ Finset.range (n+1), ∫ w in A, term n k w ∂P from
      integral_finsetSum _ (fun k hk => (hT n k (Finset.mem_range.mp hk)).integrableOn)]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ha := F.mono (hrg n k hk'.le).1 A hA
    have hmon := Real.toNNReal_mono (grid_mono (show (s : ℝ) ≤ (t : ℝ) from hst) n (Nat.le_succ k))
    have hd := martingale_weighted_setIntegral hM hmon ha (hV (g n k))
      (hbd.mono fun w hw => (hw _ (hrg n k hk'.le).2).2)
    have hi (r : ℝ≥0) : Integrable (fun w => V (g n k) w * M r w) P := by
      refine ((hM.integrable r).norm.const_mul Cv).mono' (((hV _).mono (F.le _)).mul
        ((hM.stronglyMeasurable r).mono (F.le _))).aestronglyMeasurable ?_
      filter_upwards [hbd] with w hw
      change ‖V (g n k) w * M r w‖ ≤ Cv * ‖M r w‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _ (hrg n k hk'.le).2).2 (norm_nonneg _)
    change (∫ w in A, V (g n k) w * (M (g n (k+1)) w - M (g n k) w) ∂P) = 0
    simp only [mul_sub]
    rw [integral_sub (hi _).integrableOn (hi _).integrableOn, hd, sub_self]
  let R (n : ℕ) (w : Ω) := Y t w - Y s w - S n w
  have hIR (n : ℕ) : Integrable (R n) P := ((hI t).sub (hI s)).sub (hS n)
  have hpath : ∀ᵐ w ∂P,
      Tendsto (fun n => R n w) atTop (𝓝 0) ∧
        ∀ n, ‖R n w‖ ≤ (2*Cv*Cz) * (∫ r in (s : ℝ)..(t : ℝ), ‖a r w‖) := by
    filter_upwards [hbd,hpaths] with w hw hp
    let v (r : ℝ) := V r.toNNReal w
    let z (r : ℝ) := Z r.toNNReal w
    let m (r : ℝ) := M r.toNNReal w
    have hm := hp.2.2.1 s t
    have hv := (hp.1.comp continuous_real_toNNReal).continuousOn (s := Icc (s:ℝ) (t:ℝ))
    have hz := (hp.2.1.comp continuous_real_toNNReal).continuousOn (s := Icc (s:ℝ) (t:ℝ))
    have hvz (u r : ℝ) (hu : u ∈ Icc (s:ℝ) t) (hr : r ∈ Icc (s:ℝ) t) (hur : u ≤ r) :
        v r - v u = -(∫ q in u..r, a q w * v q) ∧
        z r - z u = m r - m u + (∫ q in u..r, a q w * z q) := by
      exact (by simpa only [v,z,m,Real.coe_toNNReal _ (s.2.trans hu.1),
        Real.coe_toNNReal _ (s.2.trans hr.1)] using hp.2.2.2 u.toNNReal r.toNNReal (Real.toNNReal_mono hur))
    have hb (r : ℝ) (hr : r ∈ Icc (s:ℝ) (t:ℝ)) : ‖z r‖ ≤ Cz ∧ ‖v r‖ ≤ Cv :=
      hw _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hR (n : ℕ) : R n w = v t * z t - v s * z s - weightedSum s t n v m := by
      simp [R,Y,S,term,g,weightedSum,v,z,m]
    refine ⟨?_,fun n => ?_⟩
    · simp_rw [hR]
      exact weightedSum_error_tendsto hst hm hv hz
        (fun u r hu hr hur => (hvz u r hu hr hur).1)
        (fun u r hu hr hur => (hvz u r hu hr hur).2) hCz hCv
        (fun r hr => (hb r hr).1) (fun r hr => (hb r hr).2)
    · rw [hR]
      refine weightedSum_error hst hm hv hz
        (fun u r hu hr hur => (hvz u r hu hr hur).1)
        (fun u r hu hr hur => (hvz u r hu hr hur).2) n ?_
      intro k hk r hr
      have hl : grid (s:ℝ) (t:ℝ) n k ∈ Icc (s:ℝ) (t:ℝ) := by
        have hm' := grid_mono (show (s:ℝ) ≤ (t:ℝ) from hst) n
        exact ⟨by simpa using hm' (Nat.zero_le k),by simpa using hm' hk.le⟩
      have hh : grid (s:ℝ) (t:ℝ) n (k+1) ∈ Icc (s:ℝ) (t:ℝ) := by
        have hm' := grid_mono (show (s:ℝ) ≤ (t:ℝ) from hst) n
        exact ⟨by simpa using hm' (Nat.zero_le (k+1)),by simpa using hm' hk⟩
      have hr' : r ∈ Icc (s:ℝ) (t:ℝ) := ⟨hl.1.trans hr.1, hr.2.trans hh.2⟩
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have h₁ := mul_le_mul (hb _ hl).2 (hb _ hr').1 (norm_nonneg _) hCv
      have h₂ := mul_le_mul (hb _ hh).1 (hb _ hr').2 (norm_nonneg _) hCz
      exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hlim := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (fun w => (2*Cv*Cz)*(∫ r in (s : ℝ)..(t : ℝ), ‖a r w‖))
    (fun n => (hIR n).aestronglyMeasurable.restrict) ((hvar s t).const_mul _).integrableOn
    (fun n => ae_restrict_of_ae (hpath.mono fun _ hw => hw.2 n))
    (ae_restrict_of_ae (hpath.mono fun _ hw => hw.1))
  have hE (n : ℕ) : (∫ w in A, R n w ∂P) = ∫ w in A, Y t w - Y s w ∂P := by
    calc
      _ = (∫ w in A, Y t w - Y s w ∂P) - ∫ w in A, S n w ∂P :=
        integral_sub ((hI t).sub (hI s)).integrableOn (hS n).integrableOn
      _ = _ := by rw [hS0, sub_zero]
  have he : (∫ w in A, Y t w - Y s w ∂P) = 0 := by
    have hz := tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℕ)))
      (hlim.congr fun n => hE n)
    simpa using hz
  have hh : (∫ w in A, Y t w ∂P) - (∫ w in A, Y s w ∂P) = 0 :=
    (integral_sub (hI t).integrableOn (hI s).integrableOn).symm.trans he
  exact (sub_eq_zero.mp hh).symm

end ProductMartingale

section ExponentialFactor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The negative exponential of an ordinary time primitive. -/
def factor (a : ℝ → Ω → ℂ) (t : ℝ≥0) (w : Ω) : ℂ :=
  Complex.exp (-(∫ r in (0 : ℝ)..(t : ℝ), a r w))

/-- A progressive drift has an adapted time primitive on the original
completed filtration. -/
theorem primitive_stronglyAdapted {a : ℝ≥0 → Ω → ℂ} (ha : IsProgressive F a) :
    StronglyAdapted F (fun t w => ∫ r in (0 : ℝ)..(t:ℝ), a r.toNNReal w) := by
  intro t
  let : MeasurableSpace Ω := F t
  let e (r : ℝ) : Iic t := ⟨min r.toNNReal t, mem_Iic.mpr (min_le_right _ _)⟩
  have he : Measurable e := (continuous_real_toNNReal.measurable.min measurable_const).subtype_mk
  have hb : Measurable (fun p : ℝ × Ω => a (e p.1).val p.2) :=
    (ha t).comp ((he.comp measurable_fst).prodMk measurable_snd)
  have hEq (w : Ω) : (∫ r in (0 : ℝ)..(t:ℝ), a r.toNNReal w) =
      ∫ r in Ioc 0 (t:ℝ), a (e r).val w := by
    refine (intervalIntegral.integral_of_le (f := fun r : ℝ => a r.toNNReal w) t.2).trans ?_
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hl : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [e,min_eq_left hl]
  change StronglyMeasurable (fun w : Ω => ∫ r in (0 : ℝ)..(t:ℝ), a r.toNNReal w)
  exact (funext hEq).symm ▸ hb.stronglyMeasurable.integral_prod_left'

private theorem factor_continuous {a : ℝ → ℂ}
    (h : ∀ t : ℝ≥0, IntervalIntegrable a volume 0 t) :
    Continuous (fun t : ℝ≥0 => Complex.exp (-(∫ r in (0 : ℝ)..(t : ℝ), a r))) := by
  apply Complex.continuous_exp.comp
  apply Continuous.neg
  rw [continuous_iff_continuousAt]
  intro t
  have hw : ContinuousOn (fun u : ℝ => ∫ r in (0 : ℝ)..u, a r)
      (Icc 0 (((t+1 : ℝ≥0) : ℝ))) :=
    (complex_primitive_ac (h (t+1)) left_mem_uIcc).continuousOn.mono Icc_subset_uIcc
  have hlim : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝 t) (𝓝[Icc 0 (((t+1 : ℝ≥0) : ℝ))] (t:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hval : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝 t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto
    have ht : (t : ℝ) < ((t+1 : ℝ≥0) : ℝ) := by simp
    exact ⟨hval,(hval.eventually (gt_mem_nhds ht)).mono
      fun u hu => mem_Icc.mpr ⟨u.2,(mem_Iio.mp hu).le⟩⟩
  have ht' : (t : ℝ) ∈ Icc 0 (((t+1 : ℝ≥0) : ℝ)) := ⟨t.2, by simp⟩
  exact (hw (t:ℝ) ht').tendsto.comp hlim

omit [MeasurableSpace Ω] in
/-- Real part of a complex time primitive agrees with the real drift
integral of the generator-martingale interface. -/
theorem primitive_re_eq_drift (a : ℝ≥0 → Ω → ℂ) (t : ℝ≥0) (w : Ω)
    (ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal w) volume 0 t) :
    (∫ r in (0 : ℝ)..(t : ℝ), a r.toNNReal w).re =
      GeneratorMartingale.drift a Complex.re t w :=
  (Complex.reCLM.intervalIntegral_comp_comm ha).symm

omit [MeasurableSpace Ω] in
private theorem factor_norm_bound {a : ℝ → Ω → ℂ} {t : ℝ≥0} {w : Ω} {c : ℝ}
    (hi : IntervalIntegrable (fun r => a r w) volume 0 t)
    (h : ∀ r : ℝ, 0 ≤ r → -(a r w).re ≤ c) :
    ‖factor a t w‖ ≤ Real.exp ((t:ℝ)*c) := by
  rw [factor, Complex.norm_exp, Complex.neg_re]
  have hr : (∫ r in (0 : ℝ)..(t:ℝ), a r w).re =
      ∫ r in (0 : ℝ)..(t:ℝ), (a r w).re := (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [hr, ← intervalIntegral.integral_neg]
  apply Real.exp_le_exp.mpr
  have hI : IntervalIntegrable (fun r => (a r w).re) volume 0 t :=
    ⟨Complex.reCLM.integrable_comp hi.1,Complex.reCLM.integrable_comp hi.2⟩
  calc
    (∫ r in (0 : ℝ)..(t:ℝ), -(a r w).re) ≤ ∫ _ in (0 : ℝ)..(t:ℝ), c :=
      intervalIntegral.integral_mono_on (μ := volume) (f := fun r : ℝ => -(a r w).re)
        (g := fun _ : ℝ => c) t.2 hI.neg intervalIntegrable_const (fun r hr => h r hr.1)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The explicit integrating factor for the coefficient in the compensated
martingale equation. A bound on the negative real part gives the deterministic
factor bound needed by the Riemann-sum argument. -/
theorem exponential_integrating_factor {a : ℝ → Ω → ℂ} {Z M : ℝ≥0 → Ω → ℂ}
    (hZ : StronglyAdapted F Z) (hM : Martingale M F P)
    (hA : StronglyAdapted F (fun t w => ∫ r in (0 : ℝ)..(t:ℝ), a r w))
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ w ∂P, ∀ r ≤ T, ‖Z r w‖ ≤ C)
    (hvar : ∀ s t : ℝ≥0, Integrable (fun w => ∫ r in (s : ℝ)..(t : ℝ), ‖a r w‖) P)
    (hpaths : ∀ᵐ w ∂P, Continuous (fun r => Z r w) ∧
      (∀ s t : ℝ≥0, IntervalIntegrable (fun r => a r w) volume s t) ∧
      (∀ r : ℝ, 0 ≤ r → -(a r w).re ≤ c) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        Z t w - Z s w = M t w - M s w + (∫ r in (s : ℝ)..(t : ℝ), a r w * Z r.toNNReal w)) :
    Martingale (fun t w => factor a t w * Z t w) F P := by
  have hV : StronglyAdapted F (factor a) := fun t =>
    Complex.continuous_exp.comp_stronglyMeasurable (hA t).neg
  refine product_martingale hV hZ hM ?_ hvar ?_
  · intro T
    obtain ⟨C,hC,hb⟩ := hbound T
    refine ⟨C,Real.exp ((T:ℝ)*c),hC,(Real.exp_pos _).le,?_⟩
    filter_upwards [hb,hpaths] with w hw hp t ht
    exact ⟨hw t ht,(factor_norm_bound (hp.2.1 0 t) hp.2.2.1).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hc))⟩
  · filter_upwards [hpaths] with w hw
    refine ⟨factor_continuous (hw.2.1 0),hw.1,hw.2.1,fun s t hst => ⟨?_,hw.2.2.2 s t hst⟩⟩
    have h := exp_neg_primitive_sub (hw.2.1 0 t) s.2 hst (le_refl (t:ℝ))
    rw [factor, factor]
    refine h.trans (congrArg Neg.neg ?_)
    apply intervalIntegral.integral_congr
    intro r hr
    have hge : 0 ≤ r := by
      rcases mem_uIcc.mp hr with hsr | htr
      · exact s.2.trans hsr.1
      · exact t.2.trans htr.1
    change Complex.exp (-(∫ q in (0 : ℝ)..r, a q w)) * a r w = a r w * factor a r.toNNReal w
    rw [factor, Real.coe_toNNReal _ hge,mul_comm]

/-- A fixed bounded time-zero multiplier can normalize the starting phase. -/
theorem martingale_mul_timeZero {Z : ℝ≥0 → Ω → ℂ} (hZ : Martingale Z F P)
    {g : Ω → ℂ} (hg : StronglyMeasurable[F 0] g) {C : ℝ}
    (hC : ∀ᵐ w ∂P, ‖g w‖ ≤ C) :
    Martingale (fun t w => g w * Z t w) F P := by
  have ha : StronglyAdapted F (fun t w => g w * Z t w) := fun t =>
    (hg.mono (F.mono zero_le)).mul (hZ.stronglyMeasurable t)
  have hi (t : ℝ≥0) : Integrable (fun w => g w * Z t w) P :=
    ((hZ.integrable t).norm.const_mul C).mono'
      ((ha t).mono (F.le t)).aestronglyMeasurable (hC.mono fun w hw => by
        change ‖g w * Z t w‖ ≤ C * ‖Z t w‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun _ hA _ => ?_) (ha s).aestronglyMeasurable).symm⟩
  exact (martingale_weighted_setIntegral hZ hst hA (hg.mono (F.mono zero_le)) hC).symm

end ExponentialFactor

section LocalizationAndPhase

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- Remove localizations when the stopped compensated exponentials have a
common deterministic modulus bound at each fixed time. -/
theorem martingale_of_bounded_ae_limit {U : ℕ → ℝ≥0 → Ω → ℂ} {Z : ℝ≥0 → Ω → ℂ}
    (hU : ∀ n, Martingale (U n) F P) (hZ : StronglyAdapted F Z)
    (hlim : ∀ t, ∀ᵐ w ∂P, Tendsto (fun n => U n t w) atTop (𝓝 (Z t w)))
    (hbd : ∀ t, ∃ C : ℝ, ∀ᵐ w ∂P, ∀ n, ‖U n t w‖ ≤ C) : Martingale Z F P := by
  have hi (t : ℝ≥0) : Integrable (Z t) P := by
    obtain ⟨C,hC⟩ := hbd t
    exact Integrable.of_bound ((hZ t).mono (F.le t)).aestronglyMeasurable C
      ((hlim t).and hC |>.mono fun _ hw => le_of_tendsto' hw.1.norm hw.2)
  refine ⟨hZ,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (hZ s).aestronglyMeasurable).symm⟩
  have hl (r : ℝ≥0) : Tendsto (fun n => ∫ w in A, U n r w ∂P) atTop (𝓝 (∫ w in A, Z r w ∂P)) := by
    obtain ⟨C,hC⟩ := hbd r
    exact tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => C)
      (fun n => ((hU n).integrable r).aestronglyMeasurable.restrict) (integrable_const _)
      (fun n => ae_restrict_of_ae (hC.mono fun _ hw => hw n)) (ae_restrict_of_ae (hlim r))
  exact tendsto_nhds_unique (hl s) ((hl t).congr fun n => ((hU n).setIntegral_eq hst hA).symm)

omit [MeasurableSpace Ω] in
/-- Cancel the original phase at time zero and subtract the accumulated drift.
The real term in the primitive is the half-variance term in the exponent. -/
theorem factor_phase_identity {ι : Type*} [Fintype ι]
    (a : ℝ → Ω → ℂ) (X D : ℝ≥0 → Ω → (ι → ℝ)) (θ : ι → ℝ)
    (t : ℝ≥0) (w : Ω)
    (ha : (∫ r in (0 : ℝ)..(t:ℝ), a r w) =
      (frequency θ (D t w) : ℂ)*Complex.I - (t:ℝ)*(halfSq θ : ℂ)) :
    phase θ (0-X 0 w) * (factor a t w * phase θ (X t w)) =
      exponential (fun r ω => X r ω - X 0 ω - D r ω) θ t w := by
  simp only [factor, ha, phase, exponential, frequency_sub, Complex.ofReal_sub, ← Complex.exp_add]
  have hz : frequency θ (0 : ι → ℝ) = 0 := by simp [frequency]
  rw [hz, Complex.ofReal_zero]
  congr 1
  ring

end LocalizationAndPhase

end Ginibre.Dirichlet.CharacteristicBrownian
