import Ginibre.Fluct.RelativeDynkin
import Ginibre.Fluct.PalmP2
import Ginibre.Dyn.T6Final
import Mathlib.Analysis.Calculus.Taylor

/-! Bracket identities on the completed history of the rooted tagged pair. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.Dyn
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.CharacteristicBrownian (coord gaussianProduct)
open Ginibre.Dirichlet.DiffusionUniqueness (past ev)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (V RelDom relativeForm commonDer occDer forceLp cellAction)
open Ginibre.Fluct.RelativeDynkin
  (history past_mul_martingale_increment measurePreserving_Y_completed)
open Ginibre.Static

namespace Ginibre.Fluct.RootedMixedBracket

local notation "value" => relativeForm.incl
local notation "E" => relativeForm.energy

def scalarDisp (e : ℂ) (t : ℝ≥0) (w : JointPath) : ℝ := inner ℝ e (X t w - X 0 w)

def P7 : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 → ∃! u : RelDom,
    (∫ η, value u η ∂palmLaw) = 0 ∧
    GeneratorPair relativeForm (value u) (-forceLp e) ∧
    ∀ j : RelDom, cellAction e j = d + 2 * E (j-u) (j-u)

def dSlot (a : ℂ) (u : RelDom) (η : Conf) : ℂ := a - commonDer u η

def slotPair (a b : ℂ) (u v : RelDom) (η : Conf) : ℝ :=
  inner ℝ (dSlot a u η) (dSlot b v η) +
    ∫ z, inner ℝ (occDer u (η,z)) (occDer v (η,z)) ∂η.toMeasure

def bProj (e : ℂ) : RealProcess := fun t w => inner ℝ e (RootedSDE.BRoot t w)

def ProductCompensator (M N : RealProcess) (g : Conf → ℝ) : Prop :=
  Measurable g ∧ Integrable g palmLaw ∧
  (∀ᵐ w ∂root, ∀ t : ℝ≥0, IntervalIntegrable
    (fun s : ℝ => g (Y s.toNNReal w)) volume 0 (t : ℝ)) ∧
  PairMartingale (fun t w => M t w * N t w - timeDensity g t w)

def dyadicTime (t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  t * (k : ℝ≥0) / (2 ^ n : ℕ)

def dyadicCovariation (M N : RealProcess) (t : ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    (M (dyadicTime t n (k+1)) w - M (dyadicTime t n k) w) *
    (N (dyadicTime t n (k+1)) w - N (dyadicTime t n k) w)

def CovariationRep (M N : RealProcess) (g : Conf → ℝ) : Prop :=
  ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
    Tendsto (fun n => root {w | ε < |dyadicCovariation M N t n w - timeDensity g t w|})
      atTop (𝓝 0)

def BracketRealization : Prop :=
  ∀ (M N : RealProcess) (g : Conf → ℝ),
    SquareMartingale M → SquareMartingale N → ProductCompensator M N g →
    CovariationRep M N g

def MixedBracket : Prop :=
  ∃ m : RelDom → RealProcess, EnvMartsQC m ∧
    (∀ j k : RelDom, ProductCompensator (m j) (m k) (slotPair 0 0 j k)) ∧
    ∀ (e : ℂ) (j : RelDom), ProductCompensator (bProj e) (m j)
      (fun η => -inner ℝ e (commonDer j η))

def H1 : Prop :=
  ∃ m : RelDom → RealProcess, EnvMartsQC m ∧
  ∀ e : ℂ, ‖e‖ = 1 →
    ∃ (u : RelDom) (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ))
      (M : RealProcess),
      (∫ η, value u η ∂palmLaw) = 0 ∧
      GeneratorPair relativeForm (value u) (-forceLp e) ∧
      (∀ j : RelDom, cellAction e j = d + 2 * E (j-u) (j-u)) ∧
      QCPath u f v ∧ SquareMartingale M ∧
      (∀ᵐ w ∂root, ∀ t : ℝ≥0,
        M t w = scalarDisp e t w + v w t - v w 0 ∧ M t w = bProj e t w + m u t w) ∧
      ProductCompensator M M (slotPair e e u u) ∧
      CovariationRep M M (slotPair e e u u) ∧
      (∫ η, slotPair e e u u η ∂palmLaw) = d ∧
      ∀ j : RelDom, ProductCompensator M (m j) (slotPair e 0 u j) ∧
        CovariationRep M (m j) (slotPair e 0 u j) ∧
        (∫ η, slotPair e 0 u j η ∂palmLaw) = 0

def PhysicalBrownianBracket : Prop :=
  (∀ a : ℂ, SquareMartingale (bProj a)) ∧
  ∀ a b : ℂ, ProductCompensator (bProj a) (bProj b) (fun _ => inner ℝ a b)

private instance completedProbability :
    @IsProbabilityMeasure JointPath (ambient root) rootCompleted where
  measure_univ := by
    change root univ = 1
    exact measure_univ

theorem rootedBrownian :
    RootedSDE.BrownianFamily root past (fun (_ : Unit) => RootedSDE.BRoot) := by
  have hroot : RootedSDE.root = root :=
    (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  simpa only [hroot] using T6Final.ginInf_E3.2.2.2.2.1

private theorem rawPast_le (t : ℝ≥0) :
    past (X := TaggedCore.Lab) t ≤ ContinuousMap.measurableSpace :=
  iSup_le fun j : Iic t => (ContinuousMap.measurable_eval j.val).comap_le

open private Ginibre.Fluct.completed_setIntegral
  from Ginibre.Fluct.RootedHistory

open private Ginibre.Dyn.RootedSDE.inner_coords Ginibre.Dyn.RootedSDE.coord_sq
  Ginibre.Dyn.RootedSDE.gaussian_second Ginibre.Dyn.RootedSDE.gaussian_pow_integrable
  from Ginibre.Dyn.RootedSDE

theorem bProj_measurable (a : ℂ) (t : ℝ≥0) : Measurable (bProj a t) :=
  (continuous_const.inner continuous_id).measurable.comp ((rootedBrownian.1 () t).1)

theorem bProj_adapted (a : ℂ) (t : ℝ≥0) : Measurable[pairPast t] (bProj a t) :=
  (continuous_const.inner continuous_id).measurable.comp ((rootedBrownian.1 () t).2)

private def projectedIncrement (a : ℂ) (s t : ℝ≥0) (w : JointPath) : ℝ :=
  bProj a t w - bProj a s w

/-- The increment projection has the scaled Gaussian law on every raw past
event, with the event's mass as the exact prefactor. -/
theorem map_projectedIncrement (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t) {C : Set JointPath}
    (hC : MeasurableSet[past (X := TaggedCore.Lab) s] C) :
    (root.restrict C).map (fun w => bProj a t w - bProj a s w) =
      root C • gaussianReal 0 ((t-s)*‖a‖₊^2) := by
  classical
  let A : Finset Unit := Finset.univ
  let j₀ : A := ⟨(), Finset.mem_univ _⟩
  let : Unique A := ⟨⟨j₀⟩, fun j => Subsingleton.elim j j₀⟩
  let U (w : JointPath) (j : A × Fin 2) := coord j.2 (RootedSDE.BRoot t w - RootedSDE.BRoot s w)
  have hU : Measurable U := measurable_pi_iff.mpr fun j =>
    (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord j.2).comp
      ((rootedBrownian.1 () t).1.sub (rootedBrownian.1 () s).1)
  have hmap : (root.restrict C).map U = root C • gaussianProduct (t-s) :=
    rootedBrownian.2.2 A s t hst C hC
  change (root.restrict C).map (projectedIncrement a s t) = _
  have hm : Measurable (projectedIncrement a s t) := (bProj_measurable a t).sub (bProj_measurable a s)
  let : IsFiniteMeasure ((root.restrict C).map (projectedIncrement a s t)) :=
    (root.restrict C).isFiniteMeasure_map _
  let : IsFiniteMeasure (root C • gaussianReal 0 ((t-s)*‖a‖₊^2)) :=
    (gaussianReal 0 _).smul_finite (measure_ne_top root C)
  apply Measure.ext_of_charFun
  funext r
  let θ (j : A × Fin 2) := r * coord j.2 a
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hs (w : JointPath) :
      Ginibre.Dirichlet.CharacteristicBrownian.frequency θ (U w) =
        r * projectedIncrement a s t w := by
    rw [Ginibre.Dirichlet.CharacteristicBrownian.frequency, Fintype.sum_prod_type,
      Fintype.sum_unique, Fin.sum_univ_two]
    have hp : projectedIncrement a s t w =
        inner ℝ a (RootedSDE.BRoot t w - RootedSDE.BRoot s w) := by
      simp only [projectedIncrement, bProj, inner_sub_right]
    rw [hp, Ginibre.Dyn.RootedSDE.inner_coords]
    simp [θ, U, coord, h10]
    ring
  have hv : Ginibre.Dirichlet.CharacteristicBrownian.halfSq θ = r^2 * ‖a‖^2 / 2 := by
    rw [Ginibre.Dirichlet.CharacteristicBrownian.halfSq, Fintype.sum_prod_type,
      Fintype.sum_unique, Fin.sum_univ_two]
    simp [θ, coord, h10]
    rw [show (r * a.re)^2 + (r * a.im)^2 = r^2 * (a.re^2 + a.im^2) by ring,
      Ginibre.Dyn.RootedSDE.coord_sq]
  rw [charFun_apply_real, charFun_apply_real, integral_smul_measure,
    integral_map hm.aemeasurable (by fun_prop)]
  have hf := Ginibre.Dirichlet.CharacteristicBrownian.characteristic_of_restricted_gaussian hU hmap θ
  simp only [Ginibre.Dirichlet.CharacteristicBrownian.phase, hs, hv] at hf
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp only [← Complex.ofReal_mul] at ⊢
  rw [hf, Complex.real_smul]
  congr 2
  simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero]
  ring

private theorem completed_increment_test {a : ℂ} {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ w in C, f (projectedIncrement a s t w) ∂rootCompleted) =
      (rootCompleted.real C) * ∫ x, f x ∂gaussianReal 0 ((t-s)*‖a‖₊^2) := by
  obtain ⟨D,hD,hCD⟩ := hC
  have hm : Measurable (projectedIncrement a s t) := (bProj_measurable a t).sub (bProj_measurable a s)
  have hmap := map_projectedIncrement a hst hD
  have hme := Ginibre.Fluct.completed_setIntegral
    (hf.comp hm) (rawPast_le s D hD)
  rw [setIntegral_congr_set (show C =ᵐ[rootCompleted] D from hCD)]
  calc
    _ = ∫ w in D, f (projectedIncrement a s t w) ∂root := hme
    _ = ∫ x, f x ∂(root.restrict D).map (projectedIncrement a s t) :=
      (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [show (root.restrict D).map (projectedIncrement a s t) =
        root D • gaussianReal 0 ((t-s)*‖a‖₊^2) from hmap, integral_smul_measure, smul_eq_mul]
      change (root D).toReal * _ = (root C).toReal * _
      rw [measure_congr hCD]

/-- The conditional first moment of the physical directional increment is
zero on every completed pair-history event. -/
theorem brownian_increment_mean (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, bProj a t w - bProj a s w ∂rootCompleted) = 0 := by
  have h := completed_increment_test (a := a) hst hC (fun x => x) measurable_id
  rw [integral_id_gaussianReal, mul_zero] at h
  exact h

/-- The conditional diagonal second moment is the length of the increment
times the squared length of the projection direction. -/
theorem brownian_increment_second (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, (bProj a t w - bProj a s w)^2 ∂rootCompleted) =
      rootCompleted.real C * ((t:ℝ)-(s:ℝ)) * ‖a‖^2 := by
  have h := completed_increment_test (a := a) hst hC (fun x => x^2) (by fun_prop)
  rw [Ginibre.Dyn.RootedSDE.gaussian_second] at h
  simpa only [projectedIncrement, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
    NNReal.coe_sub hst, mul_assoc] using h

theorem bProj_memLp (a : ℂ) (t : ℝ≥0) : MemLp (bProj a t) 2 rootCompleted := by
  have hm : MemLp (projectedIncrement a 0 t) 2 root := by
    apply (memLp_two_iff_integrable_sq ((bProj_measurable a t).sub (bProj_measurable a 0)).aestronglyMeasurable).mpr
    have hp := map_projectedIncrement a (zero_le (a := t)) (C := univ)
      (MeasurableSet.univ)
    simp only [Measure.restrict_univ, measure_univ, one_smul, tsub_zero] at hp
    have hmap : root.map (projectedIncrement a 0 t) = gaussianReal 0 (t*‖a‖₊^2) := hp
    have h := Ginibre.Dyn.RootedSDE.gaussian_pow_integrable (t*‖a‖₊^2) 2
    rw [← hmap] at h
    exact h.comp_measurable ((bProj_measurable a t).sub (bProj_measurable a 0))
  have hq : projectedIncrement a 0 t =ᵐ[root] bProj a t := by
    filter_upwards [rootedBrownian.2.1] with w hw
    simp only [projectedIncrement, bProj, (hw ()).1, inner_zero_right, sub_zero]
  have h' := (RelativeDynkin.completeLp_ae (hm.toLp _)).trans
    (show _ =ᵐ[rootCompleted] _ from hm.coeFn_toLp.trans hq)
  exact (Lp.memLp _).ae_eq h'

theorem bProj_squareMartingale (a : ℂ) : SquareMartingale (bProj a) := by
  let : MeasurableSpace JointPath := ambient root
  have hi (t : ℝ≥0) : Integrable (bProj a t) rootCompleted :=
    (bProj_memLp a t).integrable (by norm_num)
  refine ⟨⟨fun t => ⟨bProj_adapted a t, hi t⟩, ?_⟩, bProj_memLp a, ?_⟩
  · intro s t hst C hC
    have h := brownian_increment_mean a hst hC
    rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at h
    exact sub_eq_zero.mp h
  · filter_upwards [rootedBrownian.2.1] with w hw
    exact ⟨by simp [bProj, (hw ()).1], continuous_const.inner (hw ()).2⟩

open private Ginibre.Dirichlet.GeneratorMartingale.ae_integrable_drift_horizon
  Ginibre.Dirichlet.GeneratorMartingale.drift_stronglyAdapted
  Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod
  from Ginibre.Dirichlet.GeneratorMartingale

theorem timeDensity_intervalIntegrable {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) :
    ∀ᵐ w ∂root, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => g (Y s.toNNReal w)) volume 0 (t : ℝ) := by
  filter_upwards [Ginibre.Dirichlet.GeneratorMartingale.ae_integrable_drift_horizon
    RelativeDynkin.measurable_time_Y DiscreteCorrector.measurePreserving_Y hg hi] with w hw
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).mpr
    ((hw n).mono_set (Ioc_subset_Ioc_right hn))

theorem timeDensity_history {g : Conf → ℝ} (hg : Measurable g) (t : ℝ≥0) :
    Measurable[pairPast t] (timeDensity g t) := by
  let : MeasurableSpace JointPath := ambient root
  exact (Ginibre.Dirichlet.GeneratorMartingale.drift_stronglyAdapted RelativeDynkin.Y_progressive
    hg t).measurable

theorem timeDensity_integrable {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) (t : ℝ≥0) : Integrable (timeDensity g t) rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have ht := Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod
    RelativeDynkin.measurable_time_Y_completed measurePreserving_Y_completed hg hi 0 (t : ℝ)
  have he (w : JointPath) : timeDensity g t w =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), g (Y r.toNNReal w) :=
    intervalIntegral.integral_of_le (f := fun r => g (Y r.toNNReal w)) t.2
  exact ht.integral_prod_right.congr (Eventually.of_forall fun w => (he w).symm)

theorem timeDensity_const (r : ℝ) (t : ℝ≥0) (w : JointPath) :
    timeDensity (fun _ => r) t w = (t : ℝ) * r := by
  simp [timeDensity, intervalIntegral.integral_const, smul_eq_mul]

/-- The two mixed past-level terms in the product increment vanish on each
completed history event. -/
theorem past_product_increment {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, M t w * N t w ∂rootCompleted) -
      (∫ w in C, M s w * N s w ∂rootCompleted) =
      ∫ w in C, (M t w - M s w) * (N t w - N s w) ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hC' := history.le s C hC
  let U := fun w => M t w - M s w
  let V := fun w => N t w - N s w
  have hU : MemLp U 2 rootCompleted := (hM.2.1 t).sub (hM.2.1 s)
  have hV : MemLp V 2 rootCompleted := (hN.2.1 t).sub (hN.2.1 s)
  have cross (P Q : RealProcess) (hP : SquareMartingale P) (hQ : SquareMartingale Q) :
      (∫ w in C, P s w * (Q t w - Q s w) ∂rootCompleted) = 0 := by
    have hzero := past_mul_martingale_increment hQ hst ((hP.1.1 s).1.indicator hC)
      ((hP.2.1 s).indicator hC')
    rw [← integral_indicator hC']
    have heq (w : JointPath) :
        C.indicator (fun w => P s w * (Q t w - Q s w)) w =
          C.indicator (P s) w * (Q t w - Q s w) := by
      by_cases h : w ∈ C <;> simp [h]
    simpa only [heq] using hzero
  have hExp (w : JointPath) : (M t w * N t w) - (M s w * N s w) =
      (U w * V w + (M s w * V w)) + N s w * U w := by dsimp [U,V]; ring
  have h1 : IntegrableOn (fun w => U w * V w) C rootCompleted :=
    (hU.integrable_mul hV).integrableOn
  have h2 : IntegrableOn (fun w => M s w * V w) C rootCompleted :=
    ((hM.2.1 s).integrable_mul hV).integrableOn
  have h3 : IntegrableOn (fun w => N s w * U w) C rootCompleted :=
    ((hN.2.1 s).integrable_mul hU).integrableOn
  calc
    _ = ∫ w in C, (M t w * N t w) - (M s w * N s w) ∂rootCompleted :=
      (integral_sub ((hM.2.1 t).integrable_mul (hN.2.1 t)).integrableOn
        ((hM.2.1 s).integrable_mul (hN.2.1 s)).integrableOn).symm
    _ = (∫ w in C, U w * V w ∂rootCompleted) +
          (∫ w in C, M s w * V w ∂rootCompleted) +
          ∫ w in C, N s w * U w ∂rootCompleted := by
      simp_rw [hExp]
      exact (integral_add (h1.add h2) h3).trans
        (congrArg (· + ∫ w in C, N s w * U w ∂rootCompleted) (integral_add h1 h2))
    _ = _ := by
      have h2' : (∫ w in C, M s w * V w ∂rootCompleted) = 0 := cross M N hM hN
      have h3' : (∫ w in C, N s w * U w ∂rootCompleted) = 0 := cross N M hN hM
      rw [h2',h3',add_zero,add_zero]

/-- Conditional cross increments give an equivalent formulation of the
product-martingale identity in the frozen contract. -/
theorem productCompensator_iff_increment {M N : RealProcess}
    (hM : SquareMartingale M) (hN : SquareMartingale N) {g : Conf → ℝ}
    (hg : Measurable g) (hi : Integrable g palmLaw) :
    ProductCompensator M N g ↔
      ∀ s t : ℝ≥0, s ≤ t → ∀ C : Set JointPath, MeasurableSet[pairPast s] C →
      (∫ w in C, (M t w - M s w)*(N t w - N s w) ∂rootCompleted) =
        ∫ w in C, timeDensity g t w - timeDensity g s w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hp (t : ℝ≥0) : Integrable (fun w => M t w * N t w) rootCompleted :=
    (hM.2.1 t).integrable_mul (hN.2.1 t)
  have hd := timeDensity_integrable hg hi
  have hEq (t : ℝ≥0) (C : Set JointPath) :
      (∫ w in C, M t w * N t w - timeDensity g t w ∂rootCompleted) =
        (∫ w in C, M t w * N t w ∂rootCompleted) - ∫ w in C, timeDensity g t w ∂rootCompleted :=
    integral_sub (hp t).integrableOn (hd t).integrableOn
  have combine (s t : ℝ≥0) (hst : s ≤ t) (C : Set JointPath)
      (hC : MeasurableSet[pairPast s] C) :
      ((∫ w in C, M t w * N t w - timeDensity g t w ∂rootCompleted) =
        ∫ w in C, M s w * N s w - timeDensity g s w ∂rootCompleted) ↔
      ((∫ w in C, (M t w - M s w)*(N t w - N s w) ∂rootCompleted) =
        ∫ w in C, timeDensity g t w - timeDensity g s w ∂rootCompleted) := by
    rw [hEq, hEq, ← past_product_increment hM hN hst hC,
      integral_sub (hd t).integrableOn (hd s).integrableOn]
    constructor <;> intro h <;> linarith
  constructor
  · intro h s t hst C hC
    exact (combine s t hst C hC).mp (h.2.2.2.2 s t hst C hC)
  · intro h
    refine ⟨hg, hi, timeDensity_intervalIntegrable hg hi, ?_, ?_⟩
    · intro t
      exact ⟨((hM.1.1 t).1.mul (hN.1.1 t).1).sub (timeDensity_history hg t), (hp t).sub (hd t)⟩
    · intro s t hst C hC
      exact (combine s t hst C hC).mpr (h s t hst C hC)

open private Ginibre.Fluct.RelativeDynkin.rootCompleted_trim
  from Ginibre.Fluct.RelativeDynkin

private theorem bProj_add_apply (a b : ℂ) (t : ℝ≥0) (w : JointPath) :
    bProj (a+b) t w = bProj a t w + bProj b t w := by simp [bProj,inner_add_left]

/-- The completed-history conditional covariance retains the physical
normalization and permits arbitrary projection directions. -/
theorem brownian_increment_cross (a b : ℂ) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, (bProj a t w - bProj a s w)*(bProj b t w - bProj b s w) ∂rootCompleted) =
      rootCompleted.real C * ((t:ℝ)-(s:ℝ)) * inner ℝ a b := by
  let : MeasurableSpace JointPath := ambient root
  let U := fun w => bProj a t w - bProj a s w
  let V := fun w => bProj b t w - bProj b s w
  have hU : MemLp U 2 rootCompleted := (bProj_memLp a t).sub (bProj_memLp a s)
  have hV : MemLp V 2 rootCompleted := (bProj_memLp b t).sub (bProj_memLp b s)
  have he (w : JointPath) : (bProj (a+b) t w - bProj (a+b) s w)^2 =
      (U w ^ 2 + V w ^ 2) + 2*(U w * V w) := by
    rw [bProj_add_apply, bProj_add_apply]; dsimp [U,V]; ring
  have h := brownian_increment_second (a+b) hst hC
  simp_rw [he] at h
  have h1 : IntegrableOn (fun w => U w ^ 2) C rootCompleted := hU.integrable_sq.integrableOn
  have h2 : IntegrableOn (fun w => V w ^ 2) C rootCompleted := hV.integrable_sq.integrableOn
  have h3 : IntegrableOn (fun w => U w * V w) C rootCompleted := (hU.integrable_mul hV).integrableOn
  have hsplit :
      (∫ w in C, U w ^ 2 + V w ^ 2 + 2*(U w * V w) ∂rootCompleted) =
        ((∫ w in C, U w^2 ∂rootCompleted) + ∫ w in C, V w^2 ∂rootCompleted) +
          2 * ∫ w in C, U w * V w ∂rootCompleted :=
    (integral_add (h1.add h2) (h3.const_mul 2)).trans
      (congrArg₂ (· + ·) (integral_add h1 h2) (integral_const_mul 2 _))
  rw [hsplit,
    show (∫ w in C, U w ^ 2 ∂rootCompleted) = _ from brownian_increment_second a hst hC,
    show (∫ w in C, V w ^ 2 ∂rootCompleted) = _ from brownian_increment_second b hst hC,
    norm_add_sq_real] at h
  change (∫ w in C, U w * V w ∂rootCompleted) = _
  linarith

/-- The physical Brownian compensator in the actual rooted pair history. -/
theorem ginInf_physicalBrownianBracket : PhysicalBrownianBracket := by
  refine ⟨bProj_squareMartingale, fun a b => ?_⟩
  apply (productCompensator_iff_increment (bProj_squareMartingale a)
    (bProj_squareMartingale b) measurable_const (integrable_const _)).mpr
  intro s t hst C hC
  rw [brownian_increment_cross a b hst hC]
  simp_rw [timeDensity_const, ← sub_mul]
  let : MeasurableSpace JointPath := ambient root
  rw [setIntegral_const, smul_eq_mul, mul_assoc]


open Ginibre.ConfSpace.Campbell (confKernel)

private theorem integrable_realInner_Lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b : Lp ℂ 2 μ) : Integrable (fun x => inner ℝ (a x) (b x)) μ := by
  have hm := (Lp.stronglyMeasurable a).measurable.inner (𝕜 := ℝ) (Lp.stronglyMeasurable b).measurable
  exact ((Lp.memLp a).norm.integrable_mul (Lp.memLp b).norm).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => abs_real_inner_le_norm _ _)

private def tagSlotLp (a : ℂ) (u : RelDom) : RelativeForm.DSlot :=
  Lp.const 2 palmLaw a - commonDer u

private theorem tagSlotLp_ae (a : ℂ) (u : RelDom) :
    tagSlotLp a u =ᵐ[palmLaw] dSlot a u :=
  (Lp.coeFn_sub _ _).trans ((Lp.coeFn_const 2 palmLaw a).sub EventuallyEq.rfl)

private theorem occInner_measurable (u v : RelDom) :
    Measurable (fun p : Conf × ℂ => inner ℝ (occDer u p) (occDer v p)) :=
  (Lp.stronglyMeasurable (occDer u)).measurable.inner (𝕜 := ℝ) (Lp.stronglyMeasurable (occDer v)).measurable

private theorem occInner_integrable (u v : RelDom) :
    Integrable (fun p : Conf × ℂ => inner ℝ (occDer u p) (occDer v p)) GinInst.νs :=
  integrable_realInner_Lp (occDer u) (occDer v)

theorem slotPair_measurable (a b : ℂ) (u v : RelDom) : Measurable (slotPair a b u v) := by
  have ht (x : ℂ) (j : RelDom) : Measurable (dSlot x j) :=
    measurable_const.sub (Lp.stronglyMeasurable (commonDer j)).measurable
  exact ((ht a u).inner (𝕜 := ℝ) (ht b v)).add
    ((occInner_measurable u v).stronglyMeasurable.integral_kernel_prod_right'
      (κ := confKernel)).measurable

theorem slotPair_integrable (a b : ℂ) (u v : RelDom) : Integrable (slotPair a b u v) palmLaw := by
  have ht : Integrable (fun η => inner ℝ (dSlot a u η) (dSlot b v η)) palmLaw :=
    (integrable_realInner_Lp (tagSlotLp a u) (tagSlotLp b v)).congr <|
      by
        filter_upwards [tagSlotLp_ae a u, tagSlotLp_ae b v] with _ ha hb
        exact congrArg₂ (inner ℝ) ha hb
  exact ht.add (occInner_integrable u v).integral_compProd

/-- The expected slot density is the sum of the two Hilbert pairings in
the exact derivative classes of the closed relative form. -/
theorem integral_slotPair (a b : ℂ) (u v : RelDom) :
    (∫ η, slotPair a b u v η ∂palmLaw) =
      inner ℝ (tagSlotLp a u) (tagSlotLp b v) + inner ℝ (occDer u) (occDer v) := by
  have he : (fun η => inner ℝ (tagSlotLp a u η) (tagSlotLp b v η)) =ᵐ[palmLaw]
      fun η => inner ℝ (dSlot a u η) (dSlot b v η) := by
    filter_upwards [tagSlotLp_ae a u, tagSlotLp_ae b v] with _ ha hb
    exact congrArg₂ (inner ℝ) ha hb
  have hf := occInner_integrable u v
  have hO : Integrable
      (fun η : Conf => ∫ z, inner ℝ (occDer u (η,z)) (occDer v (η,z)) ∂η.toMeasure) palmLaw :=
    hf.integral_compProd
  have hT : Integrable (fun η => inner ℝ (dSlot a u η) (dSlot b v η)) palmLaw :=
    (integrable_realInner_Lp _ _).congr he
  have hfo : (∫ η, ∫ z, inner ℝ (occDer u (η,z)) (occDer v (η,z)) ∂η.toMeasure ∂palmLaw) =
      ∫ p, inner ℝ (occDer u p) (occDer v p) ∂GinInst.νs :=
    (Measure.integral_compProd hf).symm
  unfold slotPair
  rw [integral_add hT hO, hfo, ← integral_congr_ae he, L2.inner_def, L2.inner_def]

theorem integral_slotPair_zero (u v : RelDom) :
    (∫ η, slotPair 0 0 u v η ∂palmLaw) = 2 * E u v := by
  rw [integral_slotPair]
  change _ = 2 * RelativeForm.energy u v
  simp [RelativeForm.energy, tagSlotLp, inner_neg_left, inner_neg_right]

theorem integral_slotPair_self (a : ℂ) (u : RelDom) :
    (∫ η, slotPair a a u u η ∂palmLaw) = cellAction a u := by
  rw [integral_slotPair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rfl

/-- The common derivative enters the physical mixed slot with a minus sign. -/
theorem integral_slotPair_mixed (a : ℂ) (u v : RelDom) :
    (∫ η, slotPair a 0 u v η ∂palmLaw) =
      2 * E u v - 2 * inner ℝ (forceLp a) (value v) := by
  rw [integral_slotPair]
  change _ = 2 * RelativeForm.energy u v - _
  simp only [tagSlotLp, map_zero, zero_sub, inner_sub_left, inner_neg_right,
    RelativeForm.energy, LinearMap.mk₂_apply]
  rw [RelativeForm.force_pairing]
  ring

theorem integral_mixed_zero_of_generator {a : ℂ} {u : RelDom}
    (hu : GeneratorPair relativeForm (value u) (-forceLp a)) (v : RelDom) :
    (∫ η, slotPair a 0 u v η ∂palmLaw) = 0 := by
  obtain ⟨u', hu', hf⟩ := hu
  have hEq : u' = u := relativeForm.injective hu'
  subst u'
  rw [integral_slotPair_mixed, hf, inner_neg_left, neg_neg]
  ring

theorem integral_mixed_rate (a : ℂ) (u : RelDom) :
    (∫ η, -inner ℝ a (commonDer u η) ∂palmLaw) =
      -2 * inner ℝ (forceLp a) (value u) := by
  have h : (∫ η, inner ℝ a (commonDer u η) ∂palmLaw) =
      inner ℝ (Lp.const 2 palmLaw a) (commonDer u) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 palmLaw a] with η hη
    simp only [hη, Function.const_apply]
  rw [integral_neg, h, RelativeForm.force_pairing]
  ring

/-- A square-integrable innovation with zero integral on each past event
is orthogonal to every square-integrable observable of that past. -/
theorem past_mul_centered {s : ℝ≥0} {f g : JointPath → ℝ}
    (hf : Measurable[pairPast s] f) (hfL : MemLp f 2 rootCompleted)
    (hgL : MemLp g 2 rootCompleted)
    (hzero : ∀ C : Set JointPath, MeasurableSet[pairPast s] C →
      (∫ w in C, g w ∂rootCompleted) = 0) :
    (∫ w, f w * g w ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  have hg := hgL.integrable (by norm_num)
  have hprod : Integrable (f * g) rootCompleted := hfL.integrable_mul hgL
  have hce : rootCompleted[g | pairPast s] =ᵐ[rootCompleted] 0 := by
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (history.le s) hg
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable
    intro C hC _
    change (∫ w in C, (0:ℝ) ∂rootCompleted) = _
    rw [hzero C hC, integral_zero]
  have hpull := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hprod hg
  change (∫ w, (f*g) w ∂rootCompleted) = 0
  rw [← integral_condExp (history.le s)]
  apply integral_eq_zero_of_ae
  filter_upwards [hpull,hce] with w h1 h2
  change rootCompleted[f*g | pairPast s] w = 0
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

/-- Exact second moment of a finite row of square-integrable martingale
differences, for any increasing deterministic schedule in the pair history. -/
theorem centered_sum_secondMoment {q : ℕ → ℝ≥0} (hq : Monotone q)
    {n : ℕ} {D : ℕ → JointPath → ℝ}
    (hL : ∀ i < n, MemLp (D i) 2 rootCompleted)
    (hM : ∀ i < n, Measurable[pairPast (q (i+1))] (D i))
    (hZ : ∀ i < n, ∀ C : Set JointPath, MeasurableSet[pairPast (q i)] C →
      (∫ w in C, D i w ∂rootCompleted) = 0) :
    (∫ w, (∑ i ∈ Finset.range n, D i w)^2 ∂rootCompleted) =
      ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  induction n with
  | zero => simp
  | succ n ih =>
    let S : JointPath → ℝ := fun w => ∑ i ∈ Finset.range n, D i w
    have hS : MemLp S 2 rootCompleted :=
      memLp_finsetSum _ fun i hi => hL i ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self n))
    have hSm : Measurable[pairPast (q n)] S := by
      apply Finset.measurable_sum
      intro i hi
      have hni := Finset.mem_range.mp hi
      exact (hM i (hni.trans (Nat.lt_succ_self n))).mono
        (history.mono (hq (Nat.succ_le_of_lt hni))) le_rfl
    have hN : MemLp (D n) 2 rootCompleted := hL n (Nat.lt_succ_self n)
    have h0 := past_mul_centered hSm hS hN (hZ n (Nat.lt_succ_self n))
    have he (w : JointPath) :
        (∑ i ∈ Finset.range (n+1), D i w)^2 =
          (S w^2 + (D n w)^2) + 2*(S w * D n w) := by
      rw [Finset.sum_range_succ]
      change (S w+D n w)^2 = _
      ring
    have hInt :
        (∫ w, (S w^2 + (D n w)^2) + 2*(S w * D n w) ∂rootCompleted) =
          ((∫ w, (S w)^2 ∂rootCompleted) + ∫ w, (D n w)^2 ∂rootCompleted) +
            2 * ∫ w, S w * D n w ∂rootCompleted :=
      (integral_add (hS.integrable_sq.add hN.integrable_sq)
        ((hS.integrable_mul hN).const_mul 2)).trans
        (congrArg₂ (· + ·) (integral_add hS.integrable_sq hN.integrable_sq) (integral_const_mul 2 _))
    have hfirst : (∫ w, (S w)^2 ∂rootCompleted) = ∑ i ∈ Finset.range n,
        ∫ w, (D i w)^2 ∂rootCompleted :=
      ih (fun i hi => hL i (hi.trans (Nat.lt_succ_self n)))
        (fun i hi => hM i (hi.trans (Nat.lt_succ_self n)))
        (fun i hi => hZ i (hi.trans (Nat.lt_succ_self n)))
    simp_rw [he]
    rw [hInt, hfirst, h0, mul_zero, add_zero, Finset.sum_range_succ]

/-- Predictable bounded weights preserve the centered difference property.
This is the finite-chart estimate used for coordinate quadratic terms. -/
theorem weighted_centered_sum_le {q : ℕ → ℝ≥0} (hq : Monotone q) {n : ℕ}
    {D W : ℕ → JointPath → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ i < n, MemLp (D i) 2 rootCompleted)
    (hM : ∀ i < n, Measurable[pairPast (q (i+1))] (D i))
    (hZ : ∀ i < n, ∀ C : Set JointPath, MeasurableSet[pairPast (q i)] C →
      (∫ w in C, D i w ∂rootCompleted) = 0)
    (hW : ∀ i < n, Measurable[pairPast (q i)] (W i))
    (hb : ∀ i < n, ∀ᵐ w ∂rootCompleted, |W i w| ≤ K) :
    (∫ w, (∑ i ∈ Finset.range n, W i w * D i w)^2 ∂rootCompleted) ≤
      K^2 * ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hWa (i : ℕ) (hi : i<n) : Measurable (W i) :=
    (hW i hi).mono (history.le _) le_rfl
  have hWM (i : ℕ) (hi : i<n) : MemLp (W i) 2 rootCompleted :=
    (memLp_const K).of_le (hWa i hi).aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hK] using hb i hi)
  have hD (i : ℕ) (hi : i<n) : MemLp (fun w => W i w * D i w) 2 rootCompleted :=
    ((hL i hi).norm.const_mul K).of_le
      ((hWa i hi).mul ((hM i hi).mono (history.le _) le_rfl)).aestronglyMeasurable (by
        filter_upwards [hb i hi] with w hw
        rw [norm_mul, Real.norm_eq_abs (W i w), norm_mul, Real.norm_of_nonneg hK, norm_norm]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hmd (i : ℕ) (hi : i<n) : Measurable[pairPast (q (i+1))] (fun w => W i w * D i w) :=
    ((hW i hi).mono (history.mono (hq (Nat.le_succ i))) le_rfl).mul (hM i hi)
  have hzd (i : ℕ) (hi : i<n) (C : Set JointPath) (hC : MeasurableSet[pairPast (q i)] C) :
      (∫ w in C, W i w * D i w ∂rootCompleted) = 0 := by
    have hC' := history.le (q i) C hC
    have hh := past_mul_centered ((hW i hi).indicator hC) ((hWM i hi).indicator hC')
      (hL i hi) (hZ i hi)
    rw [← integral_indicator hC']
    have eq (w : JointPath) :
        C.indicator (fun w => W i w * D i w) w = C.indicator (W i) w * D i w := by
      by_cases h : w ∈ C <;> simp [h]
    simpa only [eq] using hh
  rw [centered_sum_secondMoment hq hD hmd hzd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ht : i<n := Finset.mem_range.mp hi
  rw [← integral_const_mul]
  apply integral_mono_ae (hD i ht).integrable_sq ((hL i ht).integrable_sq.const_mul _)
  filter_upwards [hb i ht] with w hw
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg _)

open private Ginibre.Fluct.DiscreteCorrector.integrable_completed
  from Ginibre.Fluct.DiscreteCorrector

open private Ginibre.Dyn.RootedSDE.gaussian_fourth from Ginibre.Dyn.RootedSDE

private theorem projectedIncrement_fourth_integrable (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun w => projectedIncrement a s t w ^ 4) rootCompleted := by
  have hmap :=
    map_projectedIncrement a hst (C := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, measure_univ, one_smul] at hmap
  have hi := Ginibre.Dyn.RootedSDE.gaussian_pow_integrable ((t-s)*‖a‖₊^2) 4
  have hmap' : root.map (projectedIncrement a s t) = _ := hmap
  rw [← hmap'] at hi
  exact Ginibre.Fluct.DiscreteCorrector.integrable_completed
    (hi.comp_measurable ((bProj_measurable a t).sub (bProj_measurable a s)))

/-- A physical Brownian squared-increment error centered at its covariance. -/
def brownianSquareError (a : ℂ) (s t : ℝ≥0) (w : JointPath) : ℝ :=
  (bProj a t w - bProj a s w)^2 - ((t:ℝ)-(s:ℝ))*‖a‖^2

theorem brownianSquareError_measurable (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pairPast t] (brownianSquareError a s t) := by
  have hm := ((bProj_adapted a t).sub ((bProj_adapted a s).mono (history.mono hst) le_rfl)).pow_const 2
  exact hm.sub measurable_const

theorem brownianSquareError_L2 (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (brownianSquareError a s t) 2 rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hmt : Measurable[pairPast t] (fun w => (projectedIncrement a s t w)^2) :=
    ((bProj_adapted a t).sub ((bProj_adapted a s).mono (history.mono hst) le_rfl)).pow_const 2
  have hm := hmt.mono (history.le t) le_rfl
  have hI : Integrable (fun w => ((projectedIncrement a s t w)^2)^2) rootCompleted := by
    simpa only [← pow_mul] using projectedIncrement_fourth_integrable a hst
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hI).sub (memLp_const _)

theorem brownianSquareError_centered (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, brownianSquareError a s t w ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  have hp : IntegrableOn (fun w => (bProj a t w - bProj a s w)^2) C rootCompleted :=
    (((bProj_memLp a t).sub (bProj_memLp a s)).integrable_sq).integrableOn
  unfold brownianSquareError
  rw [integral_sub hp (integrable_const _), brownian_increment_second a hst hC,
    setIntegral_const, smul_eq_mul, mul_assoc, sub_self]

private theorem completed_real_univ : rootCompleted.real univ = 1 := by
  let : MeasurableSpace JointPath := ambient root
  simp [Measure.real_def]

theorem brownianSquareError_secondMoment (a : ℂ) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ w, (brownianSquareError a s t w)^2 ∂rootCompleted) =
      2 * (((t:ℝ)-(s:ℝ))*‖a‖^2)^2 := by
  let : MeasurableSpace JointPath := ambient root
  let c := ((t:ℝ)-(s:ℝ))*‖a‖^2
  let f := projectedIncrement a s t
  have h4 : (∫ w, f w ^ 4 ∂rootCompleted) = 3*c^2 := by
    have hh := completed_increment_test (a := a) hst (C := univ) MeasurableSet.univ
      (fun x => x^4) (by fun_prop)
    rw [Ginibre.Dyn.RootedSDE.gaussian_fourth] at hh
    simpa only [Measure.restrict_univ, completed_real_univ, one_mul, NNReal.coe_mul,
      NNReal.coe_pow, coe_nnnorm, NNReal.coe_sub hst, c, f] using hh
  have h2 : (∫ w, f w ^ 2 ∂rootCompleted) = c := by
    have hh := brownian_increment_second a hst (C := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ, completed_real_univ, one_mul, c, f,
      projectedIncrement] using hh
  have he (w : JointPath) : (brownianSquareError a s t w)^2 =
      (f w ^ 4 - 2*c*(f w)^2) + c^2 := by dsimp [brownianSquareError,f,c,projectedIncrement]; ring
  have h4i := projectedIncrement_fourth_integrable a hst
  have h2i : Integrable (fun w => f w^2) rootCompleted :=
    ((bProj_memLp a t).sub (bProj_memLp a s)).integrable_sq
  have hs :
      (∫ w, (f w ^ 4 - 2*c*(f w)^2) + c^2 ∂rootCompleted) =
        ((∫ w, f w^4 ∂rootCompleted) - 2*c*∫ w, f w^2 ∂rootCompleted) + c^2 := by
    calc
      _ = ((∫ w, f w^4 ∂rootCompleted) - ∫ w, 2*c*(f w)^2 ∂rootCompleted) +
          ∫ _, c^2 ∂rootCompleted :=
        (integral_add (h4i.sub (h2i.const_mul _)) (integrable_const _)).trans
          (congrArg (· + ∫ _, c^2 ∂rootCompleted) (integral_sub h4i (h2i.const_mul _)))
      _ = _ := by rw [integral_const_mul, integral_const, completed_real_univ, one_smul]
  simp_rw [he]
  rw [hs, h4, h2]
  ring

theorem dyadicTime_mono (t : ℝ≥0) (n : ℕ) : Monotone (dyadicTime t n) := by
  intro i j hij
  unfold dyadicTime
  gcongr

theorem dyadicTime_step (t : ℝ≥0) (n k : ℕ) :
    (dyadicTime t n (k+1) : ℝ) - (dyadicTime t n k : ℝ) =
      (t:ℝ) / ((2^n : ℕ) : ℝ) := by
  simp only [dyadicTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
    Nat.cast_one]
  push_cast
  ring

/-- Squared-increment errors with bounded predictable weights vanish in
(L^2) at the dyadic mesh rate. -/
theorem brownian_weighted_dyadic_error (a : ℂ) (T : ℝ≥0) (n : ℕ)
    {W : ℕ → JointPath → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ k < 2^n, Measurable[pairPast (dyadicTime T n k)] (W k))
    (hb : ∀ k < 2^n, ∀ᵐ w ∂rootCompleted, |W k w| ≤ K) :
    (∫ w, (∑ k ∈ Finset.range (2^n), W k w *
      brownianSquareError a (dyadicTime T n k) (dyadicTime T n (k+1)) w)^2 ∂rootCompleted) ≤
      K^2 * (2 * ((T:ℝ)*‖a‖^2)^2) / ((2^n : ℕ) : ℝ) := by
  let q := dyadicTime T n
  have hq : Monotone q := dyadicTime_mono T n
  have hs (k : ℕ) : q k ≤ q (k+1) := hq (Nat.le_succ k)
  have h := weighted_centered_sum_le hq hK
    (D := fun k => brownianSquareError a (q k) (q (k+1)))
    (fun i _ => brownianSquareError_L2 a (hs i))
    (fun i _ => brownianSquareError_measurable a (hs i))
    (fun i _ _ hC => brownianSquareError_centered a (hs i) hC) hW hb
  have he (i : ℕ) : (∫ w, (brownianSquareError a (q i) (q (i+1)) w)^2 ∂rootCompleted) =
      2 * (((T:ℝ)/((2^n:ℕ):ℝ))*‖a‖^2)^2 := by
    rw [brownianSquareError_secondMoment a (hs i), dyadicTime_step]
  simp_rw [he] at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  refine h.trans_eq ?_
  have hden : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Chebyshev's inequality from the completed pair law, with the event
measured by the pinned rooted law. -/
theorem root_measure_abs_gt_le_secondMoment {F : JointPath → ℝ} (hF : MemLp F 2 rootCompleted)
    {ε : ℝ} (hε : 0 < ε) :
    root {w | ε < |F w|} ≤
      ENNReal.ofReal ((∫ w, (F w)^2 ∂rootCompleted) / ε^2) := by
  let : MeasurableSpace JointPath := ambient root
  change rootCompleted {w | ε < |F w|} ≤ _
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε),
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ ≤ ENNReal.ofReal (ε^2)*rootCompleted {w | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((F w)^2)} := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
      intro w hw
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [sq_abs] using pow_le_pow_left₀ hε.le (le_of_lt hw) 2)
    _ ≤ ∫⁻ w, ENNReal.ofReal ((F w)^2) ∂rootCompleted :=
      mul_meas_ge_le_lintegral₀ ((hF.integrable_sq).aestronglyMeasurable.aemeasurable.ennreal_ofReal) _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hF.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm

/-- A vanishing completed-law second moment proves convergence in probability
under the rooted law for the same representatives. -/
theorem inProb_of_secondMoment_zero {F : ℕ → JointPath → ℝ}
    (hF : ∀ n, MemLp (F n) 2 rootCompleted)
    (h : Tendsto (fun n => ∫ w, (F n w)^2 ∂rootCompleted) atTop (𝓝 0)) :
    InProb root atTop F 0 := by
  intro ε hε
  have hp : Tendsto (fun n => ENNReal.ofReal ((∫ w, (F n w)^2 ∂rootCompleted) / ε^2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (h.div_const (ε^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun _ => zero_le)
  exact Eventually.of_forall fun n => by
    simpa only [sub_zero] using root_measure_abs_gt_le_secondMoment (hF n) hε

private theorem brownian_diagonal_mesh_error (a : ℂ) (T : ℝ≥0) (n : ℕ) (w : JointPath) :
    dyadicCovariation (bProj a) (bProj a) T n w - (T : ℝ) * ‖a‖^2 =
      ∑ k ∈ Finset.range (2^n), brownianSquareError a (dyadicTime T n k)
        (dyadicTime T n (k+1)) w := by
  simp only [dyadicCovariation, brownianSquareError, dyadicTime_step, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
  have hden : ((2^n:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

private theorem brownian_diagonal_mesh_error_L2 (a : ℂ) (T : ℝ≥0) (n : ℕ) :
    MemLp (fun w => dyadicCovariation (bProj a) (bProj a) T n w - (T : ℝ)*‖a‖^2)
      2 rootCompleted := by
  simp_rw [brownian_diagonal_mesh_error]
  exact memLp_finsetSum _ fun i _ =>
    brownianSquareError_L2 a (dyadicTime_mono T n (Nat.le_succ i))

theorem brownian_diagonal_mesh_secondMoment_le (a : ℂ) (T : ℝ≥0) (n : ℕ) :
    (∫ w, (dyadicCovariation (bProj a) (bProj a) T n w - (T : ℝ)*‖a‖^2)^2 ∂rootCompleted) ≤
      2 * ((T:ℝ)*‖a‖^2)^2 / ((2^n:ℕ):ℝ) := by
  simp_rw [brownian_diagonal_mesh_error]
  simpa only [one_mul, one_pow] using brownian_weighted_dyadic_error a T n
    (W := fun _ _ => 1) (K := 1) zero_le_one (fun _ _ => measurable_const)
    (fun _ _ => Eventually.of_forall fun _ => by rw [abs_one])

private theorem brownian_cross_mesh_error (a b : ℂ) (T : ℝ≥0) (n : ℕ) (w : JointPath) :
    let F (x : ℂ) := dyadicCovariation (bProj x) (bProj x) T n w - (T:ℝ)*‖x‖^2
    dyadicCovariation (bProj a) (bProj b) T n w - timeDensity (fun _ => inner ℝ a b) T w =
      (F (a+b) - F a - F b)/2 := by
  dsimp only
  have he (j : ℕ) :
      let s := dyadicTime T n j
      let t := dyadicTime T n (j+1)
      (bProj (a+b) t w - bProj (a+b) s w) *
        (bProj (a+b) t w - bProj (a+b) s w) =
      (bProj a t w - bProj a s w)*(bProj a t w - bProj a s w) +
      (bProj b t w - bProj b s w)*(bProj b t w - bProj b s w) +
      2*((bProj a t w - bProj a s w)*(bProj b t w - bProj b s w)) := by
    dsimp only
    rw [bProj_add_apply, bProj_add_apply]
    ring
  simp only [dyadicCovariation, timeDensity_const, norm_add_sq_real]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem polarized_error_inProb {F G H : ℕ → JointPath → ℝ}
    (hF : InProb root atTop F 0) (hG : InProb root atTop G 0)
    (hH : InProb root atTop H 0) :
    InProb root atTop (fun n w => (F n w-G n w-H n w)/2) 0 := by
  intro ε hε
  let A (R : ℕ → JointPath → ℝ) (n : ℕ) := {w | ε/2 < |R n w - 0|}
  have hε' : 0 < ε/2 := by positivity
  have hlim := ((hF _ hε').add (hG _ hε')).add (hH _ hε')
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun n => ?_
  calc
    _ ≤ root ((A F n ∪ A G n) ∪ A H n) := by
      apply measure_mono
      intro w hw
      by_contra hn
      have hx : |F n w| ≤ ε/2 := by
        apply le_of_not_gt
        intro h
        exact hn (Or.inl (Or.inl (by simpa [A] using h)))
      have hy : |G n w| ≤ ε/2 := by
        apply le_of_not_gt
        intro h
        exact hn (Or.inl (Or.inr (by simpa [A] using h)))
      have hz : |H n w| ≤ ε/2 := by
        apply le_of_not_gt
        intro h
        exact hn (Or.inr (by simpa [A] using h))
      have h₁ : |F n w-G n w| ≤ |F n w|+|G n w| := by
        simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (F n w) (-G n w)
      have h₂ : |F n w-G n w-H n w| ≤ |F n w-G n w|+|H n w| := by
        simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (F n w-G n w) (-H n w)
      change ε < |(F n w-G n w-H n w)/2 - 0| at hw
      rw [sub_zero, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hw
      linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

private theorem brownian_diagonal_mesh_secondMoment_tendsto (a : ℂ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      ∫ w, (dyadicCovariation (bProj a) (bProj a) T n w - (T:ℝ)*‖a‖^2)^2 ∂rootCompleted)
      atTop (𝓝 0) := by
  let C := 2 * ((T:ℝ)*‖a‖^2)^2
  have h : Tendsto (fun n : ℕ => C/((2^n:ℕ):ℝ)) atTop (𝓝 0) := by
    have h := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).tendsto_atTop_zero).const_mul C
    convert h using 1
    · funext n
      simp [div_eq_mul_inv]
    · simp
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (brownian_diagonal_mesh_secondMoment_le a T) h

/-- The literal dyadic cross sum of the physical Brownian projections. -/
theorem ginInf_physicalBrownianCovariation (a b : ℂ) :
    CovariationRep (bProj a) (bProj b) (fun _ => inner ℝ a b) := by
  intro T ε hε
  have h (e : ℂ) : InProb root atTop (fun n w =>
      dyadicCovariation (bProj e) (bProj e) T n w - (T:ℝ)*‖e‖^2) 0 :=
    inProb_of_secondMoment_zero (brownian_diagonal_mesh_error_L2 e T)
      (brownian_diagonal_mesh_secondMoment_tendsto e T)
  have hp := polarized_error_inProb (h (a+b)) (h a) (h b) ε hε
  simpa only [← brownian_cross_mesh_error, sub_zero] using hp

/-- Time integration is insensitive to the choice of Borel density version
under the invariant Palm marginal, on one rooted full event for all times. -/
theorem timeDensity_congr_ae_all {f g : Conf → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[palmLaw] g) :
    ∀ᵐ w ∂root, ∀ t : ℝ≥0, timeDensity f t w = timeDensity g t w := by
  have hm := RelativeDynkin.measurable_time_Y
  have heq :
      ∀ᵐ w ∂root, ∀ᵐ r ∂(volume : Measure ℝ), f (Y r.toNNReal w) = g (Y r.toNNReal w) := by
    apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := root)
      (p := fun r w => f (Y r.toNNReal w) = g (Y r.toNNReal w))
      (measurableSet_eq_fun (hf.comp hm) (hg.comp hm))).mp
    exact Eventually.of_forall fun r =>
      (DiscreteCorrector.measurePreserving_Y r.toNNReal).quasiMeasurePreserving.ae he
  filter_upwards [heq] with w hw
  intro t
  exact intervalIntegral.integral_congr_ae (hw.mono fun _ hh _ => hh)

theorem timeDensity_add_ae_all {f g : Conf → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f palmLaw) (hgi : Integrable g palmLaw) :
    ∀ᵐ w ∂root, ∀ t : ℝ≥0, timeDensity (f+g) t w = timeDensity f t w + timeDensity g t w := by
  filter_upwards [timeDensity_intervalIntegrable hf hfi, timeDensity_intervalIntegrable hg hgi]
    with w hfw hgw
  intro t
  exact intervalIntegral.integral_add (hfw t) (hgw t)

/-- Add two continuous square-integrable martingales in the actual history. -/
theorem squareMartingale_add {M N : RealProcess} (hM : SquareMartingale M) (hN : SquareMartingale N) :
    SquareMartingale (fun t w => M t w + N t w) := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨⟨fun t => ⟨((hM.1.1 t).1.add (hN.1.1 t).1),
    (hM.1.1 t).2.add (hN.1.1 t).2⟩, ?_⟩, fun t => (hM.2.1 t).add (hN.2.1 t), ?_⟩
  · intro s t hst C hC
    rw [integral_add (hM.1.1 t).2.integrableOn (hN.1.1 t).2.integrableOn,
      integral_add (hM.1.1 s).2.integrableOn (hN.1.1 s).2.integrableOn,
      hM.1.2 s t hst C hC, hN.1.2 s t hst C hC]
  · filter_upwards [hM.2.2, hN.2.2] with w hw hz
    exact ⟨by rw [hw.1,hz.1,add_zero], hw.2.add hz.2⟩

theorem productCompensator_comm {M N : RealProcess} {g : Conf → ℝ}
    (h : ProductCompensator M N g) : ProductCompensator N M g := by
  simpa only [ProductCompensator, mul_comm (N _ _) (M _ _)] using h

theorem productCompensator_congr_density {M N : RealProcess} {f g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (hf : ProductCompensator M N f) (hg : Measurable g) (he : f =ᵐ[palmLaw] g) :
    ProductCompensator M N g := by
  have hgi := hf.2.1.congr he
  apply (productCompensator_iff_increment hM hN hg hgi).mpr
  intro s t hst C hC
  rw [(productCompensator_iff_increment hM hN hf.1 hf.2.1).mp hf s t hst C hC]
  apply integral_congr_ae
  have hpath := timeDensity_congr_ae_all hf.1 hg he
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ w ∂rootCompleted, _ from hpath)] with w hw
  rw [hw t, hw s]

/-- Product compensators are additive in the first martingale and its density. -/
theorem productCompensator_add_left {M N P : RealProcess} {f g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N) (hP : SquareMartingale P)
    (hf : ProductCompensator M P f) (hg : ProductCompensator N P g) :
    ProductCompensator (fun t w => M t w + N t w) P (f+g) := by
  let : MeasurableSpace JointPath := ambient root
  apply (productCompensator_iff_increment (squareMartingale_add hM hN) hP
    (hf.1.add hg.1) (hf.2.1.add hg.2.1)).mpr
  intro s t hst C hC
  have he (w : JointPath) :
      ((M t w+N t w)-(M s w+N s w))*(P t w-P s w) =
        (M t w-M s w)*(P t w-P s w)+(N t w-N s w)*(P t w-P s w) := by ring
  have hI (R : RealProcess) (hR : SquareMartingale R) :
      IntegrableOn (fun w => (R t w-R s w)*(P t w-P s w)) C rootCompleted :=
    (((hR.2.1 t).sub (hR.2.1 s)).integrable_mul ((hP.2.1 t).sub (hP.2.1 s))).integrableOn
  have he' (w : JointPath) :
      (timeDensity f t w - timeDensity f s w) + (timeDensity g t w - timeDensity g s w) =
      (timeDensity f t w + timeDensity g t w) - (timeDensity f s w + timeDensity g s w) := by ring
  simp_rw [he]
  rw [integral_add (hI M hM) (hI N hN),
    (productCompensator_iff_increment hM hP hf.1 hf.2.1).mp hf s t hst C hC,
    (productCompensator_iff_increment hN hP hg.1 hg.2.1).mp hg s t hst C hC]
  have hdt (R : Conf → ℝ) (hR : Measurable R) (hi : Integrable R palmLaw) (r : ℝ≥0) :
      IntegrableOn (timeDensity R r) C rootCompleted := (timeDensity_integrable hR hi r).integrableOn
  have hfd : IntegrableOn (fun w => timeDensity f t w - timeDensity f s w) C rootCompleted :=
    (hdt f hf.1 hf.2.1 t).sub (hdt f hf.1 hf.2.1 s)
  have hgd : IntegrableOn (fun w => timeDensity g t w - timeDensity g s w) C rootCompleted :=
    (hdt g hg.1 hg.2.1 t).sub (hdt g hg.1 hg.2.1 s)
  rw [← integral_add hfd hgd]
  apply integral_congr_ae
  have hpath := timeDensity_add_ae_all hf.1 hg.1 hf.2.1 hg.2.1
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ w ∂rootCompleted, _ from hpath)] with w hw
  change (timeDensity f t w - timeDensity f s w) + (timeDensity g t w - timeDensity g s w) = _
  rw [he', hw t, hw s]

/-- The exact two tag-direction slots expand into their physical, mixed and
relative parts. The occurrence term stays in the frozen Campbell kernel. -/
theorem slotPair_expand (a b : ℂ) (u v : RelDom) (η : Conf) :
    slotPair a b u v η =
      (inner ℝ a b + (-inner ℝ b (commonDer u η))) +
      ((-inner ℝ a (commonDer v η)) + slotPair 0 0 u v η) := by
  simp only [slotPair, dSlot, zero_sub, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_comm (commonDer u η) b]
  ring

open private Ginibre.Dyn.RootedSDE.timeL2_interval from Ginibre.Dyn.RootedSDE

/-- The drift in a pinned generator pair of sign (-b_e) is the negative
physical force integral in direction (e), on an all-time full event. -/
theorem timeDensity_force_projection (a : ℂ) :
    ∀ᵐ w ∂root, ∀ t : ℝ≥0,
      timeDensity (-(forceLp a) : V) t w =
        -(inner ℝ a (RootedSDE.forceTime Y t w)) := by
  let g := fun η => -inner ℝ a (Force2.b η)
  have hg : Measurable g :=
    ((continuous_const.inner continuous_id).measurable.comp LabelOccupation.measurable_b).neg
  have he : (⇑(-(forceLp a) : V)) =ᵐ[palmLaw] g := by
    filter_upwards [Lp.coeFn_neg (forceLp a), (Force2.bDir_memLp a).coeFn_toLp] with η hn hc
    change forceLp a η = Force2.bDir a η at hc
    rw [hn, Pi.neg_apply, hc]
    rfl
  have hroot : RootedSDE.root = root := (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  have hL := T6Final.ginInf_E3.2.2.2.2.2
  rw [hroot] at hL
  filter_upwards [timeDensity_congr_ae_all (Lp.stronglyMeasurable (-(forceLp a) : V)).measurable hg he,
    hL] with w hw hq
  intro t
  rw [hw t]
  have hi := Ginibre.Dyn.RootedSDE.timeL2_interval (continuous_snd.comp w.continuous).measurable hq.1 t
  change (∫ s in (0:ℝ)..(t:ℝ), -(inner ℝ a (Force2.b (Y s.toNNReal w)))) =
    -(inner ℝ a (∫ s in (0:ℝ)..(t:ℝ), Force2.b (Y s.toNNReal w)))
  rw [intervalIntegral.integral_neg]
  exact congrArg Neg.neg ((innerSL ℝ a).intervalIntegral_comp_comm hi)

/-- The physical harmonic-coordinate path identity uses the unmodified
Brownian driver and the same environment martingale family at every time. -/
theorem harmonic_path_identity {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    {a : ℂ} {u : RelDom} (hu : GeneratorPair relativeForm (value u) (-forceLp a)) :
    ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)),
      QCPath u f v ∧
      ∀ᵐ w ∂root, ∀ t : ℝ≥0,
        bProj a t w + m u t w = scalarDisp a t w + v w t - v w 0 := by
  obtain ⟨f,v,hv,hrep⟩ := hm.2.1 u (-forceLp a) hu
  refine ⟨f,v,hv,?_⟩
  filter_upwards [hrep, timeDensity_force_projection a] with w hw hforce
  intro t
  rw [hw t, hforce t]
  simp only [bProj, scalarDisp, RootedSDE.BRoot, inner_sub_right]
  ring

theorem dyadicTime_zero (T : ℝ≥0) (n : ℕ) : dyadicTime T n 0 = 0 := by
  simp [dyadicTime]

theorem dyadicTime_end (T : ℝ≥0) (n : ℕ) : dyadicTime T n (2^n) = T := by
  unfold dyadicTime
  apply mul_div_cancel_right₀
  positivity

/-- The centered cross increment attached to a frozen product compensator. -/
def compensatedIncrement (M N : RealProcess) (g : Conf → ℝ)
    (s t : ℝ≥0) (w : JointPath) : ℝ :=
  (M t w - M s w)*(N t w - N s w) - (timeDensity g t w - timeDensity g s w)

theorem compensatedIncrement_centered {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (h : ProductCompensator M N g) {s t : ℝ≥0} (hst : s ≤ t)
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, compensatedIncrement M N g s t w ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  have hp : IntegrableOn (fun w => (M t w-M s w)*(N t w-N s w)) C rootCompleted :=
    (((hM.2.1 t).sub (hM.2.1 s)).integrable_mul ((hN.2.1 t).sub (hN.2.1 s))).integrableOn
  have ha : IntegrableOn (fun w => timeDensity g t w-timeDensity g s w) C rootCompleted :=
    ((timeDensity_integrable h.1 h.2.1 t).sub (timeDensity_integrable h.1 h.2.1 s)).integrableOn
  unfold compensatedIncrement
  rw [integral_sub hp ha, (productCompensator_iff_increment hM hN h.1 h.2.1).mp h s t hst C hC,
    sub_self]

private theorem compensatedIncrement_measurable {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N) (hg : Measurable g)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pairPast t] (compensatedIncrement M N g s t) := by
  have hm (K : RealProcess) (hK : SquareMartingale K) : Measurable[pairPast t]
      (fun w => K t w-K s w) :=
    (hK.1.1 t).1.sub ((hK.1.1 s).1.mono (history.mono hst) le_rfl)
  have ha : Measurable[pairPast t] (fun w => timeDensity g t w-timeDensity g s w) :=
    (timeDensity_history hg t).sub ((timeDensity_history hg s).mono (history.mono hst) le_rfl)
  exact ((hm M hM).mul (hm N hN)).sub ha

private theorem dyadic_sum_compensated (M N : RealProcess) (g : Conf → ℝ)
    (T : ℝ≥0) (n : ℕ) (w : JointPath) :
    (∑ k ∈ Finset.range (2^n), compensatedIncrement M N g (dyadicTime T n k)
      (dyadicTime T n (k+1)) w) = dyadicCovariation M N T n w - timeDensity g T w := by
  let A (k : ℕ) := timeDensity g (dyadicTime T n k) w
  have h (m : ℕ) : (∑ k ∈ Finset.range m, (A (k+1)-A k)) = A m-A 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [compensatedIncrement, Finset.sum_sub_distrib, dyadicCovariation]
  congr 1
  change ((∑ k ∈ Finset.range (2^n), A (k+1)) - ∑ k ∈ Finset.range (2^n), A k) = _
  rw [← Finset.sum_sub_distrib, h]
  simp [A,dyadicTime_zero,dyadicTime_end,timeDensity]

/-- Square-integrable dyadic errors with vanishing summed second moment
yield the literal covariation limit. This is the finite-(L^2) case of
the general reconstruction problem. -/
theorem covariationRep_of_dyadic_error_L2 {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N) (h : ProductCompensator M N g)
    (hL : ∀ T : ℝ≥0, ∀ n k : ℕ, k < 2^n →
      MemLp (compensatedIncrement M N g (dyadicTime T n k) (dyadicTime T n (k+1))) 2 rootCompleted)
    (hE : ∀ T : ℝ≥0, Tendsto (fun n => ∑ k ∈ Finset.range (2^n),
      ∫ w, (compensatedIncrement M N g (dyadicTime T n k)
        (dyadicTime T n (k+1)) w)^2 ∂rootCompleted) atTop (𝓝 0)) :
    CovariationRep M N g := by
  intro T
  let F (n : ℕ) (w : JointPath) := ∑ k ∈ Finset.range (2^n),
    compensatedIncrement M N g (dyadicTime T n k) (dyadicTime T n (k+1)) w
  have hFL (n : ℕ) : MemLp (F n) 2 rootCompleted :=
    memLp_finsetSum _ fun k hk => hL T n k (Finset.mem_range.mp hk)
  have hF2 (n : ℕ) : (∫ w, (F n w)^2 ∂rootCompleted) = ∑ k ∈ Finset.range (2^n),
      ∫ w, (compensatedIncrement M N g (dyadicTime T n k) (dyadicTime T n (k+1)) w)^2 ∂rootCompleted := by
    apply centered_sum_secondMoment (dyadicTime_mono T n) (hL T n)
    · intro k _
      exact compensatedIncrement_measurable hM hN h.1 (dyadicTime_mono T n (Nat.le_succ k))
    · intro k _ A hA
      exact compensatedIncrement_centered hM hN h (dyadicTime_mono T n (Nat.le_succ k)) hA
  have he : Tendsto (fun n => ∫ w, (F n w)^2 ∂rootCompleted) atTop (𝓝 0) := by
    simpa only [hF2] using hE T
  intro ε hε
  simpa only [F, dyadic_sum_compensated, sub_zero] using inProb_of_secondMoment_zero hFL he ε hε

section ChartTaylor

variable {Espace Fspace : Type*} [NormedAddCommGroup Espace] [NormedSpace ℝ Espace]
  [NormedAddCommGroup Fspace] [NormedSpace ℝ Fspace]

/-- The third-order remainder of a second-order chart expansion along a
single segment. Only the segment and the local third-derivative bound are
used. -/
theorem chart_segment_taylor_bound {F : Espace → Fspace} {x y : Espace} {C : ℝ}
    (hs : ContDiffOn ℝ 3 (fun r : ℝ => F (x+r • (y-x))) (Icc 0 1))
    (hC : ∀ q ∈ Icc (0:ℝ) 1,
      ‖iteratedDerivWithin 3 (fun r : ℝ => F (x+r • (y-x))) (Icc 0 1) q‖ ≤ C*‖y-x‖^3) :
    ‖F y - taylorWithinEval (fun r : ℝ => F (x+r • (y-x))) 2 (Icc 0 1) 0 1‖
      ≤ (C/2)*‖y-x‖^3 := by
  have h := taylor_mean_remainder_bound (n := 2) (show (0:ℝ) ≤ 1 by norm_num) hs
    (show (1:ℝ) ∈ Icc 0 1 by simp) hC
  simpa [Nat.factorial, div_mul_eq_mul_div] using h

omit [NormedSpace ℝ Espace] [NormedSpace ℝ Fspace] in
/-- Aggregating local chart remainders loses one maximum mesh increment
times the sum of squared increments. -/
theorem chart_remainder_sum_le {n : ℕ} {x : ℕ → Espace} {R : ℕ → Fspace} {C δ : ℝ}
    (hC : 0 ≤ C) (hx : ∀ i < n, ‖x (i+1)-x i‖ ≤ δ)
    (hR : ∀ i < n, ‖R i‖ ≤ C*‖x (i+1)-x i‖^3) :
    ‖∑ i ∈ Finset.range n, R i‖ ≤ C*δ * ∑ i ∈ Finset.range n, ‖x (i+1)-x i‖^2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖R i‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hx i (Finset.mem_range.mp hi))
        (sq_nonneg ‖x (i+1)-x i‖)
      exact (hR i (Finset.mem_range.mp hi)).trans (by
        have h' := mul_le_mul_of_nonneg_left h hC
        rw [← mul_assoc] at h'
        convert h' using 1 <;> ring)

end ChartTaylor

/-- A finite-variation contribution to a cross sum is controlled by the
other path's largest increment. -/
theorem finiteVariation_cross_sum_le {A B : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (h : ∀ k < n, |B (k+1)-B k| ≤ δ) :
    |∑ k ∈ Finset.range n, (A (k+1)-A k)*(B (k+1)-B k)| ≤
      δ*∑ k ∈ Finset.range n, |A (k+1)-A k| := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, |(A (k+1)-A k)*(B (k+1)-B k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (h k (Finset.mem_range.mp hk)) (abs_nonneg _)

/-- Algebraic transfer of the relative and Brownian product identities to
the sum defining the harmonic martingale. -/
theorem harmonic_mixed_compensator {m : RelDom → RealProcess} {a : ℂ} {u j : RelDom}
    (hm : EnvMartsQC m)
    (hE : ProductCompensator (m u) (m j) (slotPair 0 0 u j))
    (hB : ProductCompensator (bProj a) (m j) (fun η => -inner ℝ a (commonDer j η))) :
    ProductCompensator (fun t w => bProj a t w + m u t w) (m j) (slotPair a 0 u j) := by
  have h := productCompensator_add_left (bProj_squareMartingale a) (hm.1 u) (hm.1 j) hB hE
  apply productCompensator_congr_density (squareMartingale_add (bProj_squareMartingale a) (hm.1 u))
    (hm.1 j) h (slotPair_measurable a 0 u j)
  exact Eventually.of_forall fun η => by
    rw [slotPair_expand]
    simp only [Pi.add_apply, inner_zero_left, inner_zero_right, neg_zero, add_zero, zero_add]

theorem harmonic_square_compensator {m : RelDom → RealProcess} {a : ℂ} {u : RelDom}
    (hm : EnvMartsQC m)
    (hE : ProductCompensator (m u) (m u) (slotPair 0 0 u u))
    (hB : ProductCompensator (bProj a) (m u) (fun η => -inner ℝ a (commonDer u η))) :
    ProductCompensator (fun t w => bProj a t w + m u t w)
      (fun t w => bProj a t w + m u t w) (slotPair a a u u) := by
  have hb := bProj_squareMartingale a
  have hu := hm.1 u
  have hS := squareMartingale_add hb hu
  have hl := productCompensator_add_left hb hu hb (ginInf_physicalBrownianBracket.2 a a)
    (productCompensator_comm hB)
  have hr := productCompensator_add_left hb hu hu hB hE
  have h := productCompensator_comm
    (productCompensator_add_left hb hu hS (productCompensator_comm hl) (productCompensator_comm hr))
  apply productCompensator_congr_density hS hS h (slotPair_measurable a a u u)
  exact Eventually.of_forall fun η => by rw [slotPair_expand]; rfl

private theorem assemble_H1 (hp : P7) (hM : MixedBracket) (hR : BracketRealization) : H1 := by
  obtain ⟨m,hm,hE,hB⟩ := hM
  refine ⟨m,hm,?_⟩
  intro a ha
  obtain ⟨u,⟨hmean,hgen,hcell⟩,_⟩ := hp a ha
  obtain ⟨f,v,hv,hpath⟩ := harmonic_path_identity hm hgen
  let Q : RealProcess := fun t w => bProj a t w + m u t w
  have hQ : SquareMartingale Q := squareMartingale_add (bProj_squareMartingale a) (hm.1 u)
  have hQQ : ProductCompensator Q Q (slotPair a a u u) :=
    harmonic_square_compensator hm (hE u u) (hB a u)
  refine ⟨u,f,v,Q,hmean,hgen,hcell,hv,hQ,
    hpath.mono (fun w hw t => ⟨hw t,rfl⟩),hQQ,hR _ _ _ hQ hQ hQQ,?_,?_⟩
  · rw [integral_slotPair_self, hcell u, sub_self]
    simp
  · intro j
    have hj := harmonic_mixed_compensator hm (hE u j) (hB a j)
    exact ⟨hj,hR _ _ _ hQ (hm.1 j) hj,integral_mixed_zero_of_generator hgen j⟩

/-- Re-centering a square-integrable approximation of an integrable
martingale difference costs at most twice its (L^1) error. The centered
approximation retains the original (L^2) bound. -/
theorem recenter_increment_bounds {s t : ℝ≥0} (hst : s ≤ t)
    {D F : JointPath → ℝ} (hD : Integrable D rootCompleted)
    (hZ : ∀ C : Set JointPath, MeasurableSet[pairPast s] C →
      (∫ w in C, D w ∂rootCompleted) = 0)
    (hF : MemLp F 2 rootCompleted) (hm : Measurable[pairPast t] F) :
    ∃ R : JointPath → ℝ,
      MemLp R 2 rootCompleted ∧ Measurable[pairPast t] R ∧
      (∀ C : Set JointPath, MeasurableSet[pairPast s] C →
        (∫ w in C, R w ∂rootCompleted) = 0) ∧
      (∫ w, (R w)^2 ∂rootCompleted) ≤ ∫ w, (F w)^2 ∂rootCompleted ∧
      (∫ w, |D w - R w| ∂rootCompleted) ≤ 2 * ∫ w, |D w - F w| ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  let P := rootCompleted[F | pairPast s]
  let R := F-P
  have hP : MemLp P 2 rootCompleted := hF.condExp one_le_two
  have hmP : Measurable[pairPast s] P := stronglyMeasurable_condExp.measurable
  have hRL : MemLp R 2 rootCompleted := hF.sub hP
  have hRm : Measurable[pairPast t] R := hm.sub (hmP.mono (history.mono hst) le_rfl)
  have hRZ (C : Set JointPath) (hC : MeasurableSet[pairPast s] C) :
      (∫ w in C, R w ∂rootCompleted) = 0 := by
    change (∫ w in C, F w-P w ∂rootCompleted) = _
    have hI : IntegrableOn P C rootCompleted := integrable_condExp.integrableOn
    rw [integral_sub (hF.integrable one_le_two).integrableOn hI]
    exact sub_eq_zero.mpr (setIntegral_condExp (history.le s) (hF.integrable one_le_two) hC).symm
  refine ⟨R,hRL,hRm,hRZ,?_,?_⟩
  · have hcross := past_mul_centered hmP hP hRL hRZ
    have he (w : JointPath) : (F w)^2 = ((R w)^2 + (P w)^2) + 2*(P w*R w) := by
      dsimp [R]
      ring
    have hI :
        (∫ w, (F w)^2 ∂rootCompleted) =
        ((∫ w, (R w)^2 ∂rootCompleted) + ∫ w, (P w)^2 ∂rootCompleted) +
          2 * ∫ w, P w*R w ∂rootCompleted := by
      simp_rw [he]
      exact (integral_add (hRL.integrable_sq.add hP.integrable_sq)
        ((hP.integrable_mul hRL).const_mul 2)).trans
        (congrArg₂ (· + ·) (integral_add hRL.integrable_sq hP.integrable_sq) (integral_const_mul 2 _))
    rw [hI, hcross, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · have hCD : rootCompleted[D | pairPast s] =ᵐ[rootCompleted] 0 := by
      apply EventuallyEq.symm
      refine ae_eq_condExp_of_forall_setIntegral_eq (history.le s) hD
        (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
        stronglyMeasurable_zero.aestronglyMeasurable
      intro C hC _
      change (∫ w in C, (0:ℝ) ∂rootCompleted) = _
      rw [integral_zero, hZ C hC]
    have hPF : rootCompleted[F-D | pairPast s] =ᵐ[rootCompleted] P := by
      filter_upwards [condExp_sub (hF.integrable one_le_two) hD (pairPast s),hCD] with w h₁ h₂
      rw [h₁, Pi.sub_apply, h₂, Pi.zero_apply, sub_zero]
    have hbound : (∫ w, |P w| ∂rootCompleted) ≤ ∫ w, |D w-F w| ∂rootCompleted := by
      have hnorm : (fun w => ‖rootCompleted[F-D | pairPast s] w‖) =ᵐ[rootCompleted]
          fun w => |P w| :=
        hPF.mono fun w hw => by simp only [hw, Real.norm_eq_abs]
      rw [← integral_congr_ae hnorm]
      calc
        _ ≤ ∫ w, ‖(F-D) w‖ ∂rootCompleted :=
          integral_norm_condExp_le (m := pairPast s) (F-D)
        _ = _ := by simp only [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
    calc
      _ ≤ ∫ w, |D w-F w| + |P w| ∂rootCompleted := by
        refine integral_mono ((hD.sub (hRL.integrable one_le_two)).abs)
          (((hD.sub (hF.integrable one_le_two)).abs).add integrable_condExp.abs) ?_
        intro w
        change |D w - (F w - P w)| ≤ |D w-F w| + |P w|
        rw [show D w - (F w-P w) = (D w-F w)+P w by ring]
        exact abs_add_le _ _
      _ = (∫ w, |D w-F w| ∂rootCompleted) + ∫ w, |P w| ∂rootCompleted :=
        integral_add (hD.sub (hF.integrable one_le_two)).abs integrable_condExp.abs
      _ ≤ _ := by linarith

/-- At all real times the signed occupation integral has a continuous path
on one full rooted event. -/
theorem timeDensity_continuous_ae {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) :
    ∀ᵐ w ∂root, Continuous (fun t => timeDensity g t w) :=
  Ginibre.Dirichlet.GeneratorMartingale.ae_continuous_drift
    RelativeDynkin.measurable_time_Y DiscreteCorrector.measurePreserving_Y hg hi

/-- A single full event bounds the total variation of the occupation
integral on every finite monotone real-time partition. -/
theorem timeDensity_variation_ae {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) :
    ∀ᵐ w ∂root, ∀ (q : ℕ → ℝ≥0), Monotone q → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, |timeDensity g (q (k+1)) w - timeDensity g (q k) w|) ≤
        timeDensity (fun η => |g η|) (q n) w := by
  filter_upwards [timeDensity_intervalIntegrable hg hi,
    timeDensity_intervalIntegrable hg.abs hi.abs] with w hw ha
  intro q hq n
  have hstep (s t : ℝ≥0) (hst : s ≤ t) :
      |timeDensity g t w-timeDensity g s w| ≤
        timeDensity (fun η => |g η|) t w-timeDensity (fun η => |g η|) s w := by
    let f (r : ℝ) := g (Y r.toNNReal w)
    have hft : IntervalIntegrable f volume s t := (hw s).symm.trans (hw t)
    have hat : IntervalIntegrable (fun r => |f r|) volume s t := (ha s).symm.trans (ha t)
    change |(∫ r in (0:ℝ)..(t:ℝ), f r) - ∫ r in (0:ℝ)..(s:ℝ), f r| ≤
      (∫ r in (0:ℝ)..(t:ℝ), |f r|) - ∫ r in (0:ℝ)..(s:ℝ), |f r|
    rw [← intervalIntegral.integral_add_adjacent_intervals (hw s) hft, add_sub_cancel_left,
      ← intervalIntegral.integral_add_adjacent_intervals (ha s) hat, add_sub_cancel_left]
    have ht : (s:ℝ) ≤ (t:ℝ) := hst
    simpa only [intervalIntegral.integral_of_le ht, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (s:ℝ) (t:ℝ))) f)
  have hnonneg (t : ℝ≥0) : 0 ≤ timeDensity (fun η => |g η|) t w := by
    change 0 ≤ ∫ r in (0:ℝ)..(t:ℝ), |g (Y r.toNNReal w)|
    exact intervalIntegral.integral_nonneg t.2 fun _ _ => abs_nonneg _
  induction n with
  | zero => simpa using hnonneg (q 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := hstep (q n) (q (n+1)) (hq (Nat.le_succ n))
    linarith

theorem integral_timeDensity {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) (t : ℝ≥0) :
    (∫ w, timeDensity g t w ∂rootCompleted) = (t:ℝ)*∫ η, g η ∂palmLaw := by
  let : MeasurableSpace JointPath := ambient root
  let ν := volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let f (s : ℝ) (w : JointPath) := g (Y s.toNNReal w)
  have hp : Integrable (uncurry f) (ν.prod rootCompleted) :=
    Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod
      RelativeDynkin.measurable_time_Y_completed measurePreserving_Y_completed hg hi 0 t
  have hmass : ν.real univ = (t:ℝ) := by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.toReal_ofReal t.2
  have hE (r : ℝ) : (∫ w, f r w ∂rootCompleted) = ∫ η, g η ∂palmLaw := by
    change (∫ w, g (Y r.toNNReal w) ∂rootCompleted) = _
    rw [← integral_map (measurePreserving_Y_completed r.toNNReal).measurable.aemeasurable
      hg.aestronglyMeasurable, (measurePreserving_Y_completed r.toNNReal).map_eq]
  have htime (w : JointPath) : timeDensity g t w = ∫ r, f r w ∂ν :=
    intervalIntegral.integral_of_le (f := fun r => f r w) t.2
  simp_rw [htime]
  rw [← integral_integral_swap hp]
  simp only [hE, integral_const, hmass, smul_eq_mul]

/-- The time-density map is (L^1)-Lipschitz with constant equal to elapsed
time. This keeps compensator limits on the pinned rooted law. -/
theorem integral_abs_timeDensity_le {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) (t : ℝ≥0) :
    (∫ w, |timeDensity g t w| ∂rootCompleted) ≤ (t:ℝ)*∫ η, |g η| ∂palmLaw := by
  let : MeasurableSpace JointPath := ambient root
  rw [← integral_timeDensity hg.abs hi.abs]
  apply integral_mono (timeDensity_integrable hg hi t).abs (timeDensity_integrable hg.abs hi.abs t)
  intro w
  have hd (f : Conf → ℝ) : timeDensity f t w =
      ∫ r in Ioc (0:ℝ) (t:ℝ), f (Y r.toNNReal w) :=
    intervalIntegral.integral_of_le (f := fun r => f (Y r.toNNReal w)) t.2
  change |timeDensity g t w| ≤ timeDensity (fun η => |g η|) t w
  rw [hd g, hd (fun η => |g η|)]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) (t:ℝ)))
      (fun r => g (Y r.toNNReal w))

/-- Open acceptance target for the local calculation on the dense compact
factorial core, in the same rooted pair history as the frozen endpoint. -/
def CompactCoreCompensators : Prop :=
  ∃ m : RelDom → RealProcess, EnvMartsQC m ∧
    (∀ j k : RelDom, j ∈ Palm.compactFactorialVectors → k ∈ Palm.compactFactorialVectors →
      ProductCompensator (m j) (m k) (slotPair 0 0 j k)) ∧
    ∀ (e : ℂ) (j : RelDom), j ∈ Palm.compactFactorialVectors →
      ProductCompensator (bProj e) (m j) (fun η => -inner ℝ e (commonDer j η))

/-- The exact remaining hypotheses-free obligations for literal H1. -/
def H1Remaining : Prop := MixedBracket ∧ BracketRealization ∧ P7

private theorem dyadic_mesh_tendsto_zero (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (T:ℝ)/((2^n:ℕ):ℝ)) atTop (𝓝 0) := by
  have h := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).tendsto_atTop_zero).const_mul (T:ℝ)
  convert h using 1
  · funext n
    simp [div_eq_mul_inv]
  · simp

/-- Every continuous real path has uniformly small increments on the actual
dyadic mesh at a fixed real horizon. -/
theorem continuous_dyadic_increments_small {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < 2^n,
      |f (dyadicTime T n (k+1))-f (dyadicTime T n k)| < ε := by
  obtain ⟨δ,hδ,hU⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ≥0) T) hf.continuousOn) ε hε
  filter_upwards [(dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  intro k hk
  have hq := dyadicTime_mono T n
  have hstep : dyadicTime T n k ≤ dyadicTime T n (k+1) := hq (Nat.le_succ k)
  have hle : dyadicTime T n (k+1) ≤ T :=
    (hq (Nat.succ_le_of_lt hk)).trans_eq (dyadicTime_end T n)
  have hdist : dist (dyadicTime T n (k+1)) (dyadicTime T n k) < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show
      (dyadicTime T n k:ℝ) ≤ (dyadicTime T n (k+1):ℝ) from hstep)), dyadicTime_step]
    exact hn
  exact hU _ ⟨zero_le,hle⟩ _ ⟨zero_le,hstep.trans hle⟩ hdist

/-- The large-increment tail of the signed compensator disappears in
(L^1) on dyadic meshes, using only its frozen Palm (L^1) premise. -/
theorem timeDensity_dyadic_tail_zero {g : Conf → ℝ} (hg : Measurable g)
    (hi : Integrable g palmLaw) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ∫ w, ∑ k ∈ Finset.range (2^n),
        let d := timeDensity g (dyadicTime T n (k+1)) w-timeDensity g (dyadicTime T n k) w
        if ε < |d| then |d| else 0 ∂rootCompleted) atTop (𝓝 0) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  let D (n k : ℕ) (w : JointPath) :=
    timeDensity g (dyadicTime T n (k+1)) w-timeDensity g (dyadicTime T n k) w
  let G (n : ℕ) (w : JointPath) :=
    ∑ k ∈ Finset.range (2^n), if ε < |D n k w| then |D n k w| else 0
  have hm (n : ℕ) : Measurable (G n) := by
    apply Finset.measurable_sum
    intro k _
    have ht (q : ℝ≥0) : Measurable (timeDensity g q) :=
      (timeDensity_history hg q).mono (history.le q) le_rfl
    have hD : Measurable (fun w => |D n k w|) := ((ht _).sub (ht _)).abs
    exact hD.ite (measurableSet_lt measurable_const hD) measurable_const
  have hbd (n : ℕ) : ∀ᵐ w ∂rootCompleted, ‖G n w‖ ≤ timeDensity (fun η => |g η|) T w := by
    filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from timeDensity_variation_ae hg hi] with w hw
    have hG : 0 ≤ G n w := Finset.sum_nonneg fun _ _ => by split <;> positivity
    rw [Real.norm_of_nonneg hG]
    calc
      _ ≤ ∑ k ∈ Finset.range (2^n), |D n k w| := by
        apply Finset.sum_le_sum
        intro k _
        split <;> simp
      _ ≤ _ := by simpa only [D,dyadicTime_end] using hw (dyadicTime T n) (dyadicTime_mono T n) (2^n)
  have hlim : ∀ᵐ w ∂rootCompleted, Tendsto (fun n => G n w) atTop (𝓝 ((0:JointPath→ℝ) w)) := by
    filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from timeDensity_continuous_ae hg hi] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [continuous_dyadic_increments_small hw T hε] with n hn
    change 0 = G n w
    unfold G
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k hk
    have H : ¬ ε < |D n k w| := not_lt_of_ge (hn k (Finset.mem_range.mp hk)).le
    simp [H]
  simpa only [G,D,Pi.zero_apply, integral_zero] using
    tendsto_integral_of_dominated_convergence (timeDensity (fun η => |g η|) T)
      (fun n => (hm n).aestronglyMeasurable) (timeDensity_integrable hg.abs hi.abs T) hbd hlim

end Ginibre.Fluct.RootedMixedBracket
