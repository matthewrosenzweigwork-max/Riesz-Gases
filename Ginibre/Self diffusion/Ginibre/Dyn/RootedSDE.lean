import Ginibre.Dyn.LabelChartMartingale
import Ginibre.Dirichlet.CharacteristicBrownian
import Ginibre.Dyn.PhysicalEndpointVariance
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The laboratory and rooted SDE on the pinned path laws, from the global chart
martingales. The moment bridge uses the physical force in the rooted variance. -/

set_option autoImplicit false

noncomputable section

namespace Ginibre.Dyn.RootedSDE

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet
open DiffusionUniqueness (Path ev past)
open FiltrationTransportGeneric (ambient completeAt history_eval)
open CharacteristicBrownian (coord gaussianProduct)
open GinibrePalm (palmLaw)
open TaggedCore (Lab)
open UnmarkedCore (mu)
open GinConfKernel (P)
open LabelOccupation (ConfigPath equilibrium labelX labelY TimeL2)

abbrev JointPath := Path Lab

abbrev root := RootLaw.countedWindow (Metric.ball (0 : ℂ) 1)

def forceTime {Ω : Type*} (Y : ℝ≥0 → Ω → Conf) (t : ℝ≥0) (w : Ω) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ), Force2.b (Y r.toNNReal w)

abbrev BLabel := LabelChartMartingale.labelDriver

def X (t : ℝ≥0) (w : JointPath) : ℂ := (w t).1
def Y (t : ℝ≥0) (w : JointPath) : Conf := (w t).2

def BRoot (t : ℝ≥0) (w : JointPath) : ℂ := X t w - X 0 w - forceTime Y t w

def BrownianFamily {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (history : ℝ≥0 → MeasurableSpace Ω) (B : ι → ℝ≥0 → Ω → ℂ) : Prop :=
  (∀ i t, Measurable (B i t) ∧ Measurable[completeAt m (history t)] (B i t)) ∧
  (∀ᵐ w ∂m, ∀ i, B i 0 w = 0 ∧ Continuous (fun t => B i t w)) ∧
  ∀ (A : Finset ι) (s t : ℝ≥0), s ≤ t →
    ∀ (C : Set Ω), MeasurableSet[history s] C →
      (m.restrict C).map (fun w (j : ↥A × Fin 2) =>
        coord j.2 (B j.1.val t w - B j.1.val s w)) =
        m C • gaussianProduct (t - s)

def PhysicalEq {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (Y : ℝ≥0 → Ω → Conf)
    (B : ℝ≥0 → Ω → ℂ) (w : Ω) : Prop :=
  ∀ t, X t w - X 0 w = B t w + forceTime Y t w

/-- The laboratory mixture, a single full set of laboratory rows, and the rooted law. -/
def E3 : Prop :=
  (∀ i t, Measurable[completeAt equilibrium (past t)] (labelX i t)) ∧
  BrownianFamily equilibrium past BLabel ∧
  (∀ᵐ w ∂equilibrium, ∀ i,
    TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w) ∧
  (∀ᵐ ξ ∂mu, (∀ i t, Measurable[completeAt (P ξ) (past t)] (labelX i t)) ∧
    BrownianFamily (P ξ) past BLabel ∧
    ∀ᵐ w ∂ (P ξ), ∀ i,
      TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w) ∧
  BrownianFamily root past (fun (_ : Unit) => BRoot) ∧
  (∀ᵐ w ∂root, TimeL2 Y w ∧ PhysicalEq X Y BRoot w)

private theorem root_eq : root = RootLaw.rootLaw :=
  RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one |>.1

private theorem inner_coords (a z : ℂ) :
    inner ℝ a z = a.re * z.re + a.im * z.im := by
  simp [Complex.inner, Complex.mul_re, mul_comm]

private theorem coord_sq (e : ℂ) : e.re ^ 2 + e.im ^ 2 = ‖e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  ring

section Gaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {h : ℝ≥0 → MeasurableSpace Ω} {B : ι → ℝ≥0 → Ω → ℂ}

/-- A unit-direction projection of any member of the Brownian family has law N(0,T). -/
theorem map_inner_gaussian (hB : BrownianFamily m h B) (i : ι) (T : ℝ≥0)
    (e : ℂ) (he : ‖e‖ = 1) :
    m.map (fun w => inner ℝ e (B i T w)) = gaussianReal 0 T := by
  classical
  let A : Finset ι := {i}
  let j₀ : A := ⟨i, by simp [A]⟩
  have hj (j : A) : j = j₀ := Subtype.ext (Finset.mem_singleton.mp j.property)
  let _ : Unique A := ⟨⟨j₀⟩, hj⟩
  let U (w : Ω) (j : A × Fin 2) := coord j.2 (B i T w)
  have hU : Measurable U := measurable_pi_iff.mpr fun j =>
    (CharacteristicBrownian.measurable_coord j.2).comp (hB.1 i T).1
  have hmap : (m.restrict univ).map U = m univ • gaussianProduct T := by
    have hl := hB.2.2 A 0 T zero_le univ MeasurableSet.univ
    simp only [tsub_zero] at hl
    rw [← hl]
    apply Measure.map_congr
    rw [Measure.restrict_univ]
    filter_upwards [hB.2.1] with w hw
    funext j
    rw [hj j.1]
    change coord j.2 (B i T w) = coord j.2 (B i T w - B i 0 w)
    rw [(hw i).1, sub_zero]
  have hm : Measurable (fun w => inner ℝ e (B i T w)) :=
    (continuous_const.inner continuous_id).measurable.comp (hB.1 i T).1
  let _ : IsFiniteMeasure (m.map (fun w => inner ℝ e (B i T w))) :=
    m.isFiniteMeasure_map _
  apply Measure.ext_of_charFun
  funext r
  let θ (j : A × Fin 2) := r * coord j.2 e
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hs (w : Ω) :
      CharacteristicBrownian.frequency θ (U w) = r * inner ℝ e (B i T w) := by
    rw [CharacteristicBrownian.frequency, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.sum_univ_two, inner_coords]
    simp [θ, U, coord, h10]
    ring
  have hv : CharacteristicBrownian.halfSq θ = r ^ 2 / 2 := by
    rw [CharacteristicBrownian.halfSq, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.sum_univ_two]
    simp [θ, coord, h10]
    rw [show (r * e.re)^2 + (r * e.im)^2 = r^2 * (e.re^2 + e.im^2) by ring,
      coord_sq, he]
    ring
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable
    (by fun_prop)]
  have hf := CharacteristicBrownian.characteristic_of_restricted_gaussian hU hmap θ
  simp only [Measure.restrict_univ, measureReal_def, measure_univ, ENNReal.toReal_one,
    Complex.ofReal_one, one_mul, hv] at hf
  simp only [CharacteristicBrownian.phase, hs, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat] at hf
  refine hf.trans ?_
  congr 1
  push_cast
  ring

private theorem gaussian_pow_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp : 0 ∈ interior
    (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 v))) n

private theorem gaussian_second (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (measurable_id' : Measurable (fun x : ℝ => x)).aemeasurable] at hv
  simpa using hv

private theorem gaussian_fourth (v : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ)^2 := by
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 v)) 0 :=
      (iteratedDeriv_mgf_zero (by simp) 4).symm
    _ = _ := ?_
  rw [mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  let a := (v : ℝ)
  let g (x : ℝ) := Real.exp (a * x ^ 2 / 2)
  have hg (x : ℝ) : HasDerivAt g (a * x * g x) x := by
    have hd := ((((hasDerivAt_id x).pow 2).const_mul a).div_const 2).exp
    change HasDerivAt g _ x at hd
    convert hd using 1
    simp only [g, id_eq, Pi.pow_apply, Nat.reduceSub]
    ring
  have h₁ : deriv g = fun x => a * x * g x := funext fun x => (hg x).deriv
  have h₂ : (deriv fun x => a * x * g x) = fun x => (a + a^2 * x^2) * g x := by
    funext x
    have hd := ((hasDerivAt_id x).const_mul a).mul (hg x)
    change HasDerivAt (fun y => a * y * g y) _ x at hd
    exact hd.deriv.trans (by simp only [id_eq]; ring)
  have h₃ : (deriv fun x => (a + a^2 * x^2) * g x) =
      fun x => (3 * a^2 * x + a^3 * x^3) * g x := by
    funext x
    have hd := ((((hasDerivAt_id x).pow 2).const_mul (a^2)).const_add a).mul (hg x)
    change HasDerivAt (fun y => (a + a^2 * y^2) * g y) _ x at hd
    exact hd.deriv.trans (by simp only [id_eq, Pi.pow_apply, Nat.reduceSub]; ring)
  have h₄ : (deriv fun x => (3 * a^2 * x + a^3 * x^3) * g x) 0 = 3 * a^2 := by
    have hd := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * a^2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (a^3))).mul (hg 0))
    change HasDerivAt (fun y => (3 * a^2 * y + a^3 * y^3) * g y) _ 0 at hd
    exact hd.deriv.trans (by simp [g])
  change iteratedDeriv 4 g 0 = 3 * a^2
  rw [iteratedDeriv_succ (n := 3), iteratedDeriv_succ (n := 2),
    iteratedDeriv_succ (n := 1), iteratedDeriv_one, h₁, h₂, h₃]
  exact h₄

/-- The integrable second and fourth moments consumed by the endpoint variance. -/
theorem inner_gaussian_moments (hB : BrownianFamily m h B) (i : ι) (T : ℝ≥0)
    (e : ℂ) (he : ‖e‖ = 1) :
    Integrable (fun w => (inner ℝ e (B i T w)) ^ 2) m ∧
    (∫ w, (inner ℝ e (B i T w)) ^ 2 ∂m) = (T : ℝ) ∧
    Integrable (fun w => (inner ℝ e (B i T w)) ^ 4) m ∧
    (∫ w, (inner ℝ e (B i T w)) ^ 4 ∂m) = 3 * (T : ℝ)^2 := by
  have hm : Measurable (fun w => inner ℝ e (B i T w)) :=
    (continuous_const.inner continuous_id).measurable.comp (hB.1 i T).1
  have hp := map_inner_gaussian hB i T e he
  have hi (n : ℕ) : Integrable (fun w => (inner ℝ e (B i T w)) ^ n) m := by
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^n)
      (m.map (fun w => inner ℝ e (B i T w)))) hm.aemeasurable).mp
    rw [hp]
    exact gaussian_pow_integrable T n
  have heq (n : ℕ) : (∫ w, (inner ℝ e (B i T w)) ^ n ∂m) =
      ∫ x, x^n ∂gaussianReal 0 T := by
    rw [← hp, integral_map hm.aemeasurable (by fun_prop)]
  exact ⟨hi 2, (heq 2).trans (gaussian_second T), hi 4, (heq 4).trans (gaussian_fourth T)⟩

end Gaussian

theorem rootedDriverMoments_of_E3 (h : E3) : PhysicalEndpointVariance.RootedDriverMoments := by
  intro e he T
  have hprob : IsProbabilityMeasure root := by rw [root_eq]; infer_instance
  have hm := inner_gaussian_moments h.2.2.2.2.1 () T e he
  rw [root_eq] at hm
  have ha (n : ℕ) : (fun w => (PhysicalEndpointVariance.driver e T w) ^ n) =ᵐ[RootLaw.rootLaw]
      fun w => (inner ℝ e (BRoot T w)) ^ n :=
    (PhysicalEndpointVariance.ae_driver_eq_physical e T).fun_comp (fun x => x^n)
  exact ⟨hm.1.congr (ha 2).symm, (integral_congr_ae (ha 2)).trans hm.2.1,
    hm.2.2.1.congr (ha 4).symm, (integral_congr_ae (ha 4)).trans hm.2.2.2⟩


section Laboratory

open LabelChartMartingale (completedEquilibrium history compensatedExp varianceRate)

def E3ChartBundle : Prop :=
  letI : MeasurableSpace ConfigPath := ambient equilibrium
  (∀ i, Adapted history (labelX i) ∧ (∀ w, Continuous (fun t => labelX i t w)) ∧
    IsProgressive history (fun t w => Force2.b (labelY i t w))) ∧
  (∀ᵐ w ∂completedEquilibrium, ∀ (i : ℕ) (T : ℝ≥0),
    IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume 0 T) ∧
  ∀ (n : ℕ) (a : Fin n ↪ ℕ) (θ : Fin n → ℂ),
    ∃ stop : ℕ → ConfigPath → ℝ≥0,
      (∀ k, IsStoppingTime history (fun w => ↑(stop k w))) ∧
      (∀ T : ℝ≥0, ∀ᵐ w ∂completedEquilibrium, ∀ᶠ k in atTop, T ≤ stop k w) ∧
      ∀ k, Martingale (fun t w => compensatedExp a θ (min t (stop k w)) w)
        history completedEquilibrium

private theorem rawPast_mono {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {s t : ℝ≥0} (hst : s ≤ t) : past (X := Z) s ≤ past t :=
  iSup_le fun u : Iic s => (history_eval ev (u.property.trans hst)).comap_le

private def rawHistory {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Path Z)) where
  seq := past
  mono' := fun _ _ h => rawPast_mono h
  le' := fun t => iSup_le fun u : Iic t => (ContinuousMap.measurable_eval u.val).comap_le

private theorem completePast_mono {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (m : Measure (Path Z)) {s t : ℝ≥0} (hst : s ≤ t) :
    completeAt m (past s) ≤ completeAt m (past t) := by
  rintro E ⟨D,hD,he⟩
  exact ⟨D, rawPast_mono hst D hD, he⟩

private theorem measurable_forceTime {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → Conf}
    (hY : Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2)) (t : ℝ≥0) :
    Measurable (forceTime Y t) := by
  change Measurable (fun w => ∫ r in (0 : ℝ)..(t : ℝ), Force2.b (Y r.toNNReal w))
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
  have hm : Measurable (fun p : Ω × ℝ => Force2.b (Y p.2.toNNReal p.1)) :=
    LabelOccupation.measurable_b.comp
      (hY.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (t : ℝ)))).measurable

private theorem continuous_forceTime {Ω : Type*} {Y : ℝ≥0 → Ω → Conf} {w : Ω}
    (hI : ∀ T : ℝ≥0,
      IntervalIntegrable (fun r => Force2.b (Y r.toNNReal w)) volume 0 T) :
    Continuous (fun t => forceTime Y t w) := by
  rw [continuous_iff_continuousAt]
  intro t
  let u : ℝ≥0 := t+1
  have ht : (t : ℝ) < u := by simp [u]
  have hw := intervalIntegral.continuousOn_primitive_interval' (hI u) left_mem_uIcc
  rw [uIcc_of_le (show (0 : ℝ) ≤ (u : ℝ) from u.2)] at hw
  have hv : Tendsto (fun x : ℝ≥0 => (x : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hv, (hv.eventually (gt_mem_nhds ht)).mono
    (fun x hx => show (x : ℝ) ∈ Icc 0 (u : ℝ) from ⟨x.2,(mem_Iio.mp hx).le⟩)⟩
  exact (hw _ ⟨t.2, ht.le⟩).tendsto.comp hwithin

private theorem measurable_BLabel (i : ℕ) (t : ℝ≥0) : Measurable (BLabel i t) := by
  have hx (r : ℝ≥0) : Measurable (labelX i r) :=
    (LabelOccupation.measurable_labelX i).comp (measurable_const.prodMk measurable_id)
  exact ((hx t).sub (hx 0)).sub (measurable_forceTime (LabelOccupation.measurable_labelY i) t)

private theorem BLabel_past {m : Measure ConfigPath} (i : ℕ) (t : ℝ≥0)
    (hx : ∀ r, Measurable[completeAt m (past r)] (labelX i r))
    (hf : Measurable[completeAt m (past t)] (forceTime (labelY i) t)) :
    Measurable[completeAt m (past t)] (BLabel i t) :=
  ((hx t).sub ((hx 0).mono (completePast_mono m zero_le) le_rfl)).sub hf

private theorem ae_BLabel_continuous (h : E3ChartBundle) :
    ∀ᵐ w ∂equilibrium, ∀ i, BLabel i 0 w = 0 ∧ Continuous (fun t => BLabel i t w) := by
  filter_upwards [show ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
    IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume 0 T from h.2.1]
    with w hw i
  refine ⟨by simp [LabelChartMartingale.labelDriver, LabelOccupation.forceTime], ?_⟩
  exact ((LabelOccupation.continuous_labelX i w).sub continuous_const).sub
    (continuous_forceTime (hw i))

private theorem compensated_martingale (h : E3ChartBundle) {n : ℕ}
    (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    Martingale (compensatedExp a θ) history completedEquilibrium := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let _ : IsFiniteMeasure completedEquilibrium := ⟨measure_lt_top equilibrium univ⟩
  obtain ⟨stop, _, hexh, hm⟩ := h.2.2 n a θ
  apply CharacteristicBrownian.martingale_of_bounded_ae_limit
    (P := completedEquilibrium) (F := history) (Z := compensatedExp a θ)
    (U := fun k t w => compensatedExp a θ (min t (stop k w)) w) hm
  · exact fun t => (LabelChartMartingale.compensatedExp_adapted a θ t).stronglyMeasurable
  · intro t
    filter_upwards [hexh t] with w hw
    apply tendsto_const_nhds.congr'
    exact hw.mono fun k hk => by
      change compensatedExp a θ t w = compensatedExp a θ (min t (stop k w)) w
      rw [min_eq_left hk]
  · intro t
    refine ⟨Real.exp ((t : ℝ) * varianceRate θ / 2), .of_forall fun w k => ?_⟩
    rw [LabelChartMartingale.norm_compensatedExp]
    apply Real.exp_le_exp.mpr
    have hv : 0 ≤ varianceRate θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (min_le_left _ _)) hv) (by norm_num)

private theorem array_martingale (h : E3ChartBundle) (A : Finset ℕ) (v : (A × Fin 2) → ℝ) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    Martingale (CharacteristicBrownian.exponential
      (CharacteristicBrownian.array BLabel A) v) history completedEquilibrium := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let e := A.equivFin.symm
  let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  let θ : Fin A.card → ℂ := fun j => ⟨v (e j, 0), v (e j, 1)⟩
  have he (t : ℝ≥0) (w : ConfigPath) :
      compensatedExp a θ t w =
      CharacteristicBrownian.exponential (CharacteristicBrownian.array BLabel A) v t w := by
    have hp : LabelChartMartingale.phase θ (fun j => BLabel (a j) t w) =
        CharacteristicBrownian.frequency v (CharacteristicBrownian.array BLabel A t w) := by
      unfold LabelChartMartingale.phase CharacteristicBrownian.frequency
      rw [Fintype.sum_prod_type, ← e.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two, inner_coords]
      simp [θ, a, CharacteristicBrownian.array, coord]
    have hv : varianceRate θ / 2 = CharacteristicBrownian.halfSq v := by
      unfold varianceRate CharacteristicBrownian.halfSq
      congr 1
      rw [Fintype.sum_prod_type, ← e.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two, ← coord_sq]
    rw [compensatedExp, CharacteristicBrownian.exponential, hp, ← hv, mul_div_assoc,
      Complex.ofReal_mul, mul_comm Complex.I, CharacteristicBrownian.phase,
      Complex.exp_add, mul_comm]
  rw [← funext fun t => funext (he t)]
  exact compensated_martingale h a θ

private theorem lab_restricted (h : E3ChartBundle) :
    CharacteristicBrownian.RestrictedIncrements equilibrium rawHistory BLabel := by
  have hB : letI : MeasurableSpace ConfigPath := ambient equilibrium
      CharacteristicBrownian.BrownianFamily completedEquilibrium history BLabel := by
    let _ : MeasurableSpace ConfigPath := ambient equilibrium
    let _ : IsFiniteMeasure completedEquilibrium := ⟨measure_lt_top equilibrium univ⟩
    exact CharacteristicBrownian.brownianFamily_of_exponential
      (fun i t => BLabel_past i t (fun r => (LabelOccupation.label_past_equilibrium i r).1)
        (LabelOccupation.forceTime_past_equilibrium i t)) (ae_BLabel_continuous h)
      (array_martingale h)
  intro A s t hst C hC
  have h' := hB.2.2 A s t hst C (⟨C, hC, Filter.EventuallyEq.rfl⟩)
  let f (w : ConfigPath) (j : A × Fin 2) := coord j.2 (BLabel j.1 t w - BLabel j.1 s w)
  have hf : Measurable f := measurable_pi_iff.mpr fun j =>
    (CharacteristicBrownian.measurable_coord j.2).comp
      ((measurable_BLabel j.1 t).sub (measurable_BLabel j.1 s))
  have he : (equilibrium.restrict C).map f =
      @Measure.map ConfigPath _ (ambient equilibrium) _ f
        (@Measure.restrict ConfigPath (ambient equilibrium) completedEquilibrium C) := by
    ext D hD
    rw [Measure.map_apply hf hD, Measure.map_apply (hf.mono le_eventuallyMeasurableSpace le_rfl) hD,
      Measure.restrict_apply (hf hD),
      Measure.restrict_apply ((hf.mono le_eventuallyMeasurableSpace le_rfl) hD)]
    rfl
  exact he.trans h'

private theorem lab_physical :
    ∀ᵐ w ∂equilibrium, ∀ i,
      TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w :=
  LabelOccupation.ae_allLabel_TimeL2.mono fun _ hw i =>
    ⟨hw i, fun _ => (sub_add_cancel _ _).symm⟩

private theorem lab_rows (h : E3ChartBundle) :
    ∀ᵐ ξ ∂mu, (∀ i t, Measurable[completeAt (P ξ) (past t)] (labelX i t)) ∧
      BrownianFamily (P ξ) past BLabel ∧
      ∀ᵐ w ∂ (P ξ), ∀ i, TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w := by
  have hinc : ∀ᵐ ξ ∂mu, CharacteristicBrownian.RestrictedIncrements (P ξ) rawHistory BLabel :=
    CharacteristicBrownian.ae_rows_restricted
      CharacteristicBrownian.countablyGenerated_rational_past (history_eval ev le_rfl)
      (.of_forall GinConfKernel.P_normal) measurable_BLabel
      ((ae_BLabel_continuous h).mono fun _ hw i => (hw i).2) (lab_restricted h)
  filter_upwards [LabelOccupation.ae_label_past_rows, LabelOccupation.ae_forceTime_past_rows,
    hinc, Measure.ae_ae_of_ae_bind P.aemeasurable (ae_BLabel_continuous h),
    Measure.ae_ae_of_ae_bind P.aemeasurable lab_physical] with ξ hx hf hi hc hp
  exact ⟨fun i t => (hx i t).1,
    ⟨fun i t => ⟨measurable_BLabel i t, BLabel_past i t (fun r => (hx i r).1) (hf i t)⟩,
      hc, hi⟩, hp⟩

end Laboratory

section Root

open Ginibre.ConfSpace.Labeling (labelAt measurable_labelAt)

private def rootOfLabel (i : ℕ) (w : ConfigPath) : JointPath :=
  RootLaw.physicalPath (labelAt i (w 0)) (w 0) w

private def startWindow (i : ℕ) : Set ConfigPath :=
  (labelAt i ∘ ev 0) ⁻¹' Metric.ball (0 : ℂ) 1

set_option maxHeartbeats 900000 in
private theorem measurable_rootOfLabel (i : ℕ) : Measurable (rootOfLabel i) := by
  have h₀ : Measurable (fun w : ConfigPath => w 0) := ContinuousMap.measurable_eval 0
  have hm : Measurable (fun w : ConfigPath => ((labelAt i (w 0), w 0), w)) :=
    (((measurable_labelAt i).comp h₀).prodMk h₀).prodMk measurable_id
  exact RootLaw.measurable_physicalPath.comp hm

private theorem startWindow_past (i : ℕ) {s : ℝ≥0} :
    MeasurableSet[past s] (startWindow i) :=
  ((measurable_labelAt i).comp (history_eval ev zero_le)) Metric.isOpen_ball.measurableSet

private theorem measurableSet_startWindow (i : ℕ) : MeasurableSet (startWindow i) :=
  (rawHistory (Z := Conf)).le 0 _ (startWindow_past i)

set_option maxHeartbeats 900000 in
private theorem rootOfLabel_eval (i : ℕ) (w : PathLift.W) (t : ℝ≥0) :
    rootOfLabel i w.val t =
      (labelX i t w.val - labelX i 0 w.val, labelY i t w.val) := by
  change ((CoupledCoordinates.I (MarkedLaw.tagMap (MarkedCounted.labelMark i (w.val 0)) w.val t)).1
      - labelAt i (w.val 0),
    (CoupledCoordinates.I (MarkedLaw.tagMap (MarkedCounted.labelMark i (w.val 0)) w.val t)).2) = _
  rw [MarkedCounted.tagMap_lpath]
  unfold labelY labelX
  simp only [PathLift.extend_coe, PathLift.lpath_initial]
  rfl

private theorem rootOfLabel_driver (i : ℕ) (w : PathLift.W) (t : ℝ≥0) :
    BRoot t (rootOfLabel i w.val) = BLabel i t w.val := by
  have hf : forceTime Y t (rootOfLabel i w.val) = forceTime (labelY i) t w.val :=
    PhysicalEndpointVariance.forceTime_on_carried_label w i t
  unfold BRoot X
  rw [rootOfLabel_eval, rootOfLabel_eval, hf]
  change labelX i t w.val - labelX i 0 w.val - (labelX i 0 w.val - labelX i 0 w.val)
    - forceTime (labelY i) t w.val = BLabel i t w.val
  rw [sub_self, sub_zero]
  rfl

private theorem rootOfLabel_past (i : ℕ) (s : ℝ≥0) :
    Measurable[completeAt equilibrium (past s), past s] (rootOfLabel i) := by
  apply FiltrationTransportGeneric.measurable_history ev
  intro t hts
  have hx (r : ℝ≥0) (hr : r ≤ s) := (LabelOccupation.label_past_equilibrium i r).1.mono
    (completePast_mono equilibrium hr) le_rfl
  have hy := (LabelOccupation.label_past_equilibrium i t).2.mono
    (completePast_mono equilibrium hts) le_rfl
  have he : ev t ∘ rootOfLabel i =ᵐ[equilibrium]
      fun w => (labelX i t w - labelX i 0 w, labelY i t w) :=
    NonCollision.ae_WNE.mono fun w hw => rootOfLabel_eval i ⟨w, hw⟩ t
  exact EventuallyMeasurable.congr (((hx t hts).sub (hx 0 zero_le)).prodMk hy) he

set_option maxHeartbeats 900000 in
private theorem root_sum :
    root = Measure.sum (fun i => (equilibrium.restrict (startWindow i)).map (rootOfLabel i)) := by
  classical
  ext D hD
  let f : JointPath → ℝ≥0∞ := D.indicator 1
  have hf : Measurable f := measurable_const.indicator hD
  let B := Metric.ball (0 : ℂ) 1
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let H (ξ : Conf) (x : ℂ) := ∫⁻ w, f (RootLaw.physicalPath x ξ w) ∂ (P ξ)
  have hH (ξ : Conf) : Measurable (H ξ) := by
    have hm : Measurable (fun p : ℂ × ConfigPath => f (RootLaw.physicalPath p.1 ξ p.2)) :=
      hf.comp (RootLaw.measurable_physicalPath.comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    simpa only [Kernel.const_apply] using
      hm.lintegral_kernel_prod_right' (κ := Kernel.const ℂ (P ξ))
  let K (i : ℕ) (ξ : Conf) := ∫⁻ w, (startWindow i).indicator (f ∘ rootOfLabel i) w ∂ (P ξ)
  have hK i : Measurable ((startWindow i).indicator (f ∘ rootOfLabel i)) :=
    (hf.comp (measurable_rootOfLabel i)).indicator (measurableSet_startWindow i)
  have hcount : root D = ∫⁻ ξ : Conf, ∫⁻ x in B, H ξ x ∂ξ.toMeasure ∂mu := by
    have h := RootLaw.countedFormula hB f hf
    change (∫⁻ v, D.indicator 1 v ∂root) =
      (CoupledCoordinates.tagMeasure (Metric.ball (0 : ℂ) 1))⁻¹ *
      ∫⁻ ξ : Conf, ∫⁻ x in B, H ξ x ∂ξ.toMeasure ∂mu at h
    rwa [lintegral_indicator_one hD, JointCovariance.tagMeasure_unitBall, inv_one, one_mul] at h
  calc
    root D = _ := hcount
    _ = ∫⁻ ξ : Conf, ∑' i, K i ξ ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [Ginibre.ConfSpace.Labeling.ae_ginInf_simpleInfinite] with ξ hξ
      rw [← lintegral_indicator hB, ← Ginibre.ConfSpace.Labeling.sum_labelAt_dirac_eq hξ,
        lintegral_sum_measure]
      apply tsum_congr
      intro i
      rw [lintegral_dirac' _ ((hH ξ).indicator hB)]
      by_cases hx : labelAt i ξ ∈ B
      · rw [indicator_of_mem hx]
        apply lintegral_congr_ae
        filter_upwards [GinConfKernel.P_normal ξ] with w hw
        have hw₀ : w 0 = ξ := hw
        have hwB : w ∈ startWindow i := by simpa only [startWindow, mem_preimage, Function.comp_apply, ev, hw₀] using hx
        rw [indicator_of_mem hwB]
        simp only [Function.comp_apply, rootOfLabel, hw₀]
      · rw [indicator_of_notMem hx]
        symm
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [GinConfKernel.P_normal ξ] with w hw
        have hw₀ : w 0 = ξ := hw
        have hwB : w ∉ startWindow i := by simpa only [startWindow, mem_preimage, Function.comp_apply, ev, hw₀] using hx
        exact indicator_of_notMem hwB _
    _ = ∑' i, ∫⁻ ξ, K i ξ ∂mu :=
      lintegral_tsum fun i => (hK i).lintegral_kernel.aemeasurable
    _ = Measure.sum (fun i => (equilibrium.restrict (startWindow i)).map (rootOfLabel i)) D := by
      rw [Measure.sum_apply _ hD]
      apply tsum_congr
      intro i
      rw [Measure.map_apply (measurable_rootOfLabel i) hD, ← lintegral_indicator_one
        ((measurable_rootOfLabel i) hD)]
      have hf' : f ∘ rootOfLabel i =
          (rootOfLabel i ⁻¹' D).indicator 1 := by rfl
      rw [← hf', ← lintegral_indicator (measurableSet_startWindow i),
        LabelOccupation.equilibrium, Measure.lintegral_bind P.aemeasurable (hK i).aemeasurable]

private theorem measurable_Y_joint : Measurable (fun p : ℝ≥0 × JointPath => Y p.1 p.2) :=
  ((continuous_snd.eval continuous_fst).snd).measurable

private theorem root_Y_progressive : IsProgressive (rawHistory (Z := Lab)) Y :=
  AugmentedFiltration.progressive_of_adapted_rightContinuous
    (fun _ => (history_eval ev le_rfl).snd)
    (fun w _ => (continuous_snd.comp w.continuous).continuousAt.continuousWithinAt)

private theorem BRoot_adapted : Adapted (rawHistory (Z := Lab)) BRoot := by
  have hp : IsProgressive (rawHistory (Z := Lab)) (fun s w => Force2.b (Y s w)) :=
    fun s => LabelOccupation.measurable_b.comp (root_Y_progressive s)
  have h := CharacteristicBrownian.primitive_stronglyAdapted hp
  intro t
  exact (((history_eval (ev (X := Lab)) le_rfl).fst).sub ((history_eval ev zero_le).fst)).sub
    (h t).measurable

private theorem measurable_BRoot (t : ℝ≥0) : Measurable (BRoot t) :=
  (BRoot_adapted t).mono (rawHistory.le t) le_rfl

set_option maxHeartbeats 900000 in
private theorem ae_root_TimeL2 : ∀ᵐ w ∂root, TimeL2 Y w := by
  rw [root_eq]
  have hg : Integrable (fun η => ‖Force2.b η‖ ^ 2) palmLaw :=
    (memLp_two_iff_integrable_sq_norm LabelOccupation.measurable_b.aestronglyMeasurable).mp
      Force2.b_memLp
  have hm : Measurable (fun p : ℝ × JointPath => ‖Force2.b (Y p.1.toNNReal p.2)‖^2) :=
    (LabelOccupation.measurable_b.comp (measurable_Y_joint.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).norm.pow_const 2
  have hi (n : ℕ) : ∀ᵐ w ∂ RootLaw.rootLaw,
      IntegrableOn (fun r : ℝ => ‖Force2.b (Y r.toNNReal w)‖^2) (Icc 0 n) := by
    let ν := volume.restrict (Icc (0 : ℝ) (n : ℝ))
    let _ : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    suffices h : Integrable (fun p : ℝ × JointPath => ‖Force2.b (Y p.1.toNNReal p.2)‖^2)
        (ν.prod RootLaw.rootLaw) from h.prod_left_ae
    have hm' : AEStronglyMeasurable
        (fun p : ℝ × JointPath => ‖Force2.b (Y p.1.toNNReal p.2)‖^2)
        (ν.prod RootLaw.rootLaw) := hm.aestronglyMeasurable
    apply (integrable_prod_iff hm').mpr
    have hmp (s : ℝ) : MeasurePreserving (Y s.toNNReal) RootLaw.rootLaw palmLaw :=
      ⟨(ContinuousMap.measurable_eval _).snd, RootedEndpoints.ginInf_rootLaw.2.2.1 _⟩
    refine ⟨.of_forall fun s => (hmp s).integrable_comp_of_integrable hg, ?_⟩
    have hnorm : Measurable (fun η => ‖‖Force2.b η‖^2‖) :=
      (LabelOccupation.measurable_b.norm.pow_const 2).norm
    have hs (s : ℝ) :
        (∫ w, ‖‖Force2.b (Y s.toNNReal w)‖^2‖ ∂ RootLaw.rootLaw) =
        ∫ η, ‖‖Force2.b η‖^2‖ ∂palmLaw := by
      rw [← (hmp s).map_eq]
      exact (integral_map (hmp s).measurable.aemeasurable hnorm.aestronglyMeasurable).symm
    simp_rw [hs]
    exact integrable_const _
  filter_upwards [ae_all_iff.mpr hi] with w hw T
  obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
  exact (hw n).mono_set (Icc_subset_Icc_right hn)

private theorem timeL2_interval {Ω : Type*} {Y : ℝ≥0 → Ω → Conf} {w : Ω}
    (hY : Measurable (fun t => Y t w)) (h : TimeL2 Y w) (T : ℝ≥0) :
    IntervalIntegrable (fun r => Force2.b (Y r.toNNReal w)) volume 0 T := by
  let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
  let _ : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hb : AEStronglyMeasurable (fun r => Force2.b (Y r.toNNReal w)) ν :=
    (LabelOccupation.measurable_b.comp (hY.comp measurable_real_toNNReal)).aestronglyMeasurable
  have hLp := (memLp_two_iff_integrable_sq_norm hb).mpr (h T)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).mpr
    ((hLp.integrable one_le_two).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private theorem ae_BRoot_continuous :
    ∀ᵐ w ∂root, ∀ _i : Unit, BRoot 0 w = 0 ∧ Continuous (fun t => BRoot t w) := by
  filter_upwards [ae_root_TimeL2] with w hw i
  refine ⟨by simp [BRoot, forceTime], ?_⟩
  exact (((continuous_fst.comp w.continuous).sub continuous_const).sub
    (continuous_forceTime (timeL2_interval (continuous_snd.comp w.continuous).measurable hw)))

set_option maxHeartbeats 900000 in
private theorem root_restricted (h : E3ChartBundle) :
    CharacteristicBrownian.RestrictedIncrements root (rawHistory (Z := Lab))
      (fun (_ : Unit) => BRoot) := by
  classical
  intro A s t hst C hC
  let f (w : JointPath) (j : A × Fin 2) := coord j.2 (BRoot t w - BRoot s w)
  have hf : Measurable f := measurable_pi_iff.mpr fun j =>
    (CharacteristicBrownian.measurable_coord j.2).comp ((measurable_BRoot t).sub (measurable_BRoot s))
  have hCb : MeasurableSet C := (rawHistory (Z := Lab)).le s C hC
  let E (i : ℕ) := rootOfLabel i ⁻¹' C ∩ startWindow i
  have hEp (i : ℕ) : MeasurableSet[completeAt equilibrium (past s)] (E i) :=
    (rootOfLabel_past i s hC).inter ⟨startWindow i, startWindow_past i, Filter.EventuallyEq.rfl⟩
  have hac (i : ℕ) : ((equilibrium.restrict (startWindow i)).map (rootOfLabel i)).restrict C =
      (equilibrium.restrict (E i)).map (rootOfLabel i) := by
    rw [Measure.restrict_map (measurable_rootOfLabel i) hCb,
      Measure.restrict_restrict (measurable_rootOfLabel i hCb)]
  have hmass : root C = ∑' i, equilibrium (E i) := by
    rw [root_sum, Measure.sum_apply _ hCb]
    exact tsum_congr fun i => by
      rw [Measure.map_apply (measurable_rootOfLabel i) hCb,
        Measure.restrict_apply (measurable_rootOfLabel i hCb)]
  have hrow (i : ℕ) :
      (equilibrium.restrict (E i)).map (f ∘ rootOfLabel i) =
        equilibrium (E i) • gaussianProduct (t-s) := by
    let l : Unit ↪ ℕ := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
    let B := A.map l
    let e : (A × Fin 2) ≃ (B × Fin 2) := (A.equivMap l).prodCongr (Equiv.refl _)
    let g (w : ConfigPath) (j : B × Fin 2) := coord j.2 (BLabel j.1 t w - BLabel j.1 s w)
    let k : (B × Fin 2 → ℝ) ≃ᵐ (A × Fin 2 → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : A × Fin 2 => ℝ) e.symm
    have hg : Measurable g := measurable_pi_iff.mpr fun j =>
      (CharacteristicBrownian.measurable_coord j.2).comp
        ((measurable_BLabel j.1 t).sub (measurable_BLabel j.1 s))
    have hl : (equilibrium.restrict (E i)).map g = equilibrium (E i) • gaussianProduct (t-s) :=
      CharacteristicBrownian.completed_restrictedIncrements (lab_restricted h) B s t hst (E i) (hEp i)
    have hgauss : (gaussianProduct (ι := B × Fin 2) (t-s)).map k = gaussianProduct (t-s) :=
      Measure.pi_map_piCongrLeft e.symm (fun _ : A × Fin 2 => gaussianReal 0 (t-s))
    calc
      _ = (equilibrium.restrict (E i)).map (k ∘ g) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_of_ae NonCollision.ae_WNE] with w hw
        funext j
        have hj : (e j).1.val = i := rfl
        have hj' : (e j).2 = j.2 := rfl
        have hk : k (g w) j = g w (e j) := by
          simpa only [Equiv.symm_apply_apply] using
            (MeasurableEquiv.piCongrLeft_apply_apply e.symm
              (β := fun _ : A × Fin 2 => ℝ) (g w) (e j))
        change f (rootOfLabel i w) j = k (g w) j
        rw [hk]
        change coord j.2 (BRoot t (rootOfLabel i w) - BRoot s (rootOfLabel i w)) =
          coord (e j).2 (BLabel (e j).1 t w - BLabel (e j).1 s w)
        rw [rootOfLabel_driver i ⟨w,hw⟩ t, rootOfLabel_driver i ⟨w,hw⟩ s, hj, hj']
      _ = _ := by
        rw [← Measure.map_map k.measurable hg, hl,
          Measure.map_smul _ k.measurable.aemeasurable, hgauss]
  change (root.restrict C).map f = _
  conv_lhs => rw [root_sum, Measure.restrict_sum _ hCb, Measure.map_sum hf.aemeasurable]
  simp_rw [hac, Measure.map_map hf (measurable_rootOfLabel _), hrow]
  ext D hD
  rw [Measure.sum_apply _ hD, hmass]
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]

end Root

set_option maxHeartbeats 900000 in
/-- Global compensated chart martingales also supply the bundle, via deterministic
horizon stops. The regularity fields follow from the pinned label and force. -/
theorem chartBundle_of_compensatedExp
    (hM : letI : MeasurableSpace ConfigPath := ambient equilibrium
      ∀ (n : ℕ) (a : Fin n ↪ ℕ) (θ : Fin n → ℂ),
        Martingale (LabelChartMartingale.compensatedExp a θ)
          LabelChartMartingale.history LabelChartMartingale.completedEquilibrium) :
    E3ChartBundle := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let _ : IsFiniteMeasure LabelChartMartingale.completedEquilibrium :=
    ⟨measure_lt_top equilibrium univ⟩
  refine ⟨fun i => ⟨fun t => (LabelOccupation.label_past_equilibrium i t).1,
    LabelOccupation.continuous_labelX i, ?_⟩, ?_, ?_⟩
  · have hp : IsProgressive (LabelOccupation.completedHistory equilibrium) (labelY i) :=
      (LabelOccupation.progressive_label_of_ae_WNE equilibrium NonCollision.ae_WNE i).2
    intro t
    exact LabelOccupation.measurable_b.comp (hp t)
  · have hL : ∀ᵐ w ∂LabelChartMartingale.completedEquilibrium, ∀ (i : ℕ) (T : ℝ≥0),
        MemLp (fun r : ℝ => Force2.b (labelY i r.toNNReal w)) 2
          (volume.restrict (Icc 0 (T : ℝ))) :=
      LabelOccupation.ae_allLabel_memLp_time LabelOccupation.measurable_b Force2.b_memLp
    filter_upwards [hL] with w hw i T
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let _ : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).mpr
    exact ((hw i T).integrable one_le_two).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · intro n a θ
    refine ⟨fun k _ => k, fun k => isStoppingTime_const _ (k : ℝ≥0), ?_, ?_⟩
    · intro T
      obtain ⟨k, hk⟩ := exists_nat_ge T
      exact .of_forall fun _ => (eventually_ge_atTop k).mono fun j hj => hk.trans (Nat.cast_le.mpr hj)
    · intro k
      let M := LabelChartMartingale.compensatedExp a θ
      let F : Filtration ℝ≥0 (ambient equilibrium) := LabelChartMartingale.history
      let m : @Measure ConfigPath (ambient equilibrium) :=
        LabelChartMartingale.completedEquilibrium
      let u : ℝ≥0 := k
      have h := hM n a θ
      change Martingale (fun t => M (min t u)) F m
      refine ⟨fun t => (h.1 (min t u)).mono (F.mono (min_le_left _ _)), fun s t hst => ?_⟩
      change m[M (min t u) | F s] =ᵐ[m] M (min s u)
      by_cases hs : s ≤ u
      · rw [min_eq_left hs]
        exact h.condExp_ae_eq (le_min hst hs)
      · have hs' := (le_of_not_ge hs : u ≤ s)
        rw [min_eq_right hs', min_eq_right (hs'.trans hst),
          condExp_of_stronglyMeasurable (F.le s) ((h.1 u).mono (F.mono hs')) (h.integrable u)]

/-- Assemble the pinned E3 statement from the localized chart martingales. -/
theorem ginInf_rootedSDE_of_bundle : E3ChartBundle → E3 := by
  intro h
  refine ⟨fun i t => (LabelOccupation.label_past_equilibrium i t).1,
    ⟨fun i t => ⟨measurable_BLabel i t, BLabel_past i t
      (fun r => (LabelOccupation.label_past_equilibrium i r).1)
      (LabelOccupation.forceTime_past_equilibrium i t)⟩, ae_BLabel_continuous h, lab_restricted h⟩,
    lab_physical, lab_rows h, ⟨?_, ae_BRoot_continuous, root_restricted h⟩, ?_⟩
  · exact fun _ t => ⟨measurable_BRoot t, (BRoot_adapted t).eventuallyMeasurable⟩
  · exact ae_root_TimeL2.mono fun w hw => ⟨hw, fun _ => (sub_add_cancel _ _).symm⟩

end Ginibre.Dyn.RootedSDE
