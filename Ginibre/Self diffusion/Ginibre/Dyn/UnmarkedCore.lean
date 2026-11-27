import Ginibre.Core.OsadaSource
import Ginibre.Core.CoreSum
import Ginibre.Static.Clip
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The raw unmarked Ginibre core, its particle preform, and its slot charts. -/

namespace Ginibre.Dyn.UnmarkedCore

open Filter MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibreLimit
open scoped ContDiff ENNReal Topology

noncomputable section

abbrev mu : Measure Conf := (ginInf : Measure Conf)

abbrev unmarkedCore : Set (Conf → ℝ) := Csector

theorem unmarkedCore_eq_osadaSourceCore :
    unmarkedCore = OsadaSource.osadaSourceCore :=
  OsadaSource.osadaSourceCore_eq_Csector.symm

/-- The first coordinate retains the whole configuration, including the occurrence being moved. -/
def particleMeasure (P : Measure Conf) : Measure (Conf × ℂ) := P ⊗ₘ confKernel

def particleGrad (f : Conf → ℝ) : Conf × ℂ → ℂ := GinInst.kin.grad f

def carré (f g : Conf → ℝ) (ξ : Conf) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z)) ∂ξ.toMeasure

def E0 (P : Measure Conf) (f g : Conf → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, inner ℝ (particleGrad f p) (particleGrad g p) ∂particleMeasure P

/-- The finite-energy filter for the unmarked core uses only the particle gradient. -/
def D0 (P : Measure Conf) : Set (Conf → ℝ) :=
  {f | f ∈ unmarkedCore ∧ MemLp f 2 P ∧ MemLp (particleGrad f) 2 (particleMeasure P)}

private theorem hasGradientAt_move {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (p : Conf × ℂ) :
    HasGradientAt (fun h : ℂ => f (GinInst.kin.move p h)) (particleGrad f p) 0 :=
  Kinematics.hasGradientAt_grad (guard_kin_Csector hf) p

private theorem measurable_gradient_family {α : Type*} [MeasurableSpace α]
    {f : α → ℂ → ℝ} {G : α → ℂ} (hm : ∀ h, Measurable fun p => f p h)
    (hd : ∀ p, HasGradientAt (f p) (G p) 0) : Measurable G := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hdir (v : ℂ) : Measurable fun p => inner ℝ (G p) v := by
    refine measurable_of_tendsto_metrizable
      (f := fun n p => (t n)⁻¹ • (f p (t n • v) - f p 0))
      (fun n => ((hm (t n • v)).sub (hm 0)).const_smul ((t n)⁻¹)) (tendsto_pi_nhds.2 fun p => ?_)
    simpa only [Function.comp_def, zero_add, InnerProductSpace.toDual_apply_apply] using
      (((hasGradientAt_iff_hasFDerivAt.mp (hd p)).hasLineDerivAt v).tendsto_slope_zero_right.comp ht)
  have hr : Measurable fun p => (G p).re := by
    simpa [Complex.inner, Complex.mul_re] using hdir 1
  have hi : Measurable fun p => (G p).im := by
    simpa [Complex.inner, Complex.mul_re] using hdir Complex.I
  have hsum : Measurable fun p => ((G p).re : ℂ) + ((G p).im : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.measurable.comp hr).add
      ((Complex.continuous_ofReal.measurable.comp hi).mul_const Complex.I)
  simpa only [Complex.re_add_im] using hsum

private theorem measurable_move_at (h : ℂ) :
    Measurable fun p : Conf × ℂ => GinInst.kin.move p h := by
  let u : Conf × ℂ → (Conf × ℂ) × ℂ := fun p => (p, h)
  let v : (Conf × ℂ) × ℂ → Conf := fun q => GinInst.kin.move q.1 q.2
  have hu : Measurable u := measurable_prodMk_right (y := h)
  have hv : Measurable v := measurable_kin_move
  change Measurable (v ∘ u)
  exact hv.comp hu

/-- The two real components are limits of measurable difference quotients at the actual move base. -/
theorem particleGrad_measurable {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    Measurable (particleGrad f) := by
  have hmf : Measurable f := hf.1
  have hm (h : ℂ) : Measurable (fun p : Conf × ℂ => f (GinInst.kin.move p h)) :=
    hmf.comp (measurable_move_at h)
  exact measurable_gradient_family (G := particleGrad f) hm (hasGradientAt_move hf)

@[simp]
theorem particleGrad_zero : particleGrad (0 : Conf → ℝ) = 0 := by
  funext p
  change gradient (fun _ : ℂ => (0 : ℝ)) 0 = 0
  simp

theorem particleGrad_add {f g : Conf → ℝ} (hf : f ∈ unmarkedCore) (hg : g ∈ unmarkedCore) :
    particleGrad (f + g) = particleGrad f + particleGrad g := by
  funext p
  exact gradient_add_of_differentiableAt ((guard_kin_Csector hf).2 p) ((guard_kin_Csector hg).2 p)

theorem particleGrad_smul {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (c : ℝ) :
    particleGrad (c • f) = c • particleGrad f := by
  funext p
  exact gradient_smul_of_differentiableAt ((guard_kin_Csector hf).2 p) c

/-- The domain before taking any quotient of the input functions. -/
def D0Submodule (P : Measure Conf) : Submodule ℝ (Conf → ℝ) where
  carrier := D0 P
  zero_mem' := ⟨zero_mem_Csector, MemLp.zero, by rw [particleGrad_zero]; exact MemLp.zero⟩
  add_mem' := by
    intro f g hf hg
    have hf' : f ∈ D0 P := hf
    have hg' : g ∈ D0 P := hg
    change f + g ∈ D0 P
    refine ⟨add_mem_Csector hf'.1 hg'.1, hf'.2.1.add hg'.2.1, ?_⟩
    rw [particleGrad_add hf'.1 hg'.1]
    exact hf'.2.2.add hg'.2.2
  smul_mem' := by
    intro c f hf
    have hf' : f ∈ D0 P := hf
    change c • f ∈ D0 P
    refine ⟨smul_mem_Csector c hf'.1, hf'.2.1.const_smul c, ?_⟩
    rw [particleGrad_smul hf'.1]
    exact hf'.2.2.const_smul c

abbrev D0Subtype (P : Measure Conf) := ↥(D0Submodule P)

def value {P : Measure Conf} (f : D0Subtype P) : Lp ℝ 2 P :=
  (show MemLp f.1 2 P from f.2.2.1).toLp f.1

def gradClass {P : Measure Conf} (f : D0Subtype P) : Lp ℂ 2 (particleMeasure P) :=
  (show MemLp (particleGrad f.1) 2 (particleMeasure P) from f.2.2.2).toLp (particleGrad f.1)

def valueLinear (P : Measure Conf) : D0Subtype P →ₗ[ℝ] Lp ℝ 2 P where
  toFun := value
  map_add' f g := by
    exact MemLp.toLp_add f.2.2.1 g.2.2.1
  map_smul' c f := by
    exact MemLp.toLp_const_smul c f.2.2.1

def gradLinear (P : Measure Conf) : D0Subtype P →ₗ[ℝ] Lp ℂ 2 (particleMeasure P) where
  toFun := gradClass
  map_add' f g := by
    change gradClass (f + g) = gradClass f + gradClass g
    unfold gradClass
    rw [← MemLp.toLp_add f.2.2.2 g.2.2.2]
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq (particleGrad_add f.2.1 g.2.1)
  map_smul' c f := by
    change gradClass (c • f) = c • gradClass f
    unfold gradClass
    rw [← MemLp.toLp_const_smul c f.2.2.2]
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq (particleGrad_smul f.2.1 c)

theorem integrable_particlePair {P : Measure Conf} (f g : D0Subtype P) :
    Integrable (fun p => inner ℝ (particleGrad f.1 p) (particleGrad g.1 p)) (particleMeasure P) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (gradClass f) (gradClass g)).congr ?_
  filter_upwards [MemLp.coeFn_toLp f.2.2.2, MemLp.coeFn_toLp g.2.2.2] with p hp hq
  exact congrArg₂ (inner ℝ) hp hq

theorem E0_eq_integral_carré {P : Measure Conf} [SFinite P] (f g : D0Subtype P) :
    E0 P f.1 g.1 = ∫ ξ, carré f.1 g.1 ξ ∂P := by
  simp only [E0, carré, integral_const_mul]
  congr 1
  exact Measure.integral_compProd (κ := confKernel) (integrable_particlePair f g)

theorem E0_eq_inner {P : Measure Conf} (f g : D0Subtype P) :
    E0 P f.1 g.1 = (1 / 2 : ℝ) * inner ℝ (gradClass f) (gradClass g) := by
  rw [E0, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp f.2.2.2, MemLp.coeFn_toLp g.2.2.2] with p hp hq
  exact congrArg₂ (inner ℝ) hp.symm hq.symm

theorem E0_self {P : Measure Conf} (f : D0Subtype P) :
    E0 P f.1 f.1 = (1 / 2 : ℝ) * ‖gradClass f‖ ^ 2 := by
  rw [E0_eq_inner, real_inner_self_eq_norm_sq]

/-- The integrated carré as a bilinear form on raw core inputs. -/
def preform (P : Measure Conf) : D0Subtype P →ₗ[ℝ] D0Subtype P →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => (1 / 2 : ℝ) * inner ℝ (gradLinear P f) (gradLinear P g))
    (fun _ _ _ => by rw [map_add, inner_add_left, mul_add])
    (fun _ _ _ => by rw [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [map_add, inner_add_right, mul_add])
    (fun _ _ _ => by rw [map_smul, real_inner_smul_right, smul_eq_mul]; ring)

theorem preform_apply {P : Measure Conf} (f g : D0Subtype P) :
    preform P f g = E0 P f.1 g.1 := (E0_eq_inner f g).symm

/-- A chart with a fixed exterior configuration and a finite tuple of moving slots. -/
def chart {n : ℕ} (f : Conf → ℝ) (ζ : Conf) (x : Fin n → ℂ) : ℝ :=
  f (Dict.addConf ζ (ofTuple x))

theorem contDiff_chart {n : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (ζ : Conf) :
    ContDiff ℝ ∞ (chart (n := n) f ζ) := by
  obtain ⟨R, hl⟩ := hf.2.1
  obtain ⟨m, w, hw⟩ := exists_tuple_restrict ζ 0 R
  have hchart : chart (n := n) f ζ = fun x => f (ofTuple (Fin.append w x)) :=
    funext fun x => Dict.eq_append_of_isLocal hl ζ w hw x
  rw [hchart]
  exact (hf.2.2 (m + n)).comp (Dict.contDiff_append w)

private theorem tupleMeasure_eq_slot {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (ofTuple x).toMeasure =
      (∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac (x i) := by
  classical
  rw [ofTuple_toMeasure, Ginibre.Finite.conf, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- Changing one slot is exactly the physical move, also when positions coincide. -/
theorem move_eq_chart {n : ℕ} (ζ : Conf) (x : Fin n → ℂ) (i : Fin n) (h : ℂ) :
    GinInst.kin.move (Dict.addConf ζ (ofTuple x), x i) h =
      Dict.addConf ζ (ofTuple (x + Pi.single i h)) := by
  classical
  let η := Dict.addConf ζ (ofTuple x)
  let r := ζ.toMeasure + ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)
  have hr : η.toMeasure = r + Measure.dirac (x i) := by
    rw [Dict.addConf_toMeasure, tupleMeasure_eq_slot x i, ← add_assoc]
  have hx : 1 ≤ η.toMeasure {x i} := by
    rw [hr, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have he : (eraseAt η (x i)).toMeasure = r := by
    have h := congrArg (fun m : Measure ℂ => m - Measure.dirac (x i))
      ((eraseAt_add η (x i) hx).symm.trans hr)
    simpa only [Measure.add_sub_cancel] using h
  let v : Fin n → ℂ := x + Pi.single i h
  have hsum : (∑ j ∈ Finset.univ.erase i, Measure.dirac (v j)) =
      ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [v, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  apply Conf.ext
  change (eraseAt η (x i)).toMeasure + Measure.dirac (x i + h) =
    ζ.toMeasure + (ofTuple v).toMeasure
  rw [he, tupleMeasure_eq_slot _ i, hsum, ← add_assoc]
  simp [r, v]

theorem hasGradientAt_chart_slot {n : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (ζ : Conf) (x : Fin n → ℂ) (i : Fin n) :
    HasGradientAt (fun h : ℂ => chart f ζ (x + Pi.single i h))
      (particleGrad f (Dict.addConf ζ (ofTuple x), x i)) 0 := by
  simpa only [chart, move_eq_chart] using hasGradientAt_move hf (Dict.addConf ζ (ofTuple x), x i)

/-- Every representative equal to the chart near the tuple gives the same slot derivative. -/
theorem hasGradientAt_representative_slot {n : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (ζ : Conf) (x : Fin n → ℂ) (i : Fin n) {Φ : (Fin n → ℂ) → ℝ}
    (hΦ : Φ =ᶠ[𝓝 x] chart f ζ) :
    HasGradientAt (fun h : ℂ => Φ (x + Pi.single i h))
      (particleGrad f (Dict.addConf ζ (ofTuple x), x i)) 0 := by
  classical
  have hs : Continuous (fun h : ℂ => (Pi.single i h : Fin n → ℂ)) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i).continuous
  have hc : ContinuousAt (fun h : ℂ => x + Pi.single i h) 0 :=
    (continuous_const.add hs).continuousAt
  have ht : Tendsto (fun h : ℂ => x + Pi.single i h) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto
  exact (hasGradientAt_chart_slot hf ζ x i).congr_of_eventuallyEq (hΦ.comp_tendsto ht)

private theorem ofTuple_relabel {n : ℕ} (x : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    ofTuple (x ∘ σ) = ofTuple x := by
  apply Conf.ext
  simp only [ofTuple_toMeasure, Ginibre.Finite.conf]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem chart_relabel {n : ℕ} (f : Conf → ℝ) (ζ : Conf) (x : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : chart f ζ (x ∘ σ) = chart f ζ x :=
  congrArg (fun η => f (Dict.addConf ζ η)) (ofTuple_relabel x σ)

/-- Moving an occupied point outside the buffered locality window gives a constant germ. -/
theorem particleGrad_eq_zero_outside {f : Conf → ℝ} {R : ℝ} (hl : IsLocal R f)
    (ξ : Conf) {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) (hB : z ∉ Metric.ball 0 (R + 1)) :
    particleGrad f (ξ, z) = 0 := by
  classical
  have hzR : z ∉ Metric.ball 0 R := fun hm => hB (Metric.ball_subset_ball (by linarith) hm)
  have hmove : (fun h : ℂ => f (GinInst.kin.move (ξ, z) h)) =ᶠ[𝓝 0] fun _ => f ξ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with h hh
    have hzh : z + h ∉ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right] at hh
      intro hc
      apply hB
      rw [Metric.mem_ball, dist_zero_right] at hc ⊢
      calc ‖z‖ = ‖(z + h) - h‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + h‖ + ‖h‖ := norm_sub_le _ _
        _ < R + 1 := add_lt_add hc hh
    apply hl
    change ((eraseAt ξ z).toMeasure + Measure.dirac (z + h)).restrict (Metric.ball 0 R) =
      ξ.toMeasure.restrict (Metric.ball 0 R)
    conv_rhs => rw [eraseAt_add ξ z hz]
    simp only [Measure.restrict_add, restrict_dirac, ite_eq_right hzh, ite_eq_right hzR, add_zero]
  simpa [particleGrad, Kinematics.grad] using hmove.gradient_eq

theorem exists_particleGrad_support_ball {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    ∃ R : ℝ, ∀ ξ (u : Occ ξ), u.1 ∉ Metric.ball 0 (R + 1) → particleGrad f (ξ, u.1) = 0 := by
  obtain ⟨R, hl⟩ := hf.2.1
  exact ⟨R, fun ξ u => particleGrad_eq_zero_outside hl ξ (GinibrePalm.one_le_of_occ ξ u)⟩

theorem measurable_particlePair {f g : Conf → ℝ} (hf : f ∈ unmarkedCore) (hg : g ∈ unmarkedCore) :
    Measurable fun p => inner ℝ (particleGrad f p) (particleGrad g p) :=
  continuous_inner.measurable.comp ((particleGrad_measurable hf).prodMk (particleGrad_measurable hg))

theorem measurable_carré {f g : Conf → ℝ} (hf : f ∈ unmarkedCore) (hg : g ∈ unmarkedCore) :
    Measurable (carré f g) := by
  apply measurable_const.mul
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := confKernel) (measurable_particlePair hf hg).stronglyMeasurable).measurable

/-- The particle pairing is a finite counting integral at each configuration. -/
theorem integrable_particlePair_at {f g : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (hg : g ∈ unmarkedCore) (ξ : Conf) :
    Integrable (fun z => inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z))) ξ.toMeasure := by
  obtain ⟨s, hs, _⟩ := CoreSum.coreSum_Csector hf ξ
  let F : ℂ → ℝ := fun z => inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z))
  have hF : Measurable F := (measurable_particlePair hf hg).comp (measurable_const.prodMk measurable_id)
  have hzero (u : Occ ξ) (hu : u ∉ s) : F u.1 = 0 := by
    simp [F, particleGrad, hs u hu]
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻ z, ‖F z‖ₑ ∂ξ.toMeasure) < ⊤
  have hnorm (u : Occ ξ) (hu : u ∉ s) : ‖F u.1‖ₑ = 0 := by rw [hzero u hu, enorm_zero]
  rw [lintegral_eq_tsum_occ, tsum_eq_sum (s := s) hnorm]
  exact ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top

/-- Summing over any finite list of occurrences that includes the nonzero contributions
gives the same carré. -/
theorem carré_eq_finset_sum {f g : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (hg : g ∈ unmarkedCore) (ξ : Conf) (s : Finset (Occ ξ))
    (hs : ∀ u ∉ s, inner ℝ (particleGrad f (ξ, u.1)) (particleGrad g (ξ, u.1)) = 0) :
    carré f g ξ = (1 / 2 : ℝ) *
      ∑ u ∈ s, inner ℝ (particleGrad f (ξ, u.1)) (particleGrad g (ξ, u.1)) := by
  let F : ℂ → ℝ := fun z => inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z))
  have hi := integrable_particlePair_at hf hg ξ
  rw [toMeasure_eq_sum] at hi
  change (1 / 2 : ℝ) * (∫ z, F z ∂ξ.toMeasure) = _
  rw [toMeasure_eq_sum, integral_sum_measure hi]
  simp only [integral_dirac]
  rw [tsum_eq_sum (s := s) hs]

/-- The coordinate gradient depends only on the configuration and the position of the slot. -/
theorem chart_slots_eq_of_same_particle {m n : ℕ} {f : Conf → ℝ}
    (hf : f ∈ unmarkedCore) (ζ : Conf) (x : Fin m → ℂ) (i : Fin m)
    (ζ' : Conf) (x' : Fin n → ℂ) (i' : Fin n)
    (hξ : Dict.addConf ζ (ofTuple x) = Dict.addConf ζ' (ofTuple x'))
    (hz : x i = x' i') :
    gradient (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0 =
      gradient (fun h : ℂ => chart f ζ' (x' + Pi.single i' h)) 0 := by
  rw [(hasGradientAt_chart_slot hf ζ x i).gradient, (hasGradientAt_chart_slot hf ζ' x' i').gradient,
    hξ, hz]

theorem chart_gradient_relabel {n : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (ζ : Conf) (x : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    gradient (fun h : ℂ => chart f ζ ((x ∘ σ) + Pi.single i h)) 0 =
      gradient (fun h : ℂ => chart f ζ (x + Pi.single (σ i) h)) 0 :=
  chart_slots_eq_of_same_particle hf ζ (x ∘ σ) i ζ x (σ i)
    (congrArg (Dict.addConf ζ) (ofTuple_relabel x σ)) rfl

/-- Addition of a finite tuple gives the exact interior carré when that tuple represents
the restricted counting measure. -/
theorem restricted_carré_eq_chart_sum {n : ℕ} {f g : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (hg : g ∈ unmarkedCore) (ζ : Conf) (x : Fin n → ℂ) (B : Set ℂ)
    (hB : (Dict.addConf ζ (ofTuple x)).toMeasure.restrict B = (ofTuple x).toMeasure) :
    let ξ := Dict.addConf ζ (ofTuple x)
    (1 / 2 : ℝ) * (∫ z, inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z))
      ∂(ξ.toMeasure.restrict B)) =
      (1 / 2 : ℝ) * ∑ i, inner ℝ (gradient (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0)
        (gradient (fun h : ℂ => chart g ζ (x + Pi.single i h)) 0) := by
  dsimp only
  simp_rw [(hasGradientAt_chart_slot hf ζ x _).gradient, (hasGradientAt_chart_slot hg ζ x _).gradient]
  rw [hB, ofTuple_toMeasure, Ginibre.Finite.conf, integral_finsetSum_measure]
  · simp only [integral_dirac]
  · intro i _
    exact integrable_dirac (by simp)

private theorem ofReal_carré_self {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (ξ : Conf) :
    ENNReal.ofReal (carré f f ξ) =
      ENNReal.ofReal (1 / 2) * ∫⁻ z, ‖particleGrad f (ξ, z)‖ₑ ^ 2 ∂ξ.toMeasure := by
  rw [carré, ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal (integrable_particlePair_at hf hf ξ)
      (Eventually.of_forall fun z => real_inner_self_nonneg)]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem energy_eq_lintegral_particleGrad {P : Measure Conf} [SFinite P]
    {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    (∫⁻ ξ, ENNReal.ofReal (carré f f ξ) ∂P) =
      ENNReal.ofReal (1 / 2) * ∫⁻ p, ‖particleGrad f p‖ₑ ^ 2 ∂particleMeasure P := by
  have hm := (particleGrad_measurable hf).enorm.pow_const 2
  simp_rw [ofReal_carré_self hf]
  change (∫⁻ ξ, ENNReal.ofReal (1 / 2) * ∫⁻ z, ‖particleGrad f (ξ, z)‖ₑ ^ 2 ∂confKernel ξ ∂P) =
    ENNReal.ofReal (1 / 2) * ∫⁻ p, ‖particleGrad f p‖ₑ ^ 2 ∂(P ⊗ₘ confKernel)
  rw [lintegral_const_mul _ (Measurable.lintegral_kernel_prod_right' (κ := confKernel) hm),
    Measure.lintegral_compProd hm]

/-- Finite energy is read as a nonnegative extended integral so the criterion still distinguishes
infinite energy before the \(L^2\) filter. -/
theorem mem_D0_iff_finite_energy {P : Measure Conf} [SFinite P] {f : Conf → ℝ} :
    f ∈ D0 P ↔ f ∈ unmarkedCore ∧ MemLp f 2 P ∧
      (∫⁻ ξ, ENNReal.ofReal (carré f f ξ) ∂P) < ⊤ := by
  have hgrad (hf : f ∈ unmarkedCore) : MemLp (particleGrad f) 2 (particleMeasure P) ↔
      (∫⁻ ξ, ENNReal.ofReal (carré f f ξ) ∂P) < ⊤ := by
    have hm := (particleGrad_measurable hf).aestronglyMeasurable (μ := particleMeasure P)
    rw [energy_eq_lintegral_particleGrad hf, memLp_two_iff_integrable_sq_norm hm]
    have hn : AEStronglyMeasurable (fun p => ‖particleGrad f p‖ ^ 2) (particleMeasure P) :=
      (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    rw [Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [hn, true_and]
    constructor
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    · intro h
      by_contra! hinf
      have hhalf : ENNReal.ofReal (1 / 2) ≠ 0 := by positivity
      rw [top_le_iff.mp hinf, ENNReal.mul_top hhalf] at h
      exact (lt_irrefl _ h)
  exact ⟨fun ⟨hf, h2, hg⟩ => ⟨hf, h2, (hgrad hf).1 hg⟩,
    fun ⟨hf, h2, hE⟩ => ⟨hf, h2, (hgrad hf).2 hE⟩⟩

/-- Realizing the unmarked value and particle derivative on the same raw input. -/
def graphMap (P : Measure Conf) : D0Subtype P →ₗ[ℝ] Lp ℝ 2 P × Lp ℂ 2 (particleMeasure P) :=
  (valueLinear P).prod (gradLinear P)

def coreGraph (P : Measure Conf) : Submodule ℝ (Lp ℝ 2 P × Lp ℂ 2 (particleMeasure P)) :=
  LinearMap.range (graphMap P)

private theorem particleGrad_clip {P : Measure Conf} (f : D0Subtype P) (k : ℕ) (p : Conf × ℂ) :
    particleGrad (tanhClip.clip k f.1) p =
      tanhClip.χ' k (f.1 (GinInst.kin.move p 0)) • particleGrad f.1 p :=
  grad_clip GinInst.kin tanhClip (guard_kin_Csector f.2.1) k p

private def boundedClip {P : Measure Conf} (f : D0Subtype P) (k : ℕ) : D0Subtype P := by
  refine ⟨tanhClip.clip k f.1, tanhClip_clip_mem_Csector f.2.1 k, ?_, ?_⟩
  · refine f.2.2.1.of_le ((tanhClip.continuous k).comp_aestronglyMeasurable f.2.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    simpa [ClipFamily.clip, Real.norm_eq_abs] using tanhClip.abs_le k (f.1 ξ)
  · have hmf : Measurable f.1 := f.2.1.1
    have hm : Measurable (fun p : Conf × ℂ => f.1 (GinInst.kin.move p 0)) :=
      hmf.comp (measurable_move_at 0)
    change MemLp (particleGrad (tanhClip.clip k f.1)) 2 (particleMeasure P)
    have hg : particleGrad (tanhClip.clip k f.1) = fun p =>
        tanhClip.χ' k (f.1 (GinInst.kin.move p 0)) • particleGrad f.1 p :=
      funext (particleGrad_clip f k)
    rw [hg]
    exact memLp_smul_of_le_one f.2.2.2
      ((tanhClip.continuous_deriv k).comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (fun _ => tanhClip.deriv_nonneg _ _) (fun _ => tanhClip.deriv_le_one _ _)

private theorem boundedClip_mem_source {P : Measure Conf} (f : D0Subtype P) (k : ℕ) :
    (boundedClip f k).1 ∈ OsadaSource.osadaBoundedCore := by
  refine ⟨?_, tanhClip.bounded k |>.imp fun M hM => fun ξ => hM (f.1 ξ)⟩
  rw [OsadaSource.osadaSourceCore_eq_Csector]
  exact (boundedClip f k).2.1

private theorem tendsto_graphMap_boundedClip {P : Measure Conf} (f : D0Subtype P) :
    Tendsto (fun k => graphMap P (boundedClip f k)) atTop (𝓝 (graphMap P f)) := by
  change Tendsto (fun k => (value (boundedClip f k), gradClass (boundedClip f k))) atTop
    (𝓝 (value f, gradClass f))
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact tendsto_toLp_of_dominated (F := fun k => (boundedClip f k).1)
      (fun k => (boundedClip f k).2.2.1) f.2.2.1 (f.2.2.1.const_smul (2 : ℝ))
      (fun k => Eventually.of_forall fun ξ => by
        change ‖tanhClip.χ k (f.1 ξ) - f.1 ξ‖ ≤ ‖(2 : ℝ) • f.1 ξ‖
        rw [norm_smul, Real.norm_two]
        have h := norm_sub_le (tanhClip.χ k (f.1 ξ)) (f.1 ξ)
        have h' := tanhClip.abs_le k (f.1 ξ)
        simp only [Real.norm_eq_abs] at h ⊢
        linarith)
      (Eventually.of_forall fun ξ => tanhClip.tendsto_val (f.1 ξ))
  · refine tendsto_toLp_of_dominated (F := fun k => particleGrad (boundedClip f k).1)
      (fun k => (boundedClip f k).2.2.2) f.2.2.2 f.2.2.2 ?_ ?_
    · intro k
      refine Eventually.of_forall fun p => ?_
      change ‖particleGrad (tanhClip.clip k f.1) p - particleGrad f.1 p‖ ≤ ‖particleGrad f.1 p‖
      rw [particleGrad_clip]
      exact norm_smul_sub_le (tanhClip.deriv_nonneg _ _) (tanhClip.deriv_le_one _ _)
    · refine Eventually.of_forall fun p => ?_
      change Tendsto (fun k => particleGrad (tanhClip.clip k f.1) p) atTop (𝓝 (particleGrad f.1 p))
      simp_rw [particleGrad_clip]
      simpa using (tanhClip.tendsto_deriv (f.1 (GinInst.kin.move p 0))).smul_const (particleGrad f.1 p)

/-- F2 at the graph level. The bounded local smooth inputs have the same closure of value/gradient
pairs as the full finite-energy core. -/
theorem closure_boundedCoreGraph_eq (P : Measure Conf) :
    closure (graphMap P '' {f : D0Subtype P | f.1 ∈ OsadaSource.osadaBoundedCore}) =
      closure (coreGraph P : Set (Lp ℝ 2 P × Lp ℂ 2 (particleMeasure P))) := by
  apply Set.Subset.antisymm
  · exact closure_mono (Set.image_subset_range _ _)
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨f, rfl⟩
    exact isClosed_closure.mem_of_tendsto (tendsto_graphMap_boundedClip f)
      (Eventually.of_forall fun k => subset_closure
        ⟨boundedClip f k, boundedClip_mem_source f k, rfl⟩)

end

end Ginibre.Dyn.UnmarkedCore
