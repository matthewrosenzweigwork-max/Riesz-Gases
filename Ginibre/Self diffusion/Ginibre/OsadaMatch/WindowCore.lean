import Ginibre.Dyn.VanUpperForm
import Ginibre.Dyn.FormHyp
import Ginibre.Dyn.VanQG
import Ginibre.Limit.IsGinUnique
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! The fixed-window upper preform of Osada (2025), (2.8), on the Ginibre law. -/

noncomputable section

namespace Ginibre.OsadaMatch

open Ginibre.Dyn Ginibre.Static
open Filter MeasureTheory ProbabilityTheory Set Topology Metric
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Dyn.UnmarkedCore
open scoped ENNReal NNReal

abbrev H := Lp ℝ 2 mu
abbrev K := Lp ℂ 2 (particleMeasure mu)

abbrev windowBall (R : ℕ+) : Set ℂ := VanUpperForm.ball (R : ℕ)

def windowPoints (R : ℕ+) : Set (Conf × ℂ) := Prod.snd ⁻¹' windowBall R

theorem measurableSet_windowPoints (R : ℕ+) : MeasurableSet (windowPoints R) :=
  measurableSet_ball.preimage measurable_snd

abbrev windowMeasure (R : ℕ+) : Measure (Conf × ℂ) :=
  (particleMeasure mu).restrict (windowPoints R)

abbrev K_R (R : ℕ+) := Lp ℂ 2 (windowMeasure R)

/-- The pullback of the configuration sigma field by the source's interior restriction. -/
def windowLocal (R : ℕ+) (f : Conf → ℝ) : Prop :=
  Measurable[MeasurableSpace.comap
    (fun ξ : Conf => CompactCaps.restrict ξ (windowBall R) measurableSet_ball) inferInstance] f

/-- The two finite-norm conditions in (2.8), using the derivative on the window only. -/
def localWindowCore (R : ℕ+) : Set (Conf → ℝ) :=
  {f | f ∈ VanUpperForm.vanLocalCore ∧ windowLocal R f ∧ MemLp f 2 mu ∧
    MemLp (particleGrad f) 2 (windowMeasure R)}

def windowValue {R : ℕ+} (f : ↥(localWindowCore R)) : H :=
  f.property.2.2.1.toLp f.val

def windowGradient {R : ℕ+} (f : ↥(localWindowCore R)) : K_R R :=
  f.property.2.2.2.toLp (particleGrad f.val)

/-- Extend a restricted L² class by zero. -/
def zeroExtend (R : ℕ+) (g : K_R R) : K :=
  ((memLp_indicator_iff_restrict (measurableSet_windowPoints R)).2 (Lp.memLp g)).toLp
    ((windowPoints R).indicator g)

theorem zeroExtend_ae (R : ℕ+) (g : K_R R) :
    ⇑(zeroExtend R g) =ᵐ[particleMeasure mu] (windowPoints R).indicator g :=
  MemLp.coeFn_toLp _

theorem zeroExtend_isometry (R : ℕ+) : Isometry (zeroExtend R) := by
  refine Isometry.of_dist_eq fun g h => ?_
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have he : ⇑(zeroExtend R g - zeroExtend R h) =ᵐ[particleMeasure mu]
      (windowPoints R).indicator (fun p => g p - h p) := by
    filter_upwards [Lp.coeFn_sub (zeroExtend R g) (zeroExtend R h),
      zeroExtend_ae R g, zeroExtend_ae R h] with p hs hg hh
    rw [hs]
    change zeroExtend R g p - zeroExtend R h p = _
    rw [hg, hh]
    by_cases hp : p ∈ windowPoints R <;> simp [hp]
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_windowPoints R),
    eLpNorm_congr_ae (show (fun p => g p - h p) =ᵐ[windowMeasure R] ⇑(g - h) from
      (Lp.coeFn_sub g h).symm)]

theorem zeroExtend_closedEmbedding (R : ℕ+) : IsClosedEmbedding (zeroExtend R) :=
  (zeroExtend_isometry R).isClosedEmbedding

theorem isClosed_range_zeroExtend (R : ℕ+) : IsClosed (range (zeroExtend R)) :=
  (zeroExtend_closedEmbedding R).isClosed_range


/-- The zero extension also preserves the real linear structure of the gradients. -/
def zeroExtendLinear (R : ℕ+) : K_R R →ₗᵢ[ℝ] K where
  toFun := zeroExtend R
  map_add' g h := by
    apply Lp.ext
    have he := (ae_restrict_iff' (measurableSet_windowPoints R)).1 (Lp.coeFn_add g h)
    filter_upwards [zeroExtend_ae R (g + h), zeroExtend_ae R g, zeroExtend_ae R h,
      Lp.coeFn_add (zeroExtend R g) (zeroExtend R h), he] with p hsum hg hh hadd hgh
    rw [hsum, hadd]
    change (windowPoints R).indicator (g + h : K_R R) p =
      zeroExtend R g p + zeroExtend R h p
    rw [hg, hh]
    by_cases hp : p ∈ windowPoints R
    · simpa only [indicator_of_mem hp, Pi.add_apply] using hgh hp
    · simp only [indicator_of_notMem hp, add_zero]
  map_smul' c g := by
    apply Lp.ext
    have he := (ae_restrict_iff' (measurableSet_windowPoints R)).1 (Lp.coeFn_smul c g)
    filter_upwards [zeroExtend_ae R (c • g), zeroExtend_ae R g,
      Lp.coeFn_smul c (zeroExtend R g), he] with p hmul hg hcg hp₁
    change zeroExtend R (c • g) p = (c • zeroExtend R g : K) p
    rw [hmul, hcg]
    change (windowPoints R).indicator (c • g : K_R R) p = c • zeroExtend R g p
    rw [hg]
    by_cases hp : p ∈ windowPoints R
    · simpa only [indicator_of_mem hp, Pi.smul_apply] using hp₁ hp
    · simp only [indicator_of_notMem hp, smul_zero]
  norm_map' g := by
    have hz : zeroExtend R 0 = 0 := by
      apply Lp.ext
      have he := (ae_restrict_iff' (measurableSet_windowPoints R)).1 (Lp.coeFn_zero ℂ 2 (windowMeasure R))
      filter_upwards [zeroExtend_ae R 0, Lp.coeFn_zero ℂ 2 (particleMeasure mu), he]
        with p hp hq hzero
      rw [hp, hq]
      by_cases hs : p ∈ windowPoints R
      · simpa only [indicator_of_mem hs] using hzero hs
      · exact indicator_of_notMem hs _
    change ‖zeroExtend R g‖ = ‖g‖
    simpa only [hz, dist_zero_right] using (zeroExtend_isometry R).dist_eq g 0

private theorem ae_particle_atom : ∀ᵐ p ∂particleMeasure mu, 1 ≤ p.1.toMeasure {p.2} := by
  apply (Measure.ae_compProd_iff (measurableSet_atomSet.preimage
    (measurable_snd.prodMk measurable_fst))).2
  refine Eventually.of_forall fun ξ => ?_
  change ∀ᵐ z ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {z}
  refine (ae_iff.2 (measure_compl_atoms ξ)).mono fun z hz => ?_
  have hpos : 0 < ξ.toMeasure {z} := hz
  rw [← mult_cast] at hpos ⊢
  exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < mult ξ z))

private theorem particleGrad_zero_off_window {R : ℕ+} {f : Conf → ℝ}
    (hf : f ∈ VanUpperForm.vanLocalCore) (hlocal : windowLocal R f)
    (ξ : Conf) (z : ℂ) (hz : 1 ≤ ξ.toMeasure {z}) (hout : z ∉ windowBall R) :
    particleGrad f (ξ, z) = 0 := by
  classical
  have hcore : f ∈ unmarkedCore := by simpa only [VanUpperForm.vanLocalCore_eq_Csector] using hf
  have sameValue (h : ℂ) (hh : z + h ∉ windowBall R) :
      f (GinInst.kin.move (ξ, z) h) = f ξ := by
    apply (OsadaSource.measurable_comap_restrict_iff
      (K := windowBall R) measurableSet_ball).1 hlocal |>.2
    change ((eraseAt ξ z).toMeasure + Measure.dirac (z + h)).restrict (windowBall R) =
      ξ.toMeasure.restrict (windowBall R)
    conv_rhs => rw [eraseAt_add ξ z hz]
    simp only [Measure.restrict_add, restrict_dirac, ite_eq_right hh, ite_eq_right hout, add_zero]
  have hgrad := (Kinematics.hasGradientAt_grad (guard_kin_Csector hcore) (ξ, z) :
    HasGradientAt (fun h : ℂ => f (GinInst.kin.move (ξ, z) h)) (particleGrad f (ξ, z)) 0)
  have hdir (v : ℂ) (hv : 0 ≤ inner ℝ z v) : inner ℝ (particleGrad f (ξ, z)) v = 0 := by
    have hd := (hasGradientAt_iff_hasFDerivAt.mp hgrad).hasLineDerivAt v
    have ht : Tendsto (fun t : ℝ =>
        t⁻¹ • (f (GinInst.kin.move (ξ, z) (t • v)) - f (GinInst.kin.move (ξ, z) 0)))
        (𝓝[>] 0) (𝓝 (inner ℝ (particleGrad f (ξ, z)) v)) := by
      simpa only [particleGrad, zero_add, InnerProductSpace.toDual_apply_apply] using hd.tendsto_slope_zero_right
    have hzero : (fun t : ℝ =>
        t⁻¹ • (f (GinInst.kin.move (ξ, z) (t • v)) - f (GinInst.kin.move (ξ, z) 0)))
        =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
      have hnorm : ‖z‖ ≤ ‖z + t • v‖ := by
        have hsq := norm_add_sq_real z (t • v)
        rw [real_inner_smul_right] at hsq
        nlinarith [mul_nonneg ht'.le hv, sq_nonneg ‖t • v‖, norm_nonneg z,
          norm_nonneg (z + t • v)]
      have hout' : z + t • v ∉ windowBall R := by
        intro hmem
        exact hout ((mem_ball_zero_iff).2 (hnorm.trans_lt ((mem_ball_zero_iff).1 hmem)))
      rw [sameValue _ hout', sameValue 0 (by simpa only [add_zero] using hout), sub_self, smul_zero]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hzero.symm)
  let g := particleGrad f (ξ, z)
  have hg : inner ℝ g g = 0 := by
    by_cases hp : 0 ≤ inner ℝ z g
    · exact hdir g hp
    · have hn : 0 ≤ inner ℝ z (-g) := by
        rw [inner_neg_right]
        exact neg_nonneg.mpr (le_of_not_ge hp)
      have he := hdir (-g) hn
      change inner ℝ g (-g) = 0 at he
      simpa only [inner_neg_right, neg_eq_zero] using he
  exact (inner_self_eq_zero.mp hg : g = 0)

/-- On the full occurrence measure the literal local gradient is its zero-extended restriction. -/
theorem particleGrad_ae_indicator {R : ℕ+} {f : Conf → ℝ}
    (hf : f ∈ VanUpperForm.vanLocalCore) (hl : windowLocal R f) :
    (windowPoints R).indicator (particleGrad f) =ᵐ[particleMeasure mu] particleGrad f := by
  filter_upwards [ae_particle_atom] with p hp
  by_cases hs : p ∈ windowPoints R
  · exact indicator_of_mem hs _
  · rw [indicator_of_notMem hs, particleGrad_zero_off_window hf hl p.1 p.2 hp hs]

theorem mem_localWindowCore_iff {R : ℕ+} {f : Conf → ℝ} :
    f ∈ localWindowCore R ↔ f ∈ VanUpperForm.vanEnergyCore ∧ windowLocal R f := by
  rw [VanUpperForm.vanEnergyCore_eq_D0]
  constructor
  · rintro ⟨hf, hl, hv, hg⟩
    refine ⟨⟨by simpa only [VanUpperForm.vanLocalCore_eq_Csector] using hf, hv, ?_⟩, hl⟩
    exact ((memLp_indicator_iff_restrict (measurableSet_windowPoints R)).2 hg).ae_eq
      (particleGrad_ae_indicator hf hl)
  · rintro ⟨⟨hf, hv, hg⟩, hl⟩
    exact ⟨VanUpperForm.vanLocalCore_eq_Csector.symm ▸ hf, hl, hv, hg.restrict _⟩

/-- A larger ball preserves locality through the restriction-of-restriction identity. -/
theorem windowLocal_mono {R S : ℕ+} (hRS : R ≤ S) {f : Conf → ℝ} :
    windowLocal R f → windowLocal S f := by
  intro hf
  let hB : ∀ r : ℕ+, MeasurableSet (windowBall r) := fun _ => measurableSet_ball
  obtain ⟨hm, hl⟩ := (OsadaSource.measurable_comap_restrict_iff (hB R)).1 hf
  refine (OsadaSource.measurable_comap_restrict_iff (hB S)).2 ⟨hm, fun ξ η he => ?_⟩
  have hsub : windowBall R ⊆ windowBall S :=
    ball_subset_ball (Nat.cast_le.mpr (show (R : ℕ) ≤ (S : ℕ) from hRS))
  apply hl
  simpa only [Measure.restrict_restrict (hB R), inter_eq_left.2 hsub] using
    congrArg (fun m : Measure ℂ => m.restrict (windowBall R)) he

theorem localWindowCore_mono : Monotone localWindowCore := by
  intro R S hRS f hf
  obtain ⟨hfull, hlocal⟩ := mem_localWindowCore_iff.1 hf
  exact mem_localWindowCore_iff.2 ⟨hfull, windowLocal_mono hRS hlocal⟩

/-- Exhaustion by positive integer radii in (2.13). -/
theorem iUnion_localWindowCore : (⋃ R : ℕ+, localWindowCore R) = VanUpperForm.vanEnergyCore := by
  ext f
  simp only [mem_iUnion, mem_localWindowCore_iff]
  refine ⟨fun ⟨_, hf, _⟩ => hf, fun hf => ?_⟩
  obtain ⟨n, hn⟩ := hf.1.2.1
  let R : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  refine ⟨R, hf, ?_⟩
  obtain ⟨hm, hl⟩ := (OsadaSource.measurable_comap_restrict_iff
    (K := VanUpperForm.ball n) measurableSet_ball).1 hn
  refine (OsadaSource.measurable_comap_restrict_iff
    (K := windowBall R) measurableSet_ball).2 ⟨hm, fun ξ η he => ?_⟩
  have hsub : VanUpperForm.ball n ⊆ windowBall R :=
    ball_subset_ball (Nat.cast_le.mpr (Nat.le_succ n))
  apply hl
  have hb : MeasurableSet (VanUpperForm.ball n) := measurableSet_ball
  simpa only [Measure.restrict_restrict hb, inter_eq_left.2 hsub] using
    congrArg (fun m : Measure ℂ => m.restrict (VanUpperForm.ball n)) he

def fullCoreOfWindow {R : ℕ+} (f : ↥(localWindowCore R)) : D0Subtype mu :=
  ⟨f.val, by
    change f.val ∈ D0 mu
    rw [← VanUpperForm.vanEnergyCore_eq_D0]
    exact (mem_localWindowCore_iff.1 f.2).1⟩

/-- The (2.8) value class and the zero-extended window gradient are the full-core pair. -/
theorem windowPair_eq_graphMap {R : ℕ+} (f : ↥(localWindowCore R)) :
    (windowValue f, zeroExtend R (windowGradient f)) = graphMap mu (fullCoreOfWindow f) := by
  refine Prod.ext rfl ?_
  change zeroExtend R (windowGradient f) = gradClass (fullCoreOfWindow f)
  apply Lp.ext
  have he : (windowPoints R).indicator (windowGradient f) =ᵐ[particleMeasure mu]
      (windowPoints R).indicator (particleGrad f.val) := by
    refine ((ae_restrict_iff' (measurableSet_windowPoints R)).1
      (show ⇑(windowGradient f) =ᵐ[windowMeasure R] particleGrad f.val from
        MemLp.coeFn_toLp _)).mono ?_
    intro p hp
    by_cases hs : p ∈ windowPoints R
    · simpa only [indicator_of_mem hs] using hp hs
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  exact (zeroExtend_ae R _).trans (he.trans ((particleGrad_ae_indicator f.2.1 f.2.2.1).trans
    (MemLp.coeFn_toLp _).symm))


/-- The restricted occurrence measure integrates the restricted counting kernel. -/
theorem windowMeasure_eq_compProd (R : ℕ+) :
    windowMeasure R = mu ⊗ₘ confKernel.restrict (show MeasurableSet (windowBall R) from
      measurableSet_ball) := by
  have hB : MeasurableSet (windowBall R) := measurableSet_ball
  ext A hA
  change ((mu ⊗ₘ confKernel).restrict (windowPoints R)) A =
    (mu ⊗ₘ confKernel.restrict hB) A
  rw [Measure.restrict_apply hA, Measure.compProd_apply (hA.inter (measurableSet_windowPoints R)),
    Measure.compProd_apply hA]
  apply lintegral_congr
  intro ξ
  rw [Kernel.restrict_apply, Measure.restrict_apply (measurable_prodMk_left hA)]
  rfl

/-- The diagonal integral in (2.8), before assuming finite energy. -/
def windowEnergy (R : ℕ+) (f : Conf → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (VanUpperForm.windowCarré (R : ℕ) f f ξ) ∂mu

theorem windowEnergy_eq_lintegral (R : ℕ+) {f : Conf → ℝ}
    (hf : f ∈ VanUpperForm.vanLocalCore) :
    windowEnergy R f =
      ENNReal.ofReal (1 / 2) * ∫⁻ p, ‖particleGrad f p‖ₑ ^ 2 ∂windowMeasure R := by
  have hcore : f ∈ unmarkedCore := by simpa only [VanUpperForm.vanLocalCore_eq_Csector] using hf
  have hm := (particleGrad_measurable hcore).enorm.pow_const 2
  let κ := confKernel.restrict (show MeasurableSet (windowBall R) from measurableSet_ball)
  have hrow (ξ : Conf) :
      ENNReal.ofReal (VanUpperForm.windowCarré (R : ℕ) f f ξ) =
        ENNReal.ofReal (1 / 2) * ∫⁻ z, ‖particleGrad f (ξ, z)‖ₑ ^ 2 ∂κ ξ := by
    rw [VanUpperForm.windowCarré, ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (integrable_particlePair_at hcore hcore ξ).restrict
        (Eventually.of_forall fun z => real_inner_self_nonneg)]
    rw [show κ ξ = ξ.toMeasure.restrict (windowBall R) from Kernel.restrict_apply _ _ _]
    congr 1
    apply lintegral_congr
    intro z
    rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  unfold windowEnergy
  rw [windowMeasure_eq_compProd, Measure.lintegral_compProd hm]
  change (∫⁻ ξ, ENNReal.ofReal (VanUpperForm.windowCarré (R : ℕ) f f ξ) ∂mu) =
    ENNReal.ofReal (1 / 2) * ∫⁻ ξ, ∫⁻ z, ‖particleGrad f (ξ, z)‖ₑ ^ 2 ∂κ ξ ∂mu
  simp_rw [hrow]
  exact lintegral_const_mul _ (Measurable.lintegral_kernel_prod_right' (κ := κ) hm)

/-- The finite energy filter in the source and the restricted L² gradient filter agree. -/
theorem mem_localWindowCore_iff_energy {R : ℕ+} {f : Conf → ℝ} :
    f ∈ localWindowCore R ↔
      f ∈ VanUpperForm.vanLocalCore ∧ windowLocal R f ∧ MemLp f 2 mu ∧ windowEnergy R f < ⊤ := by
  have hfin (hf : f ∈ VanUpperForm.vanLocalCore) :
      MemLp (particleGrad f) 2 (windowMeasure R) ↔ windowEnergy R f < ⊤ := by
    have hcore : f ∈ unmarkedCore := by simpa only [VanUpperForm.vanLocalCore_eq_Csector] using hf
    have hmeas := (particleGrad_measurable hcore).aestronglyMeasurable (μ := windowMeasure R)
    rw [windowEnergy_eq_lintegral R hf, memLp_two_iff_integrable_sq_norm hmeas]
    rw [Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hn : AEStronglyMeasurable (fun p => ‖particleGrad f p‖ ^ 2) (windowMeasure R) :=
      (hmeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    simp only [hn, true_and]
    constructor
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    · intro h
      by_contra! ht
      have hhalf : ENNReal.ofReal (1 / 2) ≠ 0 := by positivity
      rw [top_le_iff.mp ht, ENNReal.mul_top hhalf] at h
      exact (lt_irrefl _ h)
  exact ⟨fun ⟨hf, hl, hv, hg⟩ => ⟨hf, hl, hv, (hfin hf).1 hg⟩,
    fun ⟨hf, hl, hv, hg⟩ => ⟨hf, hl, hv, (hfin hf).2 hg⟩⟩

/-- The \(L^2\) pairing of the window gradients is the integrated pairing of
source slot derivatives, with the Brownian factor of one half. -/
theorem windowGradient_pairing {R : ℕ+} (f g : ↥(localWindowCore R)) :
    (1 / 2 : ℝ) * inner ℝ (windowGradient f) (windowGradient g) =
      ∫ ξ, VanUpperForm.windowCarré (R : ℕ) f.val g.val ξ ∂mu := by
  rw [L2.inner_def]
  have h : (∫ p, inner ℝ (windowGradient f p) (windowGradient g p) ∂windowMeasure R) =
      ∫ p, inner ℝ (particleGrad f.val p) (particleGrad g.val p) ∂windowMeasure R := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp f.2.2.2.2, MemLp.coeFn_toLp g.2.2.2.2] with p hp hq
    exact congrArg₂ (inner ℝ) hp hq
  rw [h]
  have hi : Integrable (fun p => inner ℝ (particleGrad f.val p) (particleGrad g.val p))
      (windowMeasure R) :=
    (integrable_particlePair (fullCoreOfWindow f) (fullCoreOfWindow g)).restrict
  rw [windowMeasure_eq_compProd] at hi
  rw [windowMeasure_eq_compProd, Measure.integral_compProd hi, ← integral_const_mul]
  rfl

section Hypotheses

/-- The potential in [Van] (1.7), with inverse temperature two kept separate. -/
def vanPsi (z : ℂ) : EReal :=
  if z = 0 then ⊤ else ((-Real.log ‖z‖ : ℝ) : EReal)

private theorem vanPsi_ne_bot (z : ℂ) : vanPsi z ≠ ⊥ := by
  by_cases hz : z = 0 <;> simp [vanPsi, hz]

theorem two_mul_vanPsi (z : ℂ) : (2 : EReal) * vanPsi z = ginibrePsi0 z := by
  by_cases hz : z = 0
  · simp [vanPsi, ginibrePsi0, hz, EReal.mul_top_of_pos (by norm_num : (0 : EReal) < 2)]
  · simp only [vanPsi, ginibrePsi0, ite_eq_right hz]
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, ← EReal.coe_mul]
    congr 1
    ring

private theorem vanPsi_upper : UpperSemicontinuous vanPsi := by
  rw [upperSemicontinuous_iff]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [upperSemicontinuousAt_iff]
    simp [vanPsi]
  · have hlog : ContinuousAt (fun w : ℂ => -Real.log ‖w‖) z :=
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp
        continuous_norm.continuousAt).neg
    refine ((continuous_coe_real_ereal.continuousAt.comp hlog).congr ?_).upperSemicontinuousAt
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [vanPsi, hw]

/-- The pair Hamiltonian in ordered window coordinates. No one-body term occurs. -/
def vanHamiltonian {m : ℕ} (x : Fin m → ℂ) : EReal :=
  ∑ j : Fin m, ∑ k ∈ Finset.Ioi j, vanPsi (x j - x k)

private theorem sum_ne_bot {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (hu : ∀ i ∈ s, u i ≠ ⊥) : (∑ i ∈ s, u i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
    exact ⟨hu i (Finset.mem_insert_self _ _), ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))⟩

private theorem exp_neg_two_mul_sum {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (hu : ∀ i ∈ s, u i ≠ ⊥) :
    EReal.exp (-((2 : EReal) * ∑ i ∈ s, u i)) =
      ∏ i ∈ s, EReal.exp (-((2 : EReal) * u i)) := by
  classical
  have htwo : (0 : EReal) < 2 := by norm_num
  have hfin : (2 : EReal) ≠ ⊤ := by exact EReal.coe_ne_top (2 : ℝ)
  have hnonbot {a : EReal} (ha : a ≠ ⊥) : (2 : EReal) * a ≠ ⊥ := by
    induction a with
    | bot => exact (ha rfl).elim
    | coe a =>
      rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos htwo]; exact top_ne_bot
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hu' : ∀ j ∈ s, u j ≠ ⊥ := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hs := sum_ne_bot s u hu'
    rw [Finset.sum_insert hi, EReal.left_distrib_of_nonneg_of_ne_top htwo.le hfin,
      EReal.neg_add (Or.inl (hnonbot (hu i (Finset.mem_insert_self _ _))))
        (Or.inr (hnonbot hs)), sub_eq_add_neg,
      EReal.exp_add, ih hu', Finset.prod_insert hi]

private theorem exp_neg_two_mul_vanPsi (z : ℂ) :
    EReal.exp (-((2 : EReal) * vanPsi z)) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [two_mul_vanPsi]
  by_cases hz : z = 0
  · simp [hz, ginibrePsi0]
  · rw [ginibrePsi0, ite_eq_right hz, ← EReal.coe_neg, EReal.exp_coe]
    have he : -((-2 : ℝ) * Real.log ‖z‖) = (2 : ℕ) * Real.log ‖z‖ := by push_cast; ring
    rw [he, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hz)]

/-- The Boltzmann weight in (1.9) is the integrated pair density on each tuple,
including coincident coordinates and the empty tuple. -/
theorem pairBoltzmann_eq_vanHamiltonian (R : ℕ+) (m : ℕ) {x : Fin m → ℂ}
    (hx : x ∈ windowLabels (qgBall R) m) :
    VanQG.pairBoltzmann R m (ofTuple x) =
      EReal.exp (-((2 : EReal) * vanHamiltonian x)) := by
  rw [VanQG.pairBoltzmann_ofTuple R m hx, vanHamiltonian, Finite.vdm2]
  have hs (j : Fin m) : (∑ k ∈ Finset.Ioi j, vanPsi (x j - x k)) ≠ ⊥ :=
    sum_ne_bot _ _ (fun k _ => vanPsi_ne_bot _)
  rw [exp_neg_two_mul_sum _ _ (fun j _ => hs j), ENNReal.ofReal_prod_of_nonneg
    (fun j _ => Finset.prod_nonneg fun k _ => sq_nonneg ‖x j - x k‖)]
  apply Finset.prod_congr rfl
  intro j _
  rw [exp_neg_two_mul_sum _ _ (fun k _ => vanPsi_ne_bot _),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => sq_nonneg ‖x j - x k‖)]
  exact Finset.prod_congr rfl fun k _ => (exp_neg_two_mul_vanPsi _).symm


/-- Formula (1.5) for arbitrary pairwise disjoint bounded Borel windows,
in nonnegative integral form. The ordered enumeration repeats window i exactly n i times. -/
theorem ginInf_factorial_rectangles {k m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (n : Fin m → ℕ)
    (e : Fin k ≃ (Σ i, Fin (n i))) :
    (∫⁻ p in Set.pi univ (fun j => B (e j).1), ENNReal.ofReal (formCorrelation k p)) =
      ∫⁻ ξ, ENNReal.ofReal
        (Ginibre.Limit.Determine.factorialMonomial n (GinibreLimit.Moments.cntVec B ξ)) ∂mu := by
  let S := Set.pi univ (fun j => B (e j).1)
  have hS : MeasurableSet S := MeasurableSet.pi countable_univ fun j _ => hB (e j).1
  have h := GinibreLimit.lintegral_ordered_ginInf k
    (measurable_one.indicator hS : Measurable (S.indicator (1 : (Fin k → ℂ) → ℝ≥0∞)))
  change (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, S.indicator 1 (tuple ξ ι) ∂mu) = _ at h
  calc
    _ = ∫⁻ p, S.indicator (fun p => ENNReal.ofReal (formCorrelation k p)) p ∂volume :=
      (lintegral_indicator hS _).symm
    _ = ∫⁻ p, S.indicator (1 : (Fin k → ℂ) → ℝ≥0∞) p *
        GinibreLimit.ginibreDensity k p ∂volume := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ S
      · simp only [indicator_of_mem hp, Pi.one_apply, one_mul]
        rfl
      · simp only [indicator_of_notMem hp, zero_mul]
    _ = ∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, S.indicator 1 (tuple ξ ι) ∂mu := h.symm
    _ = _ := lintegral_congr fun ξ => GinibreLimit.IsGinUnique.occSum_box_eq ξ hB hb hd n e

/-- (A1)–(A3) for the Ginibre law. The correlation fields use the equivalent
ordered factorial identity. The quasi-Gibbs field uses the interior Poisson
version of Definition 1.1, and the reference potential and comparison
constant in (A3) are chosen as Ψ̂ = Ψ and c = 1. -/
structure GinibreUpperHypotheses : Prop where
  translationInvariant : ∀ a : ℂ, mu.map (formTranslate a) = mu
  infiniteMassOne : mu {ξ | ξ.toMeasure univ = ⊤} = 1
  correlations : ∀ k : ℕ, IsLocallyBoundedCorrelation mu k (formCorrelation k)
  correlationBound : ∀ k p, formCorrelation k p ≤ (Real.pi⁻¹) ^ k
  quasiGibbs : VanQG.VanCutoffQG mu
  reference : ∀ R m, VanQG.vanReference R m =
    ((VanQG.windowPoisson R).restrict
      (SectorLift.sectorSet (qgBall R) m)).withDensity (VanQG.pairBoltzmann R m)
  pairWeight : ∀ (R : ℕ+) (m : ℕ) {x : Fin m → ℂ}, x ∈ windowLabels (qgBall R) m →
    VanQG.pairBoltzmann R m (ofTuple x) = EReal.exp (-((2 : EReal) * vanHamiltonian x))
  potentialMeasurable : Measurable vanPsi
  potentialEven : ∀ z, vanPsi (-z) = vanPsi z
  potentialFiniteAway : ∀ z ≠ 0, vanPsi z < ⊤
  potentialUpper : UpperSemicontinuous vanPsi
  potentialLocallyBoundedBelow : ∀ z : ℂ, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, (C : EReal) ≤ vanPsi w
  potentialComparison : ∀ z,
    ((1 : EReal)⁻¹ * vanPsi z ≤ vanPsi z) ∧ (vanPsi z ≤ (1 : EReal) * vanPsi z)

theorem ginInf_upperHypotheses : GinibreUpperHypotheses where
  translationInvariant := ginInf_formTranslate
  infiniteMassOne := ginInf_infinite_mass_one
  correlations := ginInf_locallyBoundedCorrelation
  correlationBound := formCorrelation_le
  quasiGibbs := VanQG.ginInf_vanQuasiGibbs
  reference := VanQG.vanReference_eq_weighted_poisson
  pairWeight := pairBoltzmann_eq_vanHamiltonian
  potentialMeasurable := vanPsi_upper.measurable
  potentialEven z := by simp [vanPsi, norm_neg]
  potentialFiniteAway z hz := by
    rw [vanPsi, ite_eq_right hz]
    exact EReal.coe_lt_top _
  potentialUpper := vanPsi_upper
  potentialLocallyBoundedBelow z := by
    obtain ⟨C, hC⟩ := ginibre_potentialHypotheses.psiLocallyBoundedBelow z
    refine ⟨(1 / 2 : ℝ) * C, hC.mono fun w hw => ?_⟩
    by_cases h : w = 0
    · simp [vanPsi, h]
    · simp only [ginibrePsi0, vanPsi, ite_eq_right h, EReal.coe_le_coe_iff] at hw ⊢
      linarith
  potentialComparison z := by simp

end Hypotheses

end Ginibre.OsadaMatch
