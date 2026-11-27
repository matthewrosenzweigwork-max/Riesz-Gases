import Ginibre.Dyn.WindowQG
import Ginibre.Dyn.HamzaCarrier
import Ginibre.Dyn.MonoClose

/-! # Fixed-space closability of the quasi-Gibbs cutoffs -/

namespace Ginibre.Dyn.CutoffClose

open Filter MeasureTheory ProbabilityTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.SectorLift Ginibre.Dyn.HamzaCarrier
open scoped ENNReal NNReal ContDiff

noncomputable section

open private tendsto_lp_of_measure_le from Ginibre.Dyn.Hamza
open private restrict_reinsert_eq from Ginibre.Dyn.SectorLift
open private tendsto_sq_iff from Ginibre.Dyn.MonoClose

private theorem continuous_weight (m : ℕ) :
    Continuous (fun x : Fin m → ℂ => Ginibre.Finite.wt x) := by
  unfold Ginibre.Finite.wt Ginibre.Finite.vdm2
  fun_prop

private theorem ae_slotGradient_zero_reference {m : ℕ} {B : Set ℂ} (hB : IsOpen B)
    {f : ℕ → (Fin m → ℂ) → ℝ}
    (hs : ∀ n, ContDiff ℝ 1 (f n)) {G : (Fin m → ℂ) → TupleL2 m}
    (hf : ∀ n, MemLp (f n) 2 (windowReference B m))
    (hd : ∀ n, MemLp (slotGradient m ∘ fderiv ℝ (f n)) 2 (windowReference B m))
    (hG : MemLp G 2 (windowReference B m))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (windowReference B m)) atTop (𝓝 0))
    (hlim : Tendsto (fun n =>
      eLpNorm ((slotGradient m ∘ fderiv ℝ (f n)) - G) 2 (windowReference B m)) atTop (𝓝 0)) :
    G =ᵐ[windowReference B m] 0 := by
  let Ω := windowLabels B m
  let U := Ω ∩ {x | 0 < Ginibre.Finite.wt x}
  let ρ : (Fin m → ℂ) → ℝ≥0∞ := Ω.indicator (fun x => ENNReal.ofReal (Ginibre.Finite.wt x))
  let A := (slotGradient m).symm ∘ G
  have hΩ : MeasurableSet Ω := measurableSet_windowLabels hB.measurableSet m
  have hΩo : IsOpen Ω := by
    classical
    have he : Ω = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' B := by
      ext x
      simp [Ω, windowLabels]
    rw [he]
    exact isOpen_iInter_of_finite (fun i : Fin m => hB.preimage (continuous_apply i))
  have hU : IsOpen U := hΩo.inter (isOpen_lt continuous_const (continuous_weight m))
  have href : windowReference B m = volume.withDensity ρ :=
    restrict_withDensity_eq_indicator hΩ _
  have hNull : volume.withDensity ρ Uᶜ = 0 := by
    rw [withDensity_apply _ hU.measurableSet.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem hU.measurableSet.compl ?_)
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · rw [show ρ x = ENNReal.ofReal (Ginibre.Finite.wt x) from indicator_of_mem hxΩ _]
      exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt fun hx' => hx ⟨hxΩ, hx'⟩)
    · exact indicator_of_notMem hxΩ _
  have hlower : Ginibre.Dyn.Hamza.CompactLowerBound volume ρ U := by
    intro K hKU hK
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (continuous_weight m).continuousOn
      have hpos := (hKU hx).2
      refine ⟨Real.toNNReal (Ginibre.Finite.wt x), Real.toNNReal_pos.mpr hpos, ?_⟩
      refine Eventually.of_forall fun y hy => ?_
      rw [show ρ y = ENNReal.ofReal (Ginibre.Finite.wt y) from indicator_of_mem (hKU hy).1 _]
      exact ENNReal.ofReal_le_ofReal (hmin hy)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨1, by norm_num, by simp⟩
  have hA : MemLp A 2 (windowReference B m) :=
    (slotGradient m).symm.toContinuousLinearMap.comp_memLp' hG
  have hAeq : slotGradient m ∘ A = G :=
    funext fun x => (slotGradient m).apply_symm_apply (G x)
  have hd' (n : ℕ) := memLp_slotGradient_iff.mp (hd n)
  have hlim' := (tendsto_eLpNorm_slotGradient_iff hd' hA).mp (by
    change Tendsto (fun n => eLpNorm ((slotGradient m ∘ fderiv ℝ (f n)) -
      (slotGradient m ∘ A)) 2 (windowReference B m)) atTop (𝓝 0)
    rwa [hAeq])
  rw [href] at hf hd' hA h0 hlim'
  have hz := Ginibre.Dyn.HamzaWin.ae_fderiv_eq_zero_contDiffOn hU hNull hlower
    (fun n => (hs n).contDiffOn) hf hd' hA h0 hlim'
  rw [← href] at hz
  filter_upwards [hz] with x hx
  calc
    G x = slotGradient m (A x) := ((slotGradient m).apply_symm_apply (G x)).symm
    _ = 0 := by rw [hx, Pi.zero_apply, map_zero]

/-- Fibre uniqueness under the two-sided comparisons of the cutoff contract. -/
theorem ae_slotGradient_zero_of_comparison {m : ℕ} {B : Set ℂ} (hB : IsOpen B)
    {κ : Measure (Fin m → ℂ)} {c : ℝ} (hc : 0 < c)
    (hlo : ENNReal.ofReal c⁻¹ • windowReference B m ≤ κ)
    (hhi : κ ≤ ENNReal.ofReal c • windowReference B m)
    {f : ℕ → (Fin m → ℂ) → ℝ}
    (hs : ∀ n, ContDiff ℝ 1 (f n)) {G : (Fin m → ℂ) → TupleL2 m}
    (hf : ∀ n, MemLp (f n) 2 κ)
    (hd : ∀ n, MemLp (slotGradient m ∘ fderiv ℝ (f n)) 2 κ)
    (hG : MemLp G 2 κ)
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 κ) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm ((slotGradient m ∘ fderiv ℝ (f n)) - G) 2 κ)
      atTop (𝓝 0)) : G =ᵐ[κ] 0 := by
  have hle : windowReference B m ≤ ENNReal.ofReal c • κ := by
    calc
      windowReference B m =
          ENNReal.ofReal c • (ENNReal.ofReal c⁻¹ • windowReference B m) := by
        rw [smul_smul, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_smul]
      _ ≤ _ := by gcongr
  have hfin : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hz := ae_slotGradient_zero_reference hB hs
    (fun n => ((hf n).smul_measure hfin).mono_measure hle)
    (fun n => ((hd n).smul_measure hfin).mono_measure hle)
    ((hG.smul_measure hfin).mono_measure hle)
    (tendsto_lp_of_measure_le hfin hle h0)
    (tendsto_lp_of_measure_le hfin hle hlim)
  exact (Measure.absolutelyContinuous_of_le_smul hhi).ae_eq hz


private theorem eLpNorm_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h

private theorem tendsto_sq_integrals {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : ℕ → X → F} (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) ↔
      Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℕ) ∂μ) atTop (𝓝 0) := by
  constructor
  · intro ht
    have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp ht
    simp only [Function.comp_def, ENNReal.rpow_ofNat, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    simpa only [← eLpNorm_sq (hf _)] using h
  · intro ht
    have hs := ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0 |>.comp ht
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hpow (t : ℝ≥0∞) : (t ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = t := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpos, ← eLpNorm_sq (hf _),
      hpow] using hs

private theorem ae_memLp_fibre {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {lam : Measure X} [SFinite lam] {κ : Kernel X Y} [IsSFiniteKernel κ]
    {f : X × Y → F} (hf : Measurable f) (hLp : MemLp f 2 (lam ⊗ₘ κ)) :
    ∀ᵐ a ∂lam, MemLp (fun x => f (a, x)) 2 (κ a) := by
  have hm := hf.enorm.pow_const (2 : ℕ)
  have hinf : (∫⁻ a, ∫⁻ x, ‖f (a, x)‖ₑ ^ (2 : ℕ) ∂κ a ∂lam) ≠ ⊤ := by
    rw [← Measure.lintegral_compProd hm, ← eLpNorm_sq hLp.aestronglyMeasurable]
    rw [pow_two]
    exact ENNReal.mul_ne_top hLp.eLpNorm_ne_top hLp.eLpNorm_ne_top
  filter_upwards [ae_lt_top (hm.lintegral_kernel_prod_right' (κ := κ)) hinf] with a ha
  have hfa : AEStronglyMeasurable (fun x => f (a, x)) (κ a) :=
    (hf.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable
  apply lt_top_iff_ne_top.mpr
  intro htop
  apply ha.ne
  rw [← eLpNorm_sq hfa, htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem ae_tendsto_fibre_subseq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {lam : Measure X} [SFinite lam] {κ : Kernel X Y} [IsSFiniteKernel κ]
    {h : ℕ → X × Y → ℝ≥0∞} (hm : ∀ n, Measurable (h n))
    (ht : Tendsto (fun n => ∫⁻ y, h n y ∂(lam ⊗ₘ κ)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∀ᵐ a ∂lam, Tendsto (fun n => ∫⁻ x, h (s n) (a, x) ∂κ a) atTop (𝓝 0) := by
  have hsmall (j : ℕ) : ∃ N, ∀ n ≥ N,
      (∫⁻ y, h n y ∂(lam ⊗ₘ κ)) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    apply (ENNReal.tendsto_atTop_zero.1 ht)
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  choose N hN using hsmall
  let s (j : ℕ) := max (N j) j
  refine ⟨s, tendsto_atTop_mono (fun j => le_max_right (N j) j) tendsto_id, ?_⟩
  let aint (j : ℕ) (a : X) := ∫⁻ x, h (s j) (a, x) ∂κ a
  have hme (j : ℕ) : Measurable (aint j) := (hm (s j)).lintegral_kernel_prod_right'
  have hsum : (∫⁻ a, ∑' j, aint j a ∂lam) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hme j).aemeasurable)]
    apply LT.lt.ne
    calc
      ∑' j, ∫⁻ a, aint j a ∂lam ≤ ∑' j, (2⁻¹ : ℝ≥0∞) ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← Measure.lintegral_compProd (hm (s j))]
        exact hN j (s j) (le_max_left _ _)
      _ < ⊤ := by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hme) hsum] with a ha
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne


private def liftGradient {m : ℕ} (f : Conf → ℝ) (y : Conf × (Fin m → ℂ)) :
    TupleL2 m :=
  slotGradient m (fderiv ℝ (chart f y.1) y.2)

private theorem liftGradient_coordinate {m : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (y : Conf × (Fin m → ℂ)) (i : Fin m) :
    liftGradient f y i = particleGrad f (reinsert y, y.2 i) := by
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  unfold liftGradient
  rw [← slotGradient_fderiv_coordinate ((contDiff_chart hf y.1).differentiable (by simp) y.2) i]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_chart_slot hf y.1 y.2 i)).fderiv)

private theorem liftGradient_measurable {m : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    Measurable (liftGradient (m := m) f) := by
  have he : liftGradient (m := m) f = fun y =>
      WithLp.toLp 2 (fun i => particleGrad f (reinsert y, y.2 i)) := by
    funext y
    exact PiLp.ext fun i => liftGradient_coordinate hf y i
  rw [he]
  exact (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin m => ℂ)).measurable.comp (measurable_pi_iff.mpr fun i =>
    (particleGrad_measurable hf).comp ((measurable_reinsert m).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))

private theorem liftGradient_sub {P : Measure Conf} {m : ℕ} (f g : D0Subtype P) :
    liftGradient (m := m) (f - g).1 = liftGradient f.1 - liftGradient g.1 := by
  have hneg : particleGrad (-g.1) = -particleGrad g.1 := by
    simpa using particleGrad_smul g.2.1 (-1)
  have hng : -g.1 ∈ unmarkedCore := by
    simpa using smul_mem_Csector (-1) g.2.1
  have hsub : particleGrad (f - g).1 = particleGrad f.1 - particleGrad g.1 := by
    change particleGrad (f.1 - g.1) = _
    rw [sub_eq_add_neg, particleGrad_add f.2.1 hng, hneg, ← sub_eq_add_neg]
  funext y
  apply PiLp.ext
  intro i
  change liftGradient (f - g).1 y i = liftGradient f.1 y i - liftGradient g.1 y i
  rw [liftGradient_coordinate (f - g).2.1, liftGradient_coordinate f.2.1,
    liftGradient_coordinate g.2.1, hsub, Pi.sub_apply]

private theorem liftGradient_lintegral {P : Measure Conf} [IsFiniteMeasure P]
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    (∫⁻ y, ‖liftGradient f y‖ₑ ^ (2 : ℕ) ∂windowJoint P B m) =
      ∫⁻ p in {p : Conf × ℂ | p.2 ∈ B}, ‖particleGrad f p‖ₑ ^ (2 : ℕ) ∂particleMeasure P := by
  let s : Set (Conf × ℂ) := {p | p.2 ∈ B}
  let h : Conf × ℂ → ℝ≥0∞ := fun p => ‖particleGrad f p‖ₑ ^ (2 : ℕ)
  have hs : MeasurableSet s := measurable_snd hB
  have hh : Measurable h := (particleGrad_measurable hf).enorm.pow_const 2
  change (∫⁻ y, ‖liftGradient f y‖ₑ ^ (2 : ℕ) ∂windowJoint P B m) =
    ∫⁻ p in s, h p ∂particleMeasure P
  rw [← lintegral_indicator hs, particleMeasure,
    Measure.lintegral_compProd (hh.indicator hs)]
  conv_rhs => rw [← windowJoint_map_reinsert_of_supported hB hP]
  rw [lintegral_map ((hh.indicator hs).lintegral_kernel_prod_right' (κ := confKernel))
      (measurable_reinsert m)]
  apply lintegral_congr_ae
  filter_upwards [ae_windowJoint P hB m] with y hy
  have hres := restrict_reinsert_eq hB y.1 y.2 hy.1 hy.2
  have he : (fun z => s.indicator h (reinsert y, z)) =
      B.indicator (fun z => h (reinsert y, z)) := by
    funext z
    by_cases hz : z ∈ B <;> simp [s, hz]
  rw [he, lintegral_indicator hB, confKernel_apply, show reinsert y = Dict.addConf y.1
    (ofTuple y.2) from rfl, hres, ofTuple_toMeasure, Ginibre.Finite.conf, lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
  change _ = ∑ i : Fin m, ‖particleGrad f (reinsert y, y.2 i)‖ₑ ^ (2 : ℕ)
  simp_rw [← liftGradient_coordinate hf]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private theorem memLp_liftGradient {P Q : Measure Conf} [IsFiniteMeasure P] [SFinite Q]
    (hPQ : P ≤ Q) {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (hP : P (sectorSet B m)ᶜ = 0) (f : D0Subtype Q) :
    MemLp (liftGradient f.1) 2 (windowJoint P B m) := by
  have hm := (liftGradient_measurable (m := m) f.2.1).aestronglyMeasurable
    (μ := windowJoint P B m)
  have hp : MemLp (particleGrad f.1) 2
      ((particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B}) :=
    (f.2.2.2.mono_measure (particleMeasure_mono hPQ)).restrict _
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hfin : eLpNorm (particleGrad f.1) 2
      ((particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B}) ^ (2 : ℕ) ≠ ⊤ := by
    rw [pow_two]
    exact ENNReal.mul_ne_top hp.eLpNorm_ne_top hp.eLpNorm_ne_top
  apply hfin
  rw [eLpNorm_sq hp.aestronglyMeasurable, ← liftGradient_lintegral hB hP f.2.1,
    ← eLpNorm_sq hm, htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)]

private def liftGradClass {P Q : Measure Conf} [IsFiniteMeasure P] [SFinite Q]
    (hPQ : P ≤ Q) {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (hP : P (sectorSet B m)ᶜ = 0) (f : D0Subtype Q) :
    Lp (TupleL2 m) 2 (windowJoint P B m) :=
  (memLp_liftGradient hPQ hB hP f).toLp (liftGradient f.1)

private theorem liftGradClass_sub {P Q : Measure Conf} [IsFiniteMeasure P] [SFinite Q]
    (hPQ : P ≤ Q) {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (hP : P (sectorSet B m)ᶜ = 0) (f g : D0Subtype Q) :
    liftGradClass hPQ hB hP (f - g) = liftGradClass hPQ hB hP f - liftGradClass hPQ hB hP g := by
  unfold liftGradClass
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  exact EventuallyEq.of_eq (liftGradient_sub f g)

private theorem interiorEnergy_eq_norm {P Q : Measure Conf} [IsFiniteMeasure P] [SFinite Q]
    (hPQ : P ≤ Q) {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (hP : P (sectorSet B m)ᶜ = 0) (f : D0Subtype Q) :
    interiorEnergy P B f.1 f.1 = (1 / 2 : ℝ) * ‖liftGradClass hPQ hB hP f‖ ^ 2 := by
  unfold interiorEnergy
  simp_rw [real_inner_self_eq_norm_sq]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    ((particleGrad_measurable f.2.1).norm.pow_const 2).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← liftGradient_lintegral hB hP f.2.1, ← eLpNorm_sq
    (memLp_liftGradient hPQ hB hP f).aestronglyMeasurable, ENNReal.toReal_pow,
    liftGradClass, Lp.norm_toLp]


/-- Sequential closability of the sector cutoff on the fixed (L^2(Q)) value space.
The trial sequence belongs to the raw core `D0Subtype Q`. The joint filter on pairs of indices
is `atTop` on the coordinatewise order. -/
theorem seqClosable_interiorEnergy_of_comparison {P Q : Measure Conf}
    [IsFiniteMeasure P] [SFinite Q] {B : Set ℂ} (hB : IsOpen B) {m : ℕ}
    (hPQ : P ≤ Q) (hP : P (sectorSet B m)ᶜ = 0)
    (hc : letI : Fact (MeasurableSet B) := ⟨hB.measurableSet⟩
      let J := windowJoint P B m
      letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
      ∀ᵐ ζ ∂J.fst, ∃ c : ℝ, 0 < c ∧
        ENNReal.ofReal c⁻¹ • windowReference B m ≤ J.condKernel ζ ∧
        J.condKernel ζ ≤ ENNReal.ofReal c • windowReference B m)
    (f : ℕ → D0Subtype Q)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    (hCauchy : Tendsto
      (fun p : ℕ × ℕ => interiorEnergy P B (f p.1 - f p.2).1 (f p.1 - f p.2).1)
      atTop (𝓝 0)) :
    Tendsto (fun n => interiorEnergy P B (f n).1 (f n).1) atTop (𝓝 0) := by
  let _ : Fact (MeasurableSet B) := ⟨hB.measurableSet⟩
  let J := windowJoint P B m
  let lam := J.fst
  let κ := J.condKernel
  have hdis : lam ⊗ₘ κ = J := windowJoint_disintegrate P B m
  let D (n : ℕ) := liftGradClass hPQ hB.measurableSet hP (f n)
  have henergy (u : D0Subtype Q) := interiorEnergy_eq_norm hPQ hB.measurableSet hP u
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (D p.1) (D p.2) ^ 2) atTop (𝓝 0) := by
    have h := hCauchy.const_mul (2 : ℝ)
    simpa only [henergy, liftGradClass_sub, ← dist_eq_norm_sub, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_zero, D] using h
  have hC : CauchySeq D := cauchySeq_iff_tendsto_dist_atTop_0.2
    ((tendsto_sq_iff (fun _ => dist_nonneg)).1 hsq)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
  let v (n : ℕ) (y : Conf × (Fin m → ℂ)) := chart (f n).1 y.1 y.2
  let d (n : ℕ) := liftGradient (m := m) (f n).1
  have hvm (n : ℕ) : Measurable (v n) := (f n).2.1.1.comp (measurable_reinsert m)
  have hdm (n : ℕ) : Measurable (d n) := liftGradient_measurable (f n).2.1
  have hgm : Measurable (G : Conf × (Fin m → ℂ) → TupleL2 m) :=
    (Lp.stronglyMeasurable G).measurable
  have hmap : J.map reinsert = P := windowJoint_map_reinsert_of_supported hB.measurableSet hP
  have hJQ : J.map reinsert ≤ Q := hmap ▸ hPQ
  have hvLp (n : ℕ) : MemLp (v n) 2 J :=
    ((f n).2.2.1.mono_measure hJQ).comp_of_map (measurable_reinsert m).aemeasurable
  have hdLp (n : ℕ) : MemLp (d n) 2 J := memLp_liftGradient hPQ hB.measurableSet hP (f n)
  have hvlim : Tendsto (fun n => eLpNorm (f n).1 2 Q) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).1)
      (fun n => (f n).2.2.1) 0 (MemLp.zero : MemLp (0 : Conf → ℝ) 2 Q)).1
      (by simpa only [value, MemLp.toLp_zero] using hv)
    simpa only [sub_zero] using h
  have hvSq : Tendsto
      (fun n => ∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_sq_integrals (fun n => (f n).2.2.1.aestronglyMeasurable)).1 hvlim)
      (fun _ => bot_le)
    intro n
    dsimp only
    rw [show (∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) =
        ∫⁻ ξ, ‖(f n).1 ξ‖ₑ ^ (2 : ℕ) ∂P from by
      rw [← hmap, lintegral_map ((f n).2.1.1.enorm.pow_const 2) (measurable_reinsert m)]
      rfl]
    exact lintegral_mono' hPQ le_rfl
  have hdlim : Tendsto (fun n => eLpNorm (d n - ⇑G) 2 J) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' d hdLp (⇑G) (Lp.memLp G)).1 (by
      rw [Lp.toLp_coeFn]
      exact hG)
  have hdSq := (tendsto_sq_integrals
    (fun n => ((hdLp n).sub (Lp.memLp G)).aestronglyMeasurable)).1 hdlim
  rw [← hdis] at hvSq hdSq
  obtain ⟨s, hs, hvs⟩ := ae_tendsto_fibre_subseq (fun n => (hvm n).enorm.pow_const 2) hvSq
  obtain ⟨t, ht, hdts⟩ := ae_tendsto_fibre_subseq
    (fun n => ((hdm (s n)).sub hgm).enorm.pow_const 2) (hdSq.comp hs)
  have hvF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => v n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hvm n) (by rw [hdis]; exact hvLp n)
  have hdF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => d n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hdm n) (by rw [hdis]; exact hdLp n)
  have hGF : ∀ᵐ a ∂lam, MemLp (fun x => G (a, x)) 2 (κ a) :=
    ae_memLp_fibre hgm (by rw [hdis]; exact Lp.memLp G)
  have hz : ∀ᵐ a ∂lam, ∀ᵐ x ∂κ a, G (a, x) = 0 := by
    filter_upwards [hc, hvs, hdts, hvF, hdF, hGF] with a ha has hat hav had hag
    obtain ⟨c, hc0, hlo, hhi⟩ := ha
    exact ae_slotGradient_zero_of_comparison hB hc0 hlo hhi
      (f := fun n => chart (f (s (t n))).1 a)
      (fun n => (contDiff_chart (f (s (t n))).2.1 a).of_le (by simp))
      (fun n => hav (s (t n))) (fun n => had (s (t n))) hag
      ((tendsto_sq_integrals (fun n => (hav (s (t n))).aestronglyMeasurable)).2 (has.comp ht))
      ((tendsto_sq_integrals
        (fun n => ((had (s (t n))).sub hag).aestronglyMeasurable)).2 hat)
  have hzero : G = 0 := by
    apply Lp.ext
    refine (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    change (⇑G) =ᵐ[J] 0
    rw [← hdis]
    exact (Measure.ae_compProd_iff (measurableSet_eq_fun hgm measurable_const)).2 hz
  rw [hzero] at hG
  have h := (continuous_norm.tendsto (0 : Lp (TupleL2 m) 2 J)).comp hG
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    henergy, D] using (h.pow 2).const_mul (1 / 2 : ℝ)

/-- M10.5 for each cutoff of data witnessing the quasi-Gibbs hypothesis. -/
theorem seqClosable_cutoff {Q : Measure Conf} [IsProbabilityMeasure Q]
    (D : WindowQGData Q) (b m k : ℕ) (f : ℕ → D0Subtype Q)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    (hCauchy : Tendsto (fun p : ℕ × ℕ =>
      interiorEnergy (D.cutoff b m k) (qgBall (D.radius b))
        (f p.1 - f p.2).1 (f p.1 - f p.2).1) atTop (𝓝 0)) :
    Tendsto (fun n => interiorEnergy (D.cutoff b m k) (qgBall (D.radius b)) (f n).1 (f n).1)
      atTop (𝓝 0) :=
  seqClosable_interiorEnergy_of_comparison Metric.isOpen_ball (D.cutoff_le b m k)
    (D.cutoff_supported b m k) (D.comparison b m k) f hv hCauchy


/-- The nonnegative integral on the occurrence space restricted to the window. -/
def windowIntegral (P : Measure Conf) (B : Set ℂ) (H : Conf × ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p in {p : Conf × ℂ | p.2 ∈ B}, H p ∂particleMeasure P

private theorem windowIntegral_eq_integral {P : Measure Conf} [SFinite P] {B : Set ℂ}
    (hB : MeasurableSet B) {H : Conf × ℂ → ℝ≥0∞} (hH : Measurable H) :
    windowIntegral P B H =
      ∫⁻ ξ, ∫⁻ z, {p : Conf × ℂ | p.2 ∈ B}.indicator H (ξ, z) ∂confKernel ξ ∂P := by
  have hs : MeasurableSet {p : Conf × ℂ | p.2 ∈ B} := measurable_snd hB
  rw [windowIntegral, ← lintegral_indicator hs, particleMeasure]
  exact Measure.lintegral_compProd (hH.indicator hs)

/-- M10.6, first identity, for every nonnegative measurable occurrence integrand. -/
theorem windowIntegral_sector_eq_iSup_cutoff {Q : Measure Conf} [IsFiniteMeasure Q]
    (D : WindowQGData Q) (b m : ℕ) {H : Conf × ℂ → ℝ≥0∞} (hH : Measurable H) :
    windowIntegral (Q.restrict (sectorSet (qgBall (D.radius b)) m)) (qgBall (D.radius b)) H =
      ⨆ k, windowIntegral (D.cutoff b m k) (qgBall (D.radius b)) H := by
  have hB : MeasurableSet (qgBall (D.radius b)) := Metric.isOpen_ball.measurableSet
  simp only [windowIntegral_eq_integral hB hH]
  exact MonoClose.lintegral_eq_iSup_of_monotone_measure (D.cutoff_mono b m)
    (fun _ hA => D.cutoff_apply_eq_iSup b m hA)
    ((hH.indicator (measurable_snd hB)).lintegral_kernel_prod_right')

/-- M10.6, second identity, for every nonnegative measurable occurrence integrand. -/
theorem windowIntegral_eq_iSup_sectors {Q : Measure Conf} [SFinite Q] {B : Set ℂ}
    (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    {H : Conf × ℂ → ℝ≥0∞} (hH : Measurable H) :
    windowIntegral Q B H =
      ⨆ M : ℕ, ∑ m ∈ Finset.range M, windowIntegral (Q.restrict (sectorSet B m)) B H := by
  let A (m : ℕ) := sectorSet B m
  have hA (m : ℕ) : MeasurableSet (A m) := measurableSet_sectorSet hB m
  have hcover : (⋃ m, A m) = Set.univ := by
    ext ξ
    rw [Set.mem_iUnion]
    simp only [Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := ξ.count_nat B hB hbounded
    exact ⟨m, hm⟩
  have hsep : Pairwise (Disjoint on A) := by
    intro m n hne
    refine Set.disjoint_left.2 fun ξ h₁ h₂ => hne ?_
    exact_mod_cast (h₁.symm.trans h₂ : (m : ℝ≥0∞) = n)
  simp only [windowIntegral_eq_integral hB hH]
  conv_lhs => rw [← Measure.restrict_univ (μ := Q), ← hcover, lintegral_iUnion hA hsep,
    ENNReal.tsum_eq_iSup_nat]

/-- M10.6, third identity, for every nonnegative occurrence integrand. -/
theorem particleIntegral_eq_iSup_windows {Q : Measure Conf} (D : WindowQGData Q)
    (H : Conf × ℂ → ℝ≥0∞) :
    (∫⁻ p, H p ∂particleMeasure Q) = ⨆ b, windowIntegral Q (qgBall (D.radius b)) H := by
  let C (b : ℕ) : Set (Conf × ℂ) := {p | p.2 ∈ qgBall (D.radius b)}
  have hcover : (⋃ b, C b) = Set.univ := by
    ext p
    rw [Set.mem_iUnion]
    simp only [Set.mem_univ, iff_true]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖p.2‖
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_atTop.1 D.radius_tendsto) M)
    refine ⟨b, ?_⟩
    change dist p.2 0 < ((D.radius b : ℕ) : ℝ)
    rw [dist_zero_right]
    exact hM.trans_le (by exact_mod_cast hb b le_rfl)
  have hC : Monotone C := by
    intro i j hij
    apply Set.preimage_mono (f := Prod.snd)
    exact Metric.ball_subset_ball (by exact_mod_cast D.radius_strictMono.monotone hij)
  change (∫⁻ p, H p ∂particleMeasure Q) =
    ⨆ b, ∫⁻ p in C b, H p ∂particleMeasure Q
  conv_lhs => rw [← Measure.restrict_univ (μ := particleMeasure Q), ← hcover,
    setLIntegral_iUnion_of_directed H hC.directed_le]


private theorem memLp_window_particleGrad {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (hPQ : P ≤ Q) (B : Set ℂ) (f : D0Subtype Q) :
    MemLp (particleGrad f.1) 2 ((particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B}) :=
  (f.2.2.2.mono_measure (particleMeasure_mono hPQ)).restrict _

private theorem interiorEnergy_eq_half_lintegral {P : Measure Conf} {B : Set ℂ} {f : Conf → ℝ}
    (hf : f ∈ unmarkedCore) :
    interiorEnergy P B f f = (1 / 2 : ℝ) *
      (windowIntegral P B fun p => ‖particleGrad f p‖ₑ ^ (2 : ℕ)).toReal := by
  unfold interiorEnergy windowIntegral
  simp_rw [real_inner_self_eq_norm_sq]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    ((particleGrad_measurable hf).norm.pow_const 2).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem interiorEnergy_eq_half_norm {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (hPQ : P ≤ Q) (B : Set ℂ) (f : D0Subtype Q) :
    interiorEnergy P B f.1 f.1 = (1 / 2 : ℝ) *
      ‖(memLp_window_particleGrad hPQ B f).toLp (particleGrad f.1)‖ ^ 2 := by
  rw [interiorEnergy_eq_half_lintegral f.2.1, windowIntegral, ← eLpNorm_sq
    (memLp_window_particleGrad hPQ B f).aestronglyMeasurable, ENNReal.toReal_pow, Lp.norm_toLp]

private theorem ae_cutoff_gradLimit_zero {Q : Measure Conf} [IsProbabilityMeasure Q]
    (D : WindowQGData Q) (b m k : ℕ) (f : ℕ → D0Subtype Q)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    {G : Lp ℂ 2 (particleMeasure Q)}
    (hg : Tendsto (fun n => gradClass (f n)) atTop (𝓝 G)) :
    (⇑G) =ᵐ[(particleMeasure (D.cutoff b m k)).restrict
      {p : Conf × ℂ | p.2 ∈ qgBall (D.radius b)}] 0 := by
  let P : Measure Conf := D.cutoff b m k
  let B := qgBall (D.radius b)
  let μ := (particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B}
  have hPQ : P ≤ Q := D.cutoff_le b m k
  have hle : μ ≤ particleMeasure Q := Measure.restrict_le_self.trans (particleMeasure_mono hPQ)
  have hmem (u : D0Subtype Q) : MemLp (particleGrad u.1) 2 μ :=
    memLp_window_particleGrad hPQ B u
  let C (u : D0Subtype Q) := (hmem u).toLp (particleGrad u.1)
  have hG : MemLp (⇑G) 2 μ := (Lp.memLp G).mono_measure hle
  have hglobal : Tendsto (fun n => eLpNorm (particleGrad (f n).1 - ⇑G) 2 (particleMeasure Q))
      atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (f n).2.2.2) (⇑G) (Lp.memLp G)).1
      (by rw [Lp.toLp_coeFn]; exact hg)
  have hlim : Tendsto (fun n => C (f n)) atTop (𝓝 (hG.toLp (⇑G))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hmem (f n)) (⇑G) hG).2
    exact tendsto_lp_of_measure_le ENNReal.one_ne_top (by rwa [one_smul]) hglobal
  have hsub (u v : D0Subtype Q) : C (u - v) = C u - C v := by
    have hneg : particleGrad (-v.1) = -particleGrad v.1 := by
      simpa using particleGrad_smul v.2.1 (-1)
    have hng : -v.1 ∈ unmarkedCore := by simpa using smul_mem_Csector (-1) v.2.1
    have he : particleGrad (u - v).1 = particleGrad u.1 - particleGrad v.1 := by
      change particleGrad (u.1 - v.1) = _
      rw [sub_eq_add_neg, particleGrad_add u.2.1 hng, hneg, ← sub_eq_add_neg]
    dsimp only [C]
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact EventuallyEq.of_eq he
  have hC : CauchySeq (fun n => C (f n)) := hlim.cauchySeq
  have hd := cauchySeq_iff_tendsto_dist_atTop_0.1 hC
  have hE (u : D0Subtype Q) : interiorEnergy P B u.1 u.1 = (1 / 2 : ℝ) * ‖C u‖ ^ 2 :=
    interiorEnergy_eq_half_norm hPQ B u
  have hc : Tendsto
      (fun p : ℕ × ℕ => interiorEnergy P B (f p.1 - f p.2).1 (f p.1 - f p.2).1)
      atTop (𝓝 0) := by
    simpa only [hE, hsub, ← dist_eq_norm_sub, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero] using (hd.pow 2).const_mul (1 / 2 : ℝ)
  have hzeroE : Tendsto (fun n => interiorEnergy P B (f n).1 (f n).1) atTop (𝓝 0) :=
    seqClosable_cutoff D b m k f hv hc
  have hzeroSq : Tendsto (fun n => ‖C (f n)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hE, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_zero]
      using hzeroE.const_mul (2 : ℝ)
  have hzero : Tendsto (fun n => C (f n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact (tendsto_sq_iff (fun _ => norm_nonneg _)).1 hzeroSq
  have hz := tendsto_nhds_unique hlim hzero
  have he := MemLp.coeFn_toLp hG
  rw [hz] at he
  exact he.symm.trans (Lp.coeFn_zero _ _ _)

/-- Gradient uniqueness on the raw core with fixed value space (L^2(Q)), using
only the window quasi-Gibbs cutoffs. -/
theorem gradClass_limit_eq_zero {Q : Measure Conf} [IsProbabilityMeasure Q]
    (D : WindowQGData Q) (f : ℕ → D0Subtype Q)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    {G : Lp ℂ 2 (particleMeasure Q)}
    (hg : Tendsto (fun n => gradClass (f n)) atTop (𝓝 G)) : G = 0 := by
  let H (p : Conf × ℂ) : ℝ≥0∞ := ‖G p‖ₑ ^ (2 : ℕ)
  have hm : Measurable H := ((Lp.stronglyMeasurable G).measurable.enorm.pow_const 2)
  have hcut (b m k : ℕ) :
      windowIntegral (D.cutoff b m k) (qgBall (D.radius b)) H = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_cutoff_gradLimit_zero D b m k f hv hg] with p hp
    simp [H, hp]
  have hsector (b m : ℕ) :
      windowIntegral (Q.restrict (sectorSet (qgBall (D.radius b)) m)) (qgBall (D.radius b)) H = 0 := by
    simp [windowIntegral_sector_eq_iSup_cutoff D b m hm, hcut]
  have hwindow (b : ℕ) : windowIntegral Q (qgBall (D.radius b)) H = 0 := by
    rw [windowIntegral_eq_iSup_sectors (B := qgBall (D.radius b))
      Metric.isOpen_ball.measurableSet Metric.isBounded_ball hm]
    simp [hsector]
  have hfull : (∫⁻ p, H p ∂particleMeasure Q) = 0 := by
    simp [particleIntegral_eq_iSup_windows D H, hwindow]
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [(lintegral_eq_zero_iff hm).1 hfull] with p hp
  simpa [H] using hp

/-- The M10.6 sequential closability criterion for the full unmarked energy. -/
theorem seqClosable_E0 {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) (f : ℕ → D0Subtype Q)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    (hc : Tendsto (fun p : ℕ × ℕ => E0 Q (f p.1 - f p.2).1 (f p.1 - f p.2).1)
      atTop (𝓝 0)) : Tendsto (fun n => E0 Q (f n).1 (f n).1) atTop (𝓝 0) := by
  obtain ⟨D⟩ := hQG
  have hsub (u v : D0Subtype Q) : gradClass (u - v) = gradClass u - gradClass v :=
    (gradLinear Q).map_sub u v
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (gradClass (f p.1)) (gradClass (f p.2)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [E0_self, hsub, ← dist_eq_norm_sub, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_zero] using hc.const_mul (2 : ℝ)
  have hC : CauchySeq (fun n => gradClass (f n)) := cauchySeq_iff_tendsto_dist_atTop_0.2
    ((tendsto_sq_iff (fun _ => dist_nonneg)).1 hsq)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
  rw [gradClass_limit_eq_zero D f hv hG] at hG
  have hn := (continuous_norm.tendsto (0 : Lp ℂ 2 (particleMeasure Q))).comp hG
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    E0_self] using (hn.pow 2).const_mul (1 / 2 : ℝ)

/-- The vertical test for the closure of the unmarked graph, conditional on dB1. -/
theorem coreGraph_closure_vertical_eq_zero {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) {G : Lp ℂ 2 (particleMeasure Q)}
    (hG : ((0 : Lp ℝ 2 Q), G) ∈ (coreGraph Q).topologicalClosure) : G = 0 := by
  obtain ⟨D⟩ := hQG
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 hG
  have hex (n : ℕ) : ∃ v : D0Subtype Q, graphMap Q v = u n :=
    LinearMap.mem_range.1 (hu n)
  choose f hf using hex
  have he : graphMap Q ∘ f = u := funext hf
  have h := ht
  rw [← he] at h
  exact gradClass_limit_eq_zero D f (continuous_fst.tendsto _ |>.comp h)
    (continuous_snd.tendsto _ |>.comp h)

/-- Both submodules are the actual graphs of their associated partial operators. -/
theorem unmarked_partialOperator_graphs {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) :
    (coreGraph Q).toLinearPMap.graph = coreGraph Q ∧
      (coreGraph Q).topologicalClosure.toLinearPMap.graph = (coreGraph Q).topologicalClosure := by
  have hV (x : Lp ℝ 2 Q × Lp ℂ 2 (particleMeasure Q))
      (hx : x ∈ (coreGraph Q).topologicalClosure) (h0 : x.1 = 0) : x.2 = 0 := by
    exact coreGraph_closure_vertical_eq_zero hQG (by simpa only [← h0, Prod.eta] using hx)
  have hraw : ∀ x ∈ coreGraph Q, x.1 = 0 → x.2 = 0 := fun x hx =>
    hV x (Submodule.le_topologicalClosure _ hx)
  exact ⟨Submodule.toLinearPMap_graph_eq _ hraw, Submodule.toLinearPMap_graph_eq _ hV⟩

/-- The raw gradient operator is closable on the fixed value space under dB1.
Density of the value domain is independent of this closability statement. -/
theorem unmarked_isClosable {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) :
    (coreGraph Q).toLinearPMap.IsClosable := by
  obtain ⟨hraw, hclosed⟩ := unmarked_partialOperator_graphs hQG
  refine ⟨(coreGraph Q).topologicalClosure.toLinearPMap, ?_⟩
  rw [hraw, hclosed]

/-- The Ginibre M.1.0 endpoint in dependency form. -/
theorem ginInf_unmarked_isClosable
    (hQG : GinibreWindowQG (GinibreLimit.ginInf : Measure Conf)) :
    (coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.IsClosable :=
  unmarked_isClosable hQG

private def energyIntegrand (f : Conf → ℝ) (p : Conf × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * ‖particleGrad f p‖ₑ ^ (2 : ℕ)

private theorem energyIntegrand_measurable {f : Conf → ℝ} (hf : f ∈ unmarkedCore) :
    Measurable (energyIntegrand f) :=
  ((particleGrad_measurable hf).enorm.pow_const 2).const_mul _

private theorem windowIntegral_energy_toReal {P : Measure Conf} (B : Set ℂ) {f : Conf → ℝ}
    (hf : f ∈ unmarkedCore) :
    (windowIntegral P B (energyIntegrand f)).toReal = interiorEnergy P B f f := by
  rw [interiorEnergy_eq_half_lintegral hf]
  simp only [windowIntegral, energyIntegrand]
  rw [lintegral_const_mul _ ((particleGrad_measurable hf).enorm.pow_const 2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem windowIntegral_energy_ne_top {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (hPQ : P ≤ Q) (B : Set ℂ) (f : D0Subtype Q) :
    windowIntegral P B (energyIntegrand f.1) ≠ ⊤ := by
  have hg := memLp_window_particleGrad hPQ B f
  simp only [windowIntegral, energyIntegrand]
  rw [lintegral_const_mul _ ((particleGrad_measurable f.2.1).enorm.pow_const 2),
    ← eLpNorm_sq hg.aestronglyMeasurable,
    pow_two]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hg.eLpNorm_ne_top hg.eLpNorm_ne_top)

/-- The first M10.6 identity in real energy units, including the factor (1/2). -/
theorem interiorEnergy_sector_eq_iSup_cutoff {Q : Measure Conf} [IsFiniteMeasure Q]
    (D : WindowQGData Q) (b m : ℕ) (f : D0Subtype Q) :
    interiorEnergy (Q.restrict (sectorSet (qgBall (D.radius b)) m))
      (qgBall (D.radius b)) f.1 f.1 =
        ⨆ k, interiorEnergy (D.cutoff b m k) (qgBall (D.radius b)) f.1 f.1 := by
  simp_rw [← windowIntegral_energy_toReal _ f.2.1]
  rw [windowIntegral_sector_eq_iSup_cutoff D b m (energyIntegrand_measurable f.2.1),
    ENNReal.toReal_iSup (fun k => windowIntegral_energy_ne_top (D.cutoff_le b m k) _ f)]

/-- The second M10.6 identity in real energy units. -/
theorem interiorEnergy_eq_iSup_sectors {Q : Measure Conf} [SFinite Q]
    {B : Set ℂ} (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B) (f : D0Subtype Q) :
    interiorEnergy Q B f.1 f.1 =
      ⨆ M : ℕ, ∑ m ∈ Finset.range M, interiorEnergy (Q.restrict (sectorSet B m)) B f.1 f.1 := by
  simp_rw [← windowIntegral_energy_toReal _ f.2.1]
  rw [windowIntegral_eq_iSup_sectors hB hbounded (energyIntegrand_measurable f.2.1)]
  have hfin (m : ℕ) : windowIntegral (Q.restrict (sectorSet B m)) B
      (energyIntegrand f.1) ≠ ⊤ := windowIntegral_energy_ne_top Measure.restrict_le_self B f
  have hs (M : ℕ) : (∑ m ∈ Finset.range M,
      windowIntegral (Q.restrict (sectorSet B m)) B (energyIntegrand f.1)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun m _ => hfin m)
  rw [ENNReal.toReal_iSup hs]
  exact iSup_congr fun _ => ENNReal.toReal_sum (fun m _ => hfin m)

/-- The third M10.6 identity in real energy units. -/
theorem E0_eq_iSup_windows {Q : Measure Conf} [SFinite Q] (D : WindowQGData Q)
    (f : D0Subtype Q) :
    E0 Q f.1 f.1 = ⨆ b, interiorEnergy Q (qgBall (D.radius b)) f.1 f.1 := by
  have hu : E0 Q f.1 f.1 = interiorEnergy Q Set.univ f.1 f.1 := by
    have he : {p : Conf × ℂ | p.2 ∈ (Set.univ : Set ℂ)} = Set.univ := by ext; simp
    rw [interiorEnergy, he, Measure.restrict_univ, E0]
  rw [hu]
  simp_rw [← windowIntegral_energy_toReal _ f.2.1]
  have hwhole : windowIntegral Q Set.univ (energyIntegrand f.1) =
      ∫⁻ p, energyIntegrand f.1 p ∂particleMeasure Q := by simp [windowIntegral]
  rw [hwhole, particleIntegral_eq_iSup_windows D,
    ENNReal.toReal_iSup (fun _ => windowIntegral_energy_ne_top le_rfl _ f)]

end
end Ginibre.Dyn.CutoffClose
