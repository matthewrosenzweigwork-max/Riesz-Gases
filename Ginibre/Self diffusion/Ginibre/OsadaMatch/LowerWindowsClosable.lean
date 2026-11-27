import Ginibre.OsadaMatch.UpperForm
import Ginibre.Dyn.VanSup

/-! The wider fixed-window graph of Osada (2025), (2.6). -/

noncomputable section

namespace Ginibre.OsadaMatch

open Filter Function MeasureTheory ProbabilityTheory Set Topology Metric
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open Ginibre.Dyn Ginibre.Static Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.SectorLift Ginibre.Dyn.HamzaCarrier
open scoped ContDiff ENNReal NNReal

open private addExterior_eq count_eq_of_repr from Ginibre.Dyn.VanUpperForm
open private restrict_reinsert_eq from Ginibre.Dyn.SectorLift
open private measurable_gradient_family measurable_move_at from Ginibre.Dyn.UnmarkedCore

/-- The source smooth class on counting configurations, with no locality condition. -/
def dotSmooth : Set (Conf → ℝ) :=
  {f | Measurable f ∧ ∀ (R m : ℕ) (ξ : Conf),
    ContDiffOn ℝ ∞ (VanUpperForm.vanChart f R m ξ) (windowLabels (VanUpperForm.ball R) m)}

theorem vanLocalCore_subset_dotSmooth : VanUpperForm.vanLocalCore ⊆ dotSmooth :=
  fun _ hf => ⟨hf.1, fun R m ξ => by
    have he : windowLabels (VanUpperForm.ball R) m = Set.pi univ (fun _ : Fin m => VanUpperForm.ball R) := by
      ext x
      simp [windowLabels]
    rw [he]
    exact hf.2.2 R m ξ⟩

private theorem isOpen_windowLabels {B : Set ℂ} (hB : IsOpen B) (m : ℕ) :
    IsOpen (windowLabels B m) :=
  by
    rw [show windowLabels B m = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' B by
      ext x
      simp [windowLabels]]
    exact isOpen_iInter_of_finite fun i => hB.preimage (continuous_apply i)

private theorem dotChart_contDiffOn {R : ℕ+} {m : ℕ} {ζ : Conf} {f : Conf → ℝ}
    (hf : f ∈ dotSmooth) (hζ : ζ.toMeasure (windowBall R) = 0)
    (x : Fin m → ℂ) (hx : x ∈ windowLabels (windowBall R) m) :
    ContDiffOn ℝ ∞ (chart f ζ) (windowLabels (windowBall R) m) := by
  classical
  let ξ := reinsert (ζ, x)
  have hr : ξ.toMeasure.restrict (windowBall R) = (ofTuple x).toMeasure :=
    restrict_reinsert_eq measurableSet_ball ζ x hx hζ
  have he : VanUpperForm.exterior (R : ℕ) ξ = ζ := by
    apply Conf.ext
    change (ζ.toMeasure + (ofTuple x).toMeasure).restrict (windowBall R)ᶜ = ζ.toMeasure
    rw [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (by simpa using hζ)), ofTuple_toMeasure,
      Ginibre.Finite.conf, ← Measure.restrictₗ_apply, map_sum]
    simp only [Measure.restrictₗ_apply]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [restrict_dirac, ite_eq_right (show ¬ x i ∈ (windowBall R)ᶜ from not_not_intro (hx i))], add_zero]
  have ht := hf.2 (R : ℕ) m ξ
  rw [show VanUpperForm.vanChart f (R : ℕ) m ξ = chart f ζ from funext fun x => by
    unfold VanUpperForm.vanChart
    rw [ite_eq_left (count_eq_of_repr hr), he]] at ht
  exact ht

private theorem chart_fderiv_occurrence {m : ℕ} {f : Conf → ℝ}
    (ζ : Conf) (x : Fin m → ℂ) (hd : DifferentiableAt ℝ (chart f ζ) x)
    (i : Fin m) :
    slotGradient m (fderiv ℝ (chart f ζ) x) i =
      particleGrad f (reinsert (ζ, x), x i) := by
  classical
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  rw [← slotGradient_fderiv_coordinate hd i]
  have he : (fun h : ℂ => chart f ζ (x + Pi.single i h)) =
      fun h => f (GinInst.kin.move (reinsert (ζ, x), x i) h) :=
    funext fun h => congrArg f (move_eq_chart ζ x i h).symm
  rw [he]
  change _ = InnerProductSpace.toDual ℝ ℂ ((InnerProductSpace.toDual ℝ ℂ).symm _)
  exact ((InnerProductSpace.toDual ℝ ℂ).apply_symm_apply _).symm

private theorem dotMove_hasGradientAt {f : Conf → ℝ} (hf : f ∈ dotSmooth)
    (ξ : Conf) (z : ℂ) (hz : 1 ≤ ξ.toMeasure {z}) :
    HasGradientAt (fun h : ℂ => f (GinInst.kin.move (ξ, z) h)) (particleGrad f (ξ, z)) 0 := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  let B := VanUpperForm.ball n
  have hzB : z ∈ B := mem_ball_zero_iff.mpr hn
  obtain ⟨m, x, hr, hx⟩ := Ginibre.ConfSpace.exists_tuple_restrict ξ
    (S := B) measurableSet_ball isBounded_ball
  obtain ⟨i, rfl⟩ : ∃ i : Fin m, x i = z := by
    by_contra! hs
    have he := congrArg (fun μ : Measure ℂ => μ {z}) hr
    rw [Measure.restrict_apply (measurableSet_singleton _),
      Set.singleton_inter_of_mem hzB, Ginibre.Finite.conf,
      Measure.finsetSum_apply] at he
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator,
      Set.mem_singleton_iff] at he
    simp [hs] at he
    simp [he] at hz
  let ζ := VanUpperForm.exterior n ξ
  have he : Dict.addConf ζ (ofTuple x) = ξ := addExterior_eq hr
  have hchart : ContDiffAt ℝ ∞ (chart f ζ) x := by
    have h := hf.2 n m ξ
    rw [show VanUpperForm.vanChart f n m ξ = chart f ζ from
      funext fun _ => ite_eq_left (count_eq_of_repr hr)] at h
    exact h.contDiffAt ((isOpen_windowLabels isOpen_ball m).mem_nhds hx)
  have hslot : DifferentiableAt ℝ (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0 := by
    let S := ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) i
    have ha : HasFDerivAt (fun h : ℂ => x + S h) S 0 := S.hasFDerivAt.const_add x
    have hb : DifferentiableAt ℝ (chart f ζ) (x + S 0) := by
      simpa using hchart.differentiableAt (by simp)
    have hc : DifferentiableAt ℝ ((chart f ζ) ∘ fun h : ℂ => x + S h) 0 :=
      hb.comp (0 : ℂ) ha.differentiableAt
    exact hc
  have hm : (fun h : ℂ => f (GinInst.kin.move (ξ, x i) h)) =
      (fun h : ℂ => chart f ζ (x + Pi.single i h)) := by
    funext h
    rw [← he, move_eq_chart]
    rfl
  have hd : DifferentiableAt ℝ (fun h : ℂ => f (GinInst.kin.move (ξ, x i) h)) 0 := hm.symm ▸ hslot
  exact hd.hasGradientAt

/-- On the measurable occurrence set this is the short physical move derivative.
The value on the complement is set to zero. -/
def dotGrad (f : Conf → ℝ) (p : Conf × ℂ) : ℂ :=
  if 1 ≤ p.1.toMeasure {p.2} then particleGrad f p else 0

theorem measurable_dotGrad {f : Conf → ℝ} (hf : f ∈ dotSmooth) : Measurable (dotGrad f) := by
  classical
  let A := {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}}
  have hA : MeasurableSet A := measurableSet_atomSet.preimage (measurable_snd.prodMk measurable_fst)
  apply measurable_gradient_family
    (f := fun p h => A.indicator (fun p => f (GinInst.kin.move p h)) p)
  · intro h
    exact (hf.1.comp (measurable_move_at h)).indicator hA
  · rintro ⟨ξ, z⟩
    by_cases hp : 1 ≤ ξ.toMeasure {z}
    · simpa only [indicator_of_mem (show (ξ, z) ∈ A from hp), dotGrad, ite_eq_left hp] using
        dotMove_hasGradientAt hf ξ z hp
    · simpa only [indicator_of_notMem (show (ξ, z) ∉ A from hp), dotGrad, ite_eq_right hp] using
        (hasGradientAt_const (x := (0 : ℂ)) (c := (0 : ℝ)))

/-- The lower core in (2.6): only the specified window gradient must be in L². -/
def dotWindowCore (R : ℕ+) : Set (Conf → ℝ) :=
  {f | f ∈ dotSmooth ∧ MemLp f 2 mu ∧ MemLp (dotGrad f) 2 (windowMeasure R)}

def dotWindowValue {R : ℕ+} (f : ↥(dotWindowCore R)) : H := f.2.2.1.toLp f.1

def dotWindowGradient {R : ℕ+} (f : ↥(dotWindowCore R)) : K_R R :=
  f.2.2.2.toLp (dotGrad f.1)

def rawLowerWindowGraph (R : ℕ+) : Set (H × K_R R) :=
  range (fun f : ↥(dotWindowCore R) => (dotWindowValue f, dotWindowGradient f))

def lowerWindowGraph (R : ℕ+) : Set (H × K_R R) := closure (rawLowerWindowGraph R)

theorem isClosed_lowerWindowGraph (R : ℕ+) : IsClosed (lowerWindowGraph R) :=
  isClosed_closure

private theorem ae_particle_atom : ∀ᵐ p ∂particleMeasure mu, 1 ≤ p.1.toMeasure {p.2} := by
  apply (Measure.ae_compProd_iff (measurableSet_atomSet.preimage
    (measurable_snd.prodMk measurable_fst))).2
  refine Eventually.of_forall fun ξ => ?_
  change ∀ᵐ z ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {z}
  refine (ae_iff.2 (measure_compl_atoms ξ)).mono fun z hz => ?_
  have hpos : 0 < ξ.toMeasure {z} := hz
  rw [← mult_cast] at hpos ⊢
  exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < mult ξ z))

theorem dotGrad_ae_particleGrad (f : Conf → ℝ) :
    dotGrad f =ᵐ[particleMeasure mu] particleGrad f := by
  filter_upwards [ae_particle_atom] with p hp
  exact ite_eq_left hp

theorem localWindowCore_subset_dotWindowCore (R : ℕ+) : localWindowCore R ⊆ dotWindowCore R :=
  fun f hf => ⟨vanLocalCore_subset_dotSmooth hf.1, hf.2.2.1,
    hf.2.2.2.ae_eq (((dotGrad_ae_particleGrad f).filter_mono (ae_mono Measure.restrict_le_self)).symm)⟩

theorem rawUpperWindowGraph_subset_rawLowerWindowGraph (R : ℕ+) :
    rawUpperWindowGraph R ⊆ rawLowerWindowGraph R := by
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨f.1, localWindowCore_subset_dotWindowCore R f.2⟩, Prod.ext rfl ?_⟩
  apply Lp.ext
  exact (MemLp.coeFn_toLp ((localWindowCore_subset_dotWindowCore R f.2).2.2)).trans
    ((dotGrad_ae_particleGrad f.1).filter_mono (ae_mono Measure.restrict_le_self) |>.trans
      (MemLp.coeFn_toLp f.2.2.2.2).symm)

theorem upperWindowGraph_subset_lowerWindowGraph (R : ℕ+) :
    upperWindowGraph R ⊆ lowerWindowGraph R :=
  closure_mono (rawUpperWindowGraph_subset_rawLowerWindowGraph R)


open private tendsto_lp_of_measure_le from Ginibre.Dyn.Hamza
open private eLpNorm_sq tendsto_sq_integrals ae_memLp_fibre ae_tendsto_fibre_subseq
  from Ginibre.Dyn.CutoffClose
open private windowIntegral_eq_integral from Ginibre.Dyn.CutoffClose
open private continuous_weight from Ginibre.Dyn.CutoffClose

-- The cutoff is supported on the open label window. Differentiability is only
-- needed on the positive-density part of that window.
private theorem ae_slots_zero_open_reference {m : ℕ} {B : Set ℂ} (hB : IsOpen B)
    {f : ℕ → (Fin m → ℂ) → ℝ}
    (hs : ∀ n, ContDiffOn ℝ 1 (f n) (windowLabels B m)) {G : (Fin m → ℂ) → TupleL2 m}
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
    (fun n => (hs n).mono inter_subset_left) hf hd' hA h0 hlim'
  rw [← href] at hz
  filter_upwards [hz] with x hx
  calc
    G x = slotGradient m (A x) := ((slotGradient m).apply_symm_apply (G x)).symm
    _ = 0 := by rw [hx, Pi.zero_apply, map_zero]

/-- Fibre uniqueness under the two-sided comparisons of the cutoff contract. -/
private theorem ae_slots_zero_open_comparison {m : ℕ} {B : Set ℂ} (hB : IsOpen B)
    {κ : Measure (Fin m → ℂ)} {c : ℝ} (hc : 0 < c)
    (hlo : ENNReal.ofReal c⁻¹ • windowReference B m ≤ κ)
    (hhi : κ ≤ ENNReal.ofReal c • windowReference B m)
    {f : ℕ → (Fin m → ℂ) → ℝ}
    (hs : ∀ n, ContDiffOn ℝ 1 (f n) (windowLabels B m)) {G : (Fin m → ℂ) → TupleL2 m}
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
  have hz := ae_slots_zero_open_reference hB hs
    (fun n => ((hf n).smul_measure hfin).mono_measure hle)
    (fun n => ((hd n).smul_measure hfin).mono_measure hle)
    ((hG.smul_measure hfin).mono_measure hle)
    (tendsto_lp_of_measure_le hfin hle h0)
    (tendsto_lp_of_measure_le hfin hle hlim)
  exact (Measure.absolutelyContinuous_of_le_smul hhi).ae_eq hz




private def slotLift {m : ℕ} (g : Conf × ℂ → ℂ) (y : Conf × (Fin m → ℂ)) :
    TupleL2 m :=
  WithLp.toLp 2 (fun i => g (reinsert y, y.2 i))

private theorem measurable_slotLift {m : ℕ} {g : Conf × ℂ → ℂ} (hg : Measurable g) :
    Measurable (slotLift (m := m) g) :=
  (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin m => ℂ)).measurable.comp
    (measurable_pi_iff.mpr fun i =>
      hg.comp ((measurable_reinsert m).prodMk ((measurable_pi_apply i).comp measurable_snd)))

private theorem slotLift_norm_lintegral {P : Measure Conf} [IsFiniteMeasure P]
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {g : Conf × ℂ → ℂ} (hg : Measurable g) :
    (∫⁻ y, ‖slotLift g y‖ₑ ^ (2 : ℕ) ∂windowJoint P B m) =
      CutoffClose.windowIntegral P B (fun p => ‖g p‖ₑ ^ (2 : ℕ)) := by
  let s : Set (Conf × ℂ) := {p | p.2 ∈ B}
  let h : Conf × ℂ → ℝ≥0∞ := fun p => ‖g p‖ₑ ^ (2 : ℕ)
  have hs : MeasurableSet s := measurable_snd hB
  have hh : Measurable h := hg.enorm.pow_const 2
  change (∫⁻ y, ‖slotLift g y‖ₑ ^ (2 : ℕ) ∂windowJoint P B m) = ∫⁻ p in s, h p ∂particleMeasure P
  rw [← lintegral_indicator hs, particleMeasure, Measure.lintegral_compProd (hh.indicator hs)]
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
  change ‖slotLift g y‖ₑ ^ (2 : ℕ) = ∑ i : Fin m, ‖g (reinsert y, y.2 i)‖ₑ ^ (2 : ℕ)
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rfl

private theorem memLp_slotLift {P : Measure Conf} [IsFiniteMeasure P]
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {g : Conf × ℂ → ℂ} (hg : Measurable g)
    (hLp : MemLp g 2 ((particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B})) :
    MemLp (slotLift g) 2 (windowJoint P B m) := by
  have hm := (measurable_slotLift (m := m) hg).aestronglyMeasurable (μ := windowJoint P B m)
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hfin : eLpNorm g 2 ((particleMeasure P).restrict {p : Conf × ℂ | p.2 ∈ B}) ^ (2 : ℕ) ≠ ⊤ := by
    rw [pow_two]
    exact ENNReal.mul_ne_top hLp.eLpNorm_ne_top hLp.eLpNorm_ne_top
  apply hfin
  rw [eLpNorm_sq hLp.aestronglyMeasurable]
  change CutoffClose.windowIntegral P B (fun p => ‖g p‖ₑ ^ (2 : ℕ)) = ⊤
  rw [← slotLift_norm_lintegral hB hP hg, ← eLpNorm_sq hm, htop,
    ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem slotLift_sub {m : ℕ} (g h : Conf × ℂ → ℂ) :
    slotLift (m := m) (g - h) = slotLift g - slotLift h := by
  ext y i
  rfl

private theorem slotLift_dotGrad_eq {R : ℕ+} {m : ℕ} {f : Conf → ℝ}
    (hf : f ∈ dotSmooth) {ζ : Conf} (hζ : ζ.toMeasure (windowBall R) = 0)
    {x : Fin m → ℂ} (hx : x ∈ windowLabels (windowBall R) m) :
    slotLift (dotGrad f) (ζ, x) = slotGradient m (fderiv ℝ (chart f ζ) x) := by
  have hcont := (dotChart_contDiffOn hf hζ x hx).contDiffAt
    ((isOpen_windowLabels isOpen_ball m).mem_nhds hx)
  apply PiLp.ext
  intro i
  have hatom : 1 ≤ (reinsert (ζ, x)).toMeasure {x i} := by
    have hres := restrict_reinsert_eq measurableSet_ball ζ x hx hζ
    have he := congrArg (fun μ : Measure ℂ => μ {x i}) hres
    change ((reinsert (ζ, x)).toMeasure.restrict (windowBall R)) {x i} = _ at he
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem (hx i),
      ofTuple_toMeasure, Ginibre.Finite.conf, Measure.finsetSum_apply] at he
    rw [he]
    exact (by simp : 1 ≤ (Measure.dirac (x i)) {x i}).trans
      (Finset.single_le_sum (f := fun j : Fin m => (Measure.dirac (x j)) {x i})
        (fun _ _ => bot_le) (Finset.mem_univ i))
  change dotGrad f (reinsert (ζ, x), x i) = _
  rw [dotGrad, ite_eq_left hatom, chart_fderiv_occurrence ζ x (hcont.differentiableAt (by simp)) i]

private theorem ae_cutoff_dotLimit_zero {R : ℕ+} {m : ℕ} {P : Measure Conf} [IsFiniteMeasure P]
    (hPQ : P ≤ mu) (hP : P (sectorSet (windowBall R) m)ᶜ = 0)
    (hc : let B := windowBall R
      letI : Fact (MeasurableSet B) := ⟨measurableSet_ball⟩
      let J := windowJoint P B m
      letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
      ∀ᵐ ζ ∂J.fst, ∃ c : ℝ, 0 < c ∧
        ENNReal.ofReal c⁻¹ • windowReference B m ≤ J.condKernel ζ ∧
        J.condKernel ζ ≤ ENNReal.ofReal c • windowReference B m)
    (f : ℕ → ↥(dotWindowCore R))
    (hv : Tendsto (fun n => dotWindowValue (f n)) atTop (𝓝 0))
    {G : K_R R} (hg : Tendsto (fun n => dotWindowGradient (f n)) atTop (𝓝 G)) :
    (⇑G) =ᵐ[(particleMeasure P).restrict (windowPoints R)] 0 := by
  let B := windowBall R
  have hB : IsOpen B := isOpen_ball
  let _ : Fact (MeasurableSet B) := ⟨hB.measurableSet⟩
  let J := windowJoint P B m
  let lam := J.fst
  let κ := J.condKernel
  let σ := (particleMeasure P).restrict (windowPoints R)
  have hle : σ ≤ windowMeasure R := Measure.restrict_mono Subset.rfl (particleMeasure_mono hPQ)
  have hdis : lam ⊗ₘ κ = J := windowJoint_disintegrate P B m
  let v (n : ℕ) (y : Conf × (Fin m → ℂ)) := (f n).1 (reinsert y)
  let d (n : ℕ) := slotLift (m := m) (dotGrad (f n).1)
  let L := slotLift (m := m) ⇑G
  have hvm (n : ℕ) : Measurable (v n) := (f n).2.1.1.comp (measurable_reinsert m)
  have hfm (n : ℕ) := measurable_dotGrad (f n).2.1
  have hdm (n : ℕ) : Measurable (d n) := measurable_slotLift (hfm n)
  have hgm := (Lp.stronglyMeasurable G).measurable
  have hlm : Measurable L := measurable_slotLift hgm
  have hmap : J.map reinsert = P := windowJoint_map_reinsert_of_supported hB.measurableSet hP
  have hJQ : J.map reinsert ≤ mu := hmap ▸ hPQ
  have hvLp (n : ℕ) : MemLp (v n) 2 J :=
    ((f n).2.2.1.mono_measure hJQ).comp_of_map (measurable_reinsert m).aemeasurable
  have hdLp (n : ℕ) : MemLp (d n) 2 J :=
    memLp_slotLift hB.measurableSet hP (hfm n) ((f n).2.2.2.mono_measure hle)
  have hlLp : MemLp L 2 J :=
    memLp_slotLift hB.measurableSet hP hgm ((Lp.memLp G).mono_measure hle)
  have hvlim : Tendsto (fun n => eLpNorm (f n).1 2 mu) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).1)
      (fun n => (f n).2.2.1) 0 (MemLp.zero : MemLp (0 : Conf → ℝ) 2 mu)).1
      (by simpa only [dotWindowValue, MemLp.toLp_zero] using hv)
    simpa only [sub_zero] using h
  have hvSq : Tendsto (fun n => ∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_sq_integrals (fun n => (f n).2.2.1.aestronglyMeasurable)).1 hvlim)
      (fun _ => bot_le)
    intro n
    dsimp only
    rw [show (∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) = ∫⁻ ξ, ‖(f n).1 ξ‖ₑ ^ (2 : ℕ) ∂P from by
      rw [← hmap, lintegral_map ((f n).2.1.1.enorm.pow_const 2) (measurable_reinsert m)]]
    exact lintegral_mono' hPQ le_rfl
  have hdlim : Tendsto (fun n => eLpNorm (dotGrad (f n).1 - ⇑G) 2 (windowMeasure R)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (f n).2.2.2) (⇑G) (Lp.memLp G)).1
      (by rw [Lp.toLp_coeFn]; exact hg)
  have hdlim' : Tendsto (fun n => eLpNorm (dotGrad (f n).1 - ⇑G) 2 σ) atTop (𝓝 0) :=
    tendsto_lp_of_measure_le ENNReal.one_ne_top (by rwa [one_smul]) hdlim
  have hdSq : Tendsto (fun n => ∫⁻ y, ‖(d n - L) y‖ₑ ^ (2 : ℕ) ∂J) atTop (𝓝 0) := by
    have h := (tendsto_sq_integrals
      (fun n => (((f n).2.2.2.sub (Lp.memLp G)).mono_measure hle).aestronglyMeasurable)).1 hdlim'
    apply h.congr
    intro n
    have he := slotLift_norm_lintegral hB.measurableSet hP ((hfm n).sub hgm)
    rw [slotLift_sub] at he
    exact he.symm
  rw [← hdis] at hvSq hdSq
  obtain ⟨s, hs, hvs⟩ := ae_tendsto_fibre_subseq (fun n => (hvm n).enorm.pow_const 2) hvSq
  obtain ⟨t, ht, hdt⟩ := ae_tendsto_fibre_subseq
    (fun n => ((hdm (s n)).sub hlm).enorm.pow_const 2) (hdSq.comp hs)
  have hvF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => v n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hvm n) (by rw [hdis]; exact hvLp n)
  have hdF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => d n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hdm n) (by rw [hdis]; exact hdLp n)
  have hLF : ∀ᵐ a ∂lam, MemLp (fun x => L (a, x)) 2 (κ a) :=
    ae_memLp_fibre hlm (by rw [hdis]; exact hlLp)
  have hsupport : ∀ᵐ a ∂lam, ∀ᵐ x ∂κ a,
      a.toMeasure B = 0 ∧ x ∈ windowLabels B m := by
    have hset : MeasurableSet {y : Conf × (Fin m → ℂ) |
        y.1.toMeasure B = 0 ∧ y.2 ∈ windowLabels B m} :=
      (measurableSet_eq_fun ((measurable_count hB.measurableSet).comp measurable_fst)
        measurable_const).inter (measurable_snd (measurableSet_windowLabels hB.measurableSet m))
    apply (Measure.ae_compProd_iff hset).1
    rw [hdis]
    exact (ae_windowJoint P hB.measurableSet m).mono fun _ hy => ⟨hy.2, hy.1⟩
  have hz : ∀ᵐ a ∂lam, ∀ᵐ x ∂κ a, L (a, x) = 0 := by
    filter_upwards [hc, hvs, hdt, hvF, hdF, hLF, hsupport] with a ha has hat hav had hal hsupport
    obtain ⟨c, hc0, hlo, hhi⟩ := ha
    by_cases hex : ∃ x : Fin m → ℂ, a.toMeasure B = 0 ∧ x ∈ windowLabels B m
    · obtain ⟨x, hζ, hx⟩ := hex
      let j (n : ℕ) := s (t n)
      have he (n : ℕ) : (slotGradient m ∘ fderiv ℝ (chart (f n).1 a)) =ᵐ[κ a]
          fun x => d n (a, x) := by
        filter_upwards [hsupport] with y hy
        exact (slotLift_dotGrad_eq (f n).2.1 hy.1 hy.2).symm
      refine ae_slots_zero_open_comparison hB hc0 hlo hhi
        (f := fun n => chart (f (j n)).1 a)
        (fun n => (dotChart_contDiffOn (f (j n)).2.1 hζ x hx).of_le (by simp))
        (fun n => hav (j n)) (fun n => (had (j n)).ae_eq (he (j n)).symm) hal
        ((tendsto_sq_integrals (fun n => (hav (j n)).aestronglyMeasurable)).2 (has.comp ht)) ?_
      refine ((tendsto_sq_integrals
        (fun n => ((had (j n)).sub hal).aestronglyMeasurable)).2 hat).congr (fun n => ?_)
      exact eLpNorm_congr_ae ((he (j n)).fun_sub (EventuallyEq.refl _ _)).symm
    · exact hsupport.mono fun x hx => (hex ⟨x, hx⟩).elim
  have hLzero : L =ᵐ[J] 0 := by
    rw [← hdis]
    exact (Measure.ae_compProd_iff (measurableSet_eq_fun hlm measurable_const)).2 hz
  have hzero : (∫⁻ p, ‖G p‖ₑ ^ (2 : ℕ) ∂σ) = 0 := by
    change CutoffClose.windowIntegral P B (fun p => ‖G p‖ₑ ^ (2 : ℕ)) = 0
    rw [← slotLift_norm_lintegral hB.measurableSet hP hgm]
    exact lintegral_eq_zero_of_ae_eq_zero (hLzero.mono fun y hy => by
      change ‖L y‖ₑ ^ (2 : ℕ) = 0
      simp [hy])
  filter_upwards [(lintegral_eq_zero_iff (hgm.enorm.pow_const (2 : ℕ))).1 hzero] with p hp
  simpa using hp


private theorem dotGrad_add {f g : Conf → ℝ} (hf : f ∈ dotSmooth) (hg : g ∈ dotSmooth) :
    dotGrad (f + g) = dotGrad f + dotGrad g := by
  funext p
  rcases p with ⟨ξ, z⟩
  by_cases hz : 1 ≤ ξ.toMeasure {z}
  · simp only [dotGrad, ite_eq_left hz, Pi.add_apply]
    exact gradient_add_of_differentiableAt
      (hasGradientAt_iff_hasFDerivAt.mp (dotMove_hasGradientAt hf ξ z hz)).differentiableAt
      (hasGradientAt_iff_hasFDerivAt.mp (dotMove_hasGradientAt hg ξ z hz)).differentiableAt
  · simp [dotGrad, hz]

private theorem dotGrad_smul {f : Conf → ℝ} (hf : f ∈ dotSmooth) (a : ℝ) :
    dotGrad (a • f) = a • dotGrad f := by
  funext p
  rcases p with ⟨ξ, z⟩
  by_cases hz : 1 ≤ ξ.toMeasure {z}
  · simp only [dotGrad, ite_eq_left hz, Pi.smul_apply]
    exact gradient_smul_of_differentiableAt (hasGradientAt_iff_hasFDerivAt.mp
      (dotMove_hasGradientAt hf ξ z hz)).differentiableAt a
  · simp [dotGrad, hz]

private theorem dotGrad_zero : dotGrad 0 = 0 := by
  funext p
  simp [dotGrad]

private theorem dotSmooth_zero : (0 : Conf → ℝ) ∈ dotSmooth := by
  refine ⟨measurable_const, fun R m ξ => ?_⟩
  have he : VanUpperForm.vanChart 0 R m ξ = 0 := by
    funext x
    by_cases hx : ξ.toMeasure (VanUpperForm.ball R) = (m : ℝ≥0∞) <;>
      simp [VanUpperForm.vanChart, chart, hx]
  rw [he]
  exact contDiffOn_const

private theorem dotSmooth_add {f g : Conf → ℝ} (hf : f ∈ dotSmooth) (hg : g ∈ dotSmooth) :
    f + g ∈ dotSmooth := by
  refine ⟨hf.1.add hg.1, fun R m ξ => ?_⟩
  have he : VanUpperForm.vanChart (f + g) R m ξ =
      VanUpperForm.vanChart f R m ξ + VanUpperForm.vanChart g R m ξ := by
    funext x
    by_cases hx : ξ.toMeasure (VanUpperForm.ball R) = (m : ℝ≥0∞) <;>
      simp [VanUpperForm.vanChart, chart, hx]
  rw [he]
  exact (hf.2 R m ξ).add (hg.2 R m ξ)

private theorem dotSmooth_smul {f : Conf → ℝ} (hf : f ∈ dotSmooth) (a : ℝ) :
    a • f ∈ dotSmooth := by
  refine ⟨hf.1.const_smul a, fun R m ξ => ?_⟩
  have he : VanUpperForm.vanChart (a • f) R m ξ = a • VanUpperForm.vanChart f R m ξ := by
    funext x
    by_cases hx : ξ.toMeasure (VanUpperForm.ball R) = (m : ℝ≥0∞) <;>
      simp [VanUpperForm.vanChart, chart, hx]
  rw [he]
  exact contDiffOn_const.smul (hf.2 R m ξ)

/-- The literal pregraph of the wider window, as a real submodule. -/
def rawLowerWindowSubmodule (R : ℕ+) : Submodule ℝ (H × K_R R) where
  carrier := rawLowerWindowGraph R
  zero_mem' := by
    have hg : MemLp (dotGrad 0) 2 (windowMeasure R) := by rw [dotGrad_zero]; exact MemLp.zero
    let f : ↥(dotWindowCore R) := ⟨0, dotSmooth_zero, MemLp.zero, hg⟩
    refine ⟨f, Prod.ext (MemLp.toLp_zero (MemLp.zero : MemLp (0 : Conf → ℝ) 2 mu)) (Lp.ext ?_)⟩
    change ⇑(dotWindowGradient f) =ᵐ[windowMeasure R] ⇑(0 : K_R R)
    exact (MemLp.coeFn_toLp hg).trans
      (by simpa only [dotGrad_zero] using (Lp.coeFn_zero ℂ 2 (windowMeasure R)).symm)
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    have he := dotGrad_add f.2.1 g.2.1
    have hg : MemLp (dotGrad (f.1 + g.1)) 2 (windowMeasure R) := by
      rw [he]
      exact f.2.2.2.add g.2.2.2
    let fg : ↥(dotWindowCore R) :=
      ⟨f.1 + g.1, dotSmooth_add f.2.1 g.2.1, f.2.2.1.add g.2.2.1, hg⟩
    refine ⟨fg, Prod.ext (MemLp.toLp_add f.2.2.1 g.2.2.1) (Lp.ext ?_)⟩
    refine (MemLp.coeFn_toLp hg).trans ?_
    filter_upwards [MemLp.coeFn_toLp f.2.2.2, MemLp.coeFn_toLp g.2.2.2,
      Lp.coeFn_add (dotWindowGradient f) (dotWindowGradient g)] with p hf hp hs
    change dotGrad (f.1 + g.1) p = (dotWindowGradient f + dotWindowGradient g) p
    rw [he, hs, Pi.add_apply]
    change dotGrad f.1 p + dotGrad g.1 p = dotWindowGradient f p + dotWindowGradient g p
    rw [show dotWindowGradient f p = _ from hf, show dotWindowGradient g p = _ from hp]
  smul_mem' := by
    rintro a _ ⟨f, rfl⟩
    have he := dotGrad_smul f.2.1 a
    have hg : MemLp (dotGrad (a • f.1)) 2 (windowMeasure R) := by
      rw [he]
      exact f.2.2.2.const_smul a
    let fg : ↥(dotWindowCore R) := ⟨a • f.1, dotSmooth_smul f.2.1 a, f.2.2.1.const_smul a, hg⟩
    refine ⟨fg, Prod.ext (MemLp.toLp_const_smul a f.2.2.1) (Lp.ext ?_)⟩
    refine (MemLp.coeFn_toLp hg).trans ?_
    filter_upwards [MemLp.coeFn_toLp f.2.2.2,
      Lp.coeFn_smul a (dotWindowGradient f)] with p hp hs
    change dotGrad (a • f.1) p = (a • dotWindowGradient f) p
    rw [he, hs]
    change a • dotGrad f.1 p = a • dotWindowGradient f p
    rw [show dotWindowGradient f p = _ from hp]

private theorem orderedCutoff_comparable {R : ℕ+} {m k : ℕ} (P : FiniteMeasure Conf)
    (hJ : let J := windowJoint (P : Measure Conf) (windowBall R) m
          let W := windowReference (windowBall R) m
          ENNReal.ofReal (QGAssemble.lowerConstant R m k) • J.fst.prod W ≤ J ∧
            J ≤ ENNReal.ofReal (QGAssemble.upperConstant R m k) • J.fst.prod W) :
    letI : Fact (MeasurableSet (windowBall R)) := ⟨measurableSet_ball⟩
    let J := windowJoint (P : Measure Conf) (windowBall R) m
    letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
    ∀ᵐ ζ ∂J.fst, ∃ c : ℝ, 0 < c ∧
      ENNReal.ofReal c⁻¹ • windowReference (windowBall R) m ≤ J.condKernel ζ ∧
      J.condKernel ζ ≤ ENNReal.ofReal c • windowReference (windowBall R) m := by
  let B := windowBall R
  let _ : Fact (MeasurableSet B) := ⟨measurableSet_ball⟩
  let J := windowJoint (P : Measure Conf) B m
  let _ : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
  let W := windowReference B m
  let _ : IsFiniteMeasure W := (QGAssemble.reference R m).2
  let l := QGAssemble.lowerConstant R m k
  let u := QGAssemble.upperConstant R m k
  obtain ⟨hlz, huz⟩ := VanQG.orderedConstant_mass_bounds R m k
  have hW : W univ ≠ 0 := by
    intro h0
    have hz : (1 : ℝ≥0∞) ≤ ENNReal.ofReal u * W univ := huz
    rw [h0, mul_zero] at hz
    exact absurd hz (by simp)
  have hm : ENNReal.ofReal l * W univ ≤ ENNReal.ofReal u * W univ := hlz.trans huz
  have hlu : ENNReal.ofReal l ≤ ENNReal.ofReal u :=
    (ENNReal.mul_le_mul_iff_right hW (measure_ne_top W univ)).1 (by rwa [mul_comm (W univ), mul_comm (W univ)])
  have hF := QGAssemble.ae_condKernel_comparable J W hlu ENNReal.ofReal_ne_top hJ.1 hJ.2
  filter_upwards [hF] with a ha
  let c := max l⁻¹ u
  have hl := VanQG.lowerConstant_pos R m k
  have hc : 0 < c := (inv_pos.mpr hl).trans_le (le_max_left _ _)
  refine ⟨c, hc, ?_, ?_⟩
  · have hinv : c⁻¹ ≤ l := by simpa using inv_anti₀ (inv_pos.mpr hl) (le_max_left l⁻¹ u)
    exact (by gcongr : ENNReal.ofReal c⁻¹ • W ≤ ENNReal.ofReal l • W).trans ha.1
  · exact ha.2.trans (by gcongr; exact le_max_right l⁻¹ u)

/-- The wider trials need finite energy only on R. These cutoffs exhaust that very window. -/
theorem dotWindowGradient_limit_eq_zero {R : ℕ+} (f : ℕ → ↥(dotWindowCore R))
    (hv : Tendsto (fun n => dotWindowValue (f n)) atTop (𝓝 0))
    {G : K_R R} (hg : Tendsto (fun n => dotWindowGradient (f n)) atTop (𝓝 G)) : G = 0 := by
  let B := windowBall R
  have hB : MeasurableSet B := measurableSet_ball
  let F : Conf × ℂ → ℝ≥0∞ := fun p => ‖G p‖ₑ ^ (2 : ℕ)
  have hm : Measurable F := (Lp.stronglyMeasurable G).measurable.enorm.pow_const 2
  have hsector (m : ℕ) : CutoffClose.windowIntegral (mu.restrict (sectorSet B m)) B F = 0 := by
    obtain ⟨P, hmono, _, hbounds, hsup⟩ := VanQG.ginInf_orderedCutoffsAt_sup R m
    have hcut (k : ℕ) : CutoffClose.windowIntegral (P k : Measure Conf) B F = 0 := by
      have hP : (P k : Measure Conf) (sectorSet B m)ᶜ = 0 := by
        apply le_antisymm ((hbounds k).1 _ |>.trans_eq ?_) bot_le
        change (mu.restrict (sectorSet B m)) (sectorSet B m)ᶜ = 0
        rw [Measure.restrict_apply (measurableSet_sectorSet hB m).compl,
          compl_inter_self, measure_empty]
      have hPQ : (P k : Measure Conf) ≤ mu := (hbounds k).1.trans Measure.restrict_le_self
      have hz := ae_cutoff_dotLimit_zero hPQ hP (orderedCutoff_comparable (P k) (hbounds k).2) f hv hg
      exact lintegral_eq_zero_of_ae_eq_zero (hz.mono fun p hp => by simp [F, hp])
    have he : CutoffClose.windowIntegral (mu.restrict (sectorSet B m)) B F =
        ⨆ k, CutoffClose.windowIntegral (P k : Measure Conf) B F := by
      simp only [windowIntegral_eq_integral hB hm]
      exact MonoClose.lintegral_eq_iSup_of_monotone_measure hmono hsup
        ((hm.indicator (measurable_snd hB)).lintegral_kernel_prod_right')
    simp [he, hcut]
  have hzero : (∫⁻ p, F p ∂windowMeasure R) = 0 := by
    change CutoffClose.windowIntegral mu B F = 0
    rw [CutoffClose.windowIntegral_eq_iSup_sectors hB isBounded_ball hm]
    simp [hsector]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [(lintegral_eq_zero_iff hm).1 hzero] with p hp
  simpa [F] using hp

theorem lowerWindowGraph_vertical_eq_zero {R : ℕ+} {G : K_R R}
    (h : ((0 : H), G) ∈ lowerWindowGraph R) : G = 0 := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 h
  have he (n : ℕ) := hp n
  change ∀ n, ∃ f : ↥(dotWindowCore R), (dotWindowValue f, dotWindowGradient f) = p n at he
  choose f hf using he
  have heq : (fun n => (dotWindowValue (f n), dotWindowGradient (f n))) = p := funext hf
  rw [← heq] at hlim
  exact dotWindowGradient_limit_eq_zero f
    (continuous_fst.tendsto _ |>.comp hlim)
    (continuous_snd.tendsto _ |>.comp hlim)

def lowerWindowSubmodule (R : ℕ+) : Submodule ℝ (H × K_R R) :=
  (rawLowerWindowSubmodule R).topologicalClosure

theorem coe_lowerWindowSubmodule (R : ℕ+) :
    (lowerWindowSubmodule R : Set (H × K_R R)) = lowerWindowGraph R := rfl

theorem lowerWindowGraph_singleValued {R : ℕ+} {u : H} {g h : K_R R}
    (hg : (u, g) ∈ lowerWindowGraph R) (hh : (u, h) ∈ lowerWindowGraph R) : g = h := by
  have hz := (lowerWindowSubmodule R).sub_mem
    (show (u, g) ∈ lowerWindowSubmodule R from hg)
    (show (u, h) ∈ lowerWindowSubmodule R from hh)
  apply sub_eq_zero.mp
  simp only [Prod.mk_sub_mk, sub_self] at hz
  exact lowerWindowGraph_vertical_eq_zero (show (0, g - h) ∈ lowerWindowGraph R from hz)

/-- Both graphs are graphs of actual operators on the fixed value space. -/
theorem lowerWindow_partialOperator_graphs (R : ℕ+) :
    (rawLowerWindowSubmodule R).toLinearPMap.graph = rawLowerWindowSubmodule R ∧
      (lowerWindowSubmodule R).toLinearPMap.graph = lowerWindowSubmodule R := by
  have hV (x : H × K_R R) (hx : x ∈ lowerWindowSubmodule R) (h0 : x.1 = 0) : x.2 = 0 :=
    lowerWindowGraph_vertical_eq_zero (by
      have h' : x ∈ lowerWindowGraph R := hx
      simpa only [← h0, Prod.eta] using h')
  exact ⟨Submodule.toLinearPMap_graph_eq _ (fun x hx => hV x (Submodule.le_topologicalClosure _ hx)),
    Submodule.toLinearPMap_graph_eq _ hV⟩

theorem dotWindow_isClosable (R : ℕ+) : (rawLowerWindowSubmodule R).toLinearPMap.IsClosable := by
  refine ⟨(lowerWindowSubmodule R).toLinearPMap, ?_⟩
  rw [(lowerWindow_partialOperator_graphs R).1, (lowerWindow_partialOperator_graphs R).2]
  rfl


/-- The polarized lower carré at a configuration, counted with multiplicity. -/
def dotWindowCarré (R : ℕ+) (f g : Conf → ℝ) (ξ : Conf) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, inner ℝ (dotGrad f (ξ, z)) (dotGrad g (ξ, z))
    ∂(ξ.toMeasure.restrict (windowBall R))

private theorem dotChart_gradient {R : ℕ+} {m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    {f : Conf → ℝ} (hf : f ∈ dotSmooth)
    (hr : ξ.toMeasure.restrict (windowBall R) = (ofTuple x).toMeasure)
    (hx : x ∈ windowLabels (windowBall R) m) (i : Fin m) :
    gradient (fun h : ℂ => VanUpperForm.vanChart f (R : ℕ) m ξ (x + Pi.single i h)) 0 =
      dotGrad f (ξ, x i) := by
  classical
  have hatom : 1 ≤ ξ.toMeasure {x i} := by
    have he := congrArg (fun μ : Measure ℂ => μ {x i}) hr
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem (hx i),
      ofTuple_toMeasure, Ginibre.Finite.conf, Measure.finsetSum_apply] at he
    rw [he]
    exact (by simp : 1 ≤ (Measure.dirac (x i)) {x i}).trans
      (Finset.single_le_sum (f := fun j : Fin m => (Measure.dirac (x j)) {x i})
        (fun _ _ => bot_le) (Finset.mem_univ i))
  have hm := dotMove_hasGradientAt hf ξ (x i) hatom
  rw [dotGrad, ite_eq_left hatom, ← hm.gradient]
  apply congrArg (fun φ : ℂ → ℝ => gradient φ 0)
  funext h
  rw [VanUpperForm.vanChart, ite_eq_left (count_eq_of_repr hr)]
  conv_rhs => rw [← addExterior_eq hr, move_eq_chart]
  rfl

/-- Identification with the source slot carré (2.2)–(2.3), including the empty sector. -/
theorem dotWindowCarré_eq_slots {R : ℕ+} {m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    {f g : Conf → ℝ} (hf : f ∈ dotSmooth) (hg : g ∈ dotSmooth)
    (hr : ξ.toMeasure.restrict (windowBall R) = (ofTuple x).toMeasure)
    (hx : x ∈ windowLabels (windowBall R) m) :
    dotWindowCarré R f g ξ =
      (1 / 2 : ℝ) * ∑ i,
        inner ℝ
          (gradient (fun h : ℂ => VanUpperForm.vanChart f (R : ℕ) m ξ (x + Pi.single i h)) 0)
          (gradient (fun h : ℂ => VanUpperForm.vanChart g (R : ℕ) m ξ (x + Pi.single i h)) 0) := by
  classical
  simp_rw [dotChart_gradient hf hr hx, dotChart_gradient hg hr hx]
  unfold dotWindowCarré
  rw [hr, ofTuple_toMeasure, Ginibre.Finite.conf, integral_finsetSum_measure]
  · simp only [integral_dirac]
  · intro i _
    exact integrable_dirac (by simp)

theorem dotWindowEnergy_eq_lintegral (R : ℕ+) {f : Conf → ℝ} (hf : f ∈ dotSmooth) :
    (∫⁻ ξ, ENNReal.ofReal (dotWindowCarré R f f ξ) ∂mu) =
      ENNReal.ofReal (1 / 2) * ∫⁻ p, ‖dotGrad f p‖ₑ ^ (2 : ℕ) ∂windowMeasure R := by
  have hm := (measurable_dotGrad hf).enorm.pow_const (2 : ℕ)
  let κ := confKernel.restrict (show MeasurableSet (windowBall R) from measurableSet_ball)
  have hrow (ξ : Conf) :
      ENNReal.ofReal (dotWindowCarré R f f ξ) =
        ENNReal.ofReal (1 / 2) * ∫⁻ z, ‖dotGrad f (ξ, z)‖ₑ ^ (2 : ℕ) ∂κ ξ := by
    obtain ⟨m, x, hx, _⟩ := Ginibre.ConfSpace.exists_tuple_restrict ξ
      (S := windowBall R) measurableSet_ball isBounded_ball
    have hi : Integrable (fun z => inner ℝ (dotGrad f (ξ, z)) (dotGrad f (ξ, z)))
        (ξ.toMeasure.restrict (windowBall R)) := by
      rw [hx, Ginibre.Finite.conf]
      exact integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))
    rw [dotWindowCarré, ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => real_inner_self_nonneg)]
    rw [show κ ξ = ξ.toMeasure.restrict (windowBall R) from Kernel.restrict_apply _ _ _]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [windowMeasure_eq_compProd, Measure.lintegral_compProd hm]
  simp_rw [hrow]
  exact lintegral_const_mul _ (Measurable.lintegral_kernel_prod_right' (κ := κ) hm)

/-- The source finite-energy filter in (2.6), expressed before passing to L² classes. -/
theorem mem_dotWindowCore_iff_energy {R : ℕ+} {f : Conf → ℝ} :
    f ∈ dotWindowCore R ↔ f ∈ dotSmooth ∧ MemLp f 2 mu ∧
      (∫⁻ ξ, ENNReal.ofReal (dotWindowCarré R f f ξ) ∂mu) < ⊤ := by
  have hfin (hf : f ∈ dotSmooth) :
      MemLp (dotGrad f) 2 (windowMeasure R) ↔
        (∫⁻ ξ, ENNReal.ofReal (dotWindowCarré R f f ξ) ∂mu) < ⊤ := by
    have hm := (measurable_dotGrad hf).aestronglyMeasurable (μ := windowMeasure R)
    rw [dotWindowEnergy_eq_lintegral R hf, ← eLpNorm_sq hm]
    refine ⟨fun h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top h.eLpNorm_lt_top), ?_⟩
    intro h
    apply lt_top_iff_ne_top.mpr
    intro ht
    rw [ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.mul_top (by positivity : ENNReal.ofReal (1 / 2) ≠ 0)] at h
    exact (lt_irrefl _ h)
  exact ⟨fun ⟨hf, hv, hg⟩ => ⟨hf, hv, (hfin hf).1 hg⟩,
    fun ⟨hf, hv, hg⟩ => ⟨hf, hv, (hfin hf).2 hg⟩⟩

/-- On the wider source core the graph pairing is the integrated source pairing. -/
theorem dotWindowGradient_pairing {R : ℕ+} (f g : ↥(dotWindowCore R)) :
    (1 / 2 : ℝ) * inner ℝ (dotWindowGradient f) (dotWindowGradient g) =
      ∫ ξ, dotWindowCarré R f.1 g.1 ξ ∂mu := by
  rw [L2.inner_def]
  have he : (∫ p, inner ℝ (dotWindowGradient f p) (dotWindowGradient g p) ∂windowMeasure R) =
      ∫ p, inner ℝ (dotGrad f.1 p) (dotGrad g.1 p) ∂windowMeasure R := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp f.2.2.2, MemLp.coeFn_toLp g.2.2.2] with p hp hq
    exact congrArg₂ (inner ℝ) hp hq
  rw [he]
  have hi : Integrable (fun p => inner ℝ (dotGrad f.1 p) (dotGrad g.1 p)) (windowMeasure R) :=
    (integrable_congr (by
      filter_upwards [MemLp.coeFn_toLp f.2.2.2, MemLp.coeFn_toLp g.2.2.2] with p hp hq
      exact congrArg₂ (inner ℝ) hp hq : (fun p =>
        inner ℝ (dotWindowGradient f p) (dotWindowGradient g p)) =ᵐ[windowMeasure R]
          (fun p => inner ℝ (dotGrad f.1 p) (dotGrad g.1 p)))).mp
            (L2.integrable_inner (𝕜 := ℝ) (dotWindowGradient f) (dotWindowGradient g))
  rw [windowMeasure_eq_compProd] at hi
  rw [windowMeasure_eq_compProd, Measure.integral_compProd hi, ← integral_const_mul]
  rfl

end Ginibre.OsadaMatch
