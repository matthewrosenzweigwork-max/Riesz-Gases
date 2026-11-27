import Ginibre.Dyn.UnmarkedCore
import Ginibre.Conf.Polish
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Smooth configuration cylinders are dense in the unmarked value space.

The first intensity bound gives finite energy for bounded smooth cylinders. A countable
family of smooth statistics determines the configuration. Smooth approximations of its
cylinder indicators then determine the signed measure associated to an orthogonal vector.
-/

namespace Ginibre.Dyn.UnmarkedDense

open Filter MeasureTheory ProbabilityTheory Set Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibreLimit
open Ginibre.Dyn.UnmarkedCore
open scoped ContDiff ENNReal Topology CompactlySupported

noncomputable section

/-- Smooth compactly supported planar tests for additive configuration statistics. -/
abbrev Test := {h : C_c(ℂ, ℝ) // ContDiff ℝ ∞ (h : ℂ → ℝ)}

private theorem stat_mem_core (h : Test) : (fun ξ : Conf => ξ.stat h.1) ∈ unmarkedCore := by
  obtain ⟨R, hR⟩ := h.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  refine ⟨measurable_stat h.1, ⟨R, ?_⟩, ?_⟩
  · intro η ξ he
    have hz : ∀ z ∉ Metric.ball (0 : ℂ) R, h.1 z = 0 :=
      fun z hz => notMem_support.mp fun hs => hz (hR (subset_tsupport _ hs))
    change (∫ z, h.1 z ∂η.toMeasure) = ∫ z, h.1 z ∂ξ.toMeasure
    calc
      _ = ∫ z in Metric.ball (0 : ℂ) R, h.1 z ∂η.toMeasure :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ = ∫ z in Metric.ball (0 : ℂ) R, h.1 z ∂ξ.toMeasure := by rw [he]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hz
  · intro n
    simp_rw [stat_ofTuple]
    exact ContDiff.sum fun j _ => h.2.comp (contDiff_apply ℝ ℂ j)

private theorem particleGrad_stat (h : Test) (p : Conf × ℂ) :
    particleGrad (fun ξ => ξ.stat h.1) p = gradient (h.1 : ℂ → ℝ) p.2 := by
  have he : (fun a : ℂ => (GinInst.kin.move p a).stat h.1) =
      fun a => (eraseAt p.1 p.2).stat h.1 + h.1 (p.2 + a) := by
    funext a
    change (∫ z, h.1 z ∂((eraseAt p.1 p.2).toMeasure + Measure.dirac (p.2 + a))) =
      (∫ z, h.1 z ∂(eraseAt p.1 p.2).toMeasure) + h.1 (p.2 + a)
    rw [integral_add_measure (f := h.1) ((eraseAt p.1 p.2).integrable h.1)
      (integrable_dirac (by simp)), integral_dirac]
  have hg : HasFDerivAt (h.1 : ℂ → ℝ) (fderiv ℝ (h.1 : ℂ → ℝ) p.2) (p.2 + 0) := by
    simpa using (h.2.differentiable (by simp) p.2).hasFDerivAt
  have hh := (hg.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add p.2)).const_add
    ((eraseAt p.1 p.2).stat h.1)
  rw [particleGrad, Kinematics.grad, he]
  exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [gradient, Function.comp_def] using hh)).gradient

private theorem hasCompactSupport_grad (h : Test) : HasCompactSupport (gradient (h.1 : ℂ → ℝ)) :=
  (h.1.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)

private theorem continuous_grad (h : Test) : Continuous (gradient (h.1 : ℂ → ℝ)) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (h.2.continuous_fderiv (by simp))

private theorem particleMeasure_window_ne_top {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    particleMeasure mu (univ ×ˢ B) ≠ ⊤ := by
  rw [particleMeasure, Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
  exact ((lintegral_count_ginInf_le hb).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.measure_lt_top)).ne

private theorem memLp_particleGrad_stat (h : Test) :
    MemLp (particleGrad (fun ξ => ξ.stat h.1)) 2 (particleMeasure mu) := by
  let G := gradient (h.1 : ℂ → ℝ)
  let B := tsupport G
  have hB : IsCompact B := (hasCompactSupport_grad h).isCompact
  have hmB : MeasurableSet (univ ×ˢ B : Set (Conf × ℂ)) :=
    MeasurableSet.univ.prod hB.isClosed.measurableSet
  obtain ⟨C, hC⟩ := (hasCompactSupport_grad h).exists_bound_of_continuous (continuous_grad h)
  refine (memLp_indicator_const 2 hmB C (Or.inr
    (particleMeasure_window_ne_top hB.isClosed.measurableSet hB.isBounded))).of_le
      (particleGrad_measurable (stat_mem_core h)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [particleGrad_stat]
  change ‖G p.2‖ ≤ ‖(univ ×ˢ B : Set (Conf × ℂ)).indicator (fun _ => C) p‖
  by_cases hp : p.2 ∈ B
  · have hp' : p ∈ (univ ×ˢ B : Set (Conf × ℂ)) := ⟨mem_univ _, hp⟩
    rw [indicator_of_mem hp']
    exact (hC p.2).trans (le_abs_self C)
  · have hp' : p ∉ (univ ×ˢ B : Set (Conf × ℂ)) := fun h => hp h.2
    have hz : G p.2 = 0 := notMem_support.mp (fun h => hp (subset_tsupport _ h))
    rw [indicator_of_notMem hp', hz]
    simp

/-- A compactly supported smooth function of one smooth planar statistic has finite energy. -/
theorem scalarCylinder_mem_D0 (h : Test) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (fun ξ : Conf => φ (ξ.stat h.1)) ∈ D0 mu := by
  have hbase := stat_mem_core h
  have hf : (fun ξ : Conf => φ (ξ.stat h.1)) ∈ unmarkedCore := by
    obtain ⟨R, hR⟩ := hbase.2.1
    exact ⟨hφ.continuous.measurable.comp hbase.1,
      ⟨R, fun ξ η he => congrArg φ (hR ξ η he)⟩,
      fun n => hφ.comp (hbase.2.2 n)⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  refine ⟨hf, (memLp_const C).of_le hf.1.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (hC _).trans (le_abs_self C)), ?_⟩
  let a : Conf × ℂ → ℝ := fun p => deriv φ ((GinInst.kin.move p 0).stat h.1)
  have ha (p : Conf × ℂ) :
      particleGrad (fun ξ => φ (ξ.stat h.1)) p = a p • particleGrad (fun ξ => ξ.stat h.1) p :=
    gradient_comp_hasDerivAt ((guard_kin_Csector hbase).2 p)
      ((hφ.differentiable (by simp) _).hasDerivAt)
  obtain ⟨D, hD⟩ := hc.deriv.exists_bound_of_continuous (hφ.continuous_deriv (by simp))
  refine ((memLp_particleGrad_stat h).const_smul D).of_le
    (particleGrad_measurable hf).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [ha, Pi.smul_apply, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hD _ |>.trans (le_abs_self D)) (norm_nonneg _)

private theorem particleGrad_mul {f g : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (hg : g ∈ unmarkedCore) (p : Conf × ℂ) :
    particleGrad (f * g) p =
      g (GinInst.kin.move p 0) • particleGrad f p + f (GinInst.kin.move p 0) • particleGrad g p := by
  unfold particleGrad Kinematics.grad
  change gradient
    ((fun t : ℂ => f (GinInst.kin.move p t)) * (fun t : ℂ => g (GinInst.kin.move p t))) 0 = _
  unfold gradient
  rw [fderiv_mul ((guard_kin_Csector hf).2 p) ((guard_kin_Csector hg).2 p),
    map_add, map_smul, map_smul]
  exact add_comm _ _

private theorem mul_mem_D0_bounded {f g : Conf → ℝ} (hf : f ∈ D0 mu) (hg : g ∈ D0 mu)
    (hfB : ∀ ξ, ‖f ξ‖ ≤ 1) (hgB : ∀ ξ, ‖g ξ‖ ≤ 1) : f * g ∈ D0 mu := by
  have hcore : f * g ∈ unmarkedCore := by
    obtain ⟨R, hR⟩ := hf.1.2.1
    obtain ⟨S, hS⟩ := hg.1.2.1
    refine ⟨hf.1.1.mul hg.1.1, ⟨max R S, ?_⟩, fun n => (hf.1.2.2 n).mul (hg.1.2.2 n)⟩
    intro ξ η h
    exact congrArg₂ (· * ·) (hR.mono (le_max_left _ _) ξ η h) (hS.mono (le_max_right _ _) ξ η h)
  refine ⟨hcore, (memLp_const (1 : ℝ)).of_le hcore.1.aestronglyMeasurable
      (Eventually.of_forall ?_), ?_⟩
  · intro ξ
    rw [Pi.mul_apply, norm_mul, norm_one]
    simpa only [one_mul] using mul_le_mul (hfB ξ) (hgB ξ) (norm_nonneg _) zero_le_one
  refine (hf.2.2.norm.add hg.2.2.norm).of_le (particleGrad_measurable hcore).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  simp only [particleGrad_mul hf.1 hg.1, Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hgB _))
    (mul_le_of_le_one_left (norm_nonneg _) (hfB _))

private theorem one_mem_D0 : (1 : Conf → ℝ) ∈ D0 mu := by
  have hc : (1 : Conf → ℝ) ∈ unmarkedCore :=
    ⟨measurable_const, ⟨1, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩
  refine ⟨hc, memLp_const 1, ?_⟩
  have hzero : particleGrad (1 : Conf → ℝ) = 0 := by
    funext p
    exact gradient_fun_const _ _
  rw [hzero]
  exact MemLp.zero

private theorem prod_mem_D0 {ι : Type*} (s : Finset ι) (f : ι → Conf → ℝ)
    (hf : ∀ i ∈ s, f i ∈ D0 mu) (hb : ∀ i ∈ s, ∀ ξ, ‖f i ξ‖ ≤ 1) :
    (∏ i ∈ s, f i) ∈ D0 mu ∧ ∀ ξ, ‖(∏ i ∈ s, f i) ξ‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_D0
  | @insert i s hi ih =>
    obtain ⟨hm, hbm⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi]
    exact ⟨mul_mem_D0_bounded (hf i (Finset.mem_insert_self _ _)) hm
      (hb i (Finset.mem_insert_self _ _)) hbm, fun ξ => by
        simpa only [Pi.mul_apply, norm_mul, mul_one] using
          mul_le_mul (hb i (Finset.mem_insert_self _ _) ξ) (hbm ξ) (norm_nonneg _) zero_le_one⟩

private theorem smooth_open_le (ξ η : Conf) (hEq : ∀ h : Test, ξ.stat h.1 = η.stat h.1)
    {U : Set ℂ} (hU : IsOpen U) : ξ.toMeasure U ≤ η.toMeasure U := by
  by_cases htop : η.toMeasure U = ⊤
  · rw [htop]
    exact le_top
  rw [hU.measure_eq_iSup_isCompact ξ.toMeasure]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let V := U ∩ Metric.ball (0 : ℂ) R
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  obtain ⟨f, hf, hb, hs, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed
      (show K ⊆ V from fun _ hx => ⟨hKU hx, hKR hx⟩)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 R)
    intro z hz
    apply notMem_support.mp
    rw [hs]
    exact fun hh => hz (Metric.ball_subset_closedBall hh.2)
  let h : Test := ⟨⟨⟨f, hf.continuous⟩, hc⟩, hf⟩
  have hb' (z : ℂ) : h.1 z ∈ Icc (0 : ℝ) 1 := hb ⟨z, rfl⟩
  have h0 : EqOn h.1 0 Uᶜ := by
    intro z hz
    change f z = 0
    apply notMem_support.mp
    rw [hs]
    exact fun hh => hz hh.1
  have hK' : EqOn h.1 1 K := fun z hz => (h1 z).mp hz
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ξ.stat h.1 := measure_le_stat ξ hK hb' hK'
    _ = η.stat h.1 := hEq h
    _ ≤ _ := stat_le_measure η hU.measurableSet hb' h0 htop

private theorem smooth_stats_separate {ξ η : Conf} (h : ∀ f : Test, ξ.stat f.1 = η.stat f.1) :
    ξ = η := by
  have hopen (U : Set ℂ) (hU : IsOpen U) : ξ.toMeasure U = η.toMeasure U :=
    le_antisymm (smooth_open_le ξ η h hU) (smooth_open_le η ξ (fun f => (h f).symm) hU)
  apply Conf.ext
  ext s _
  rw [Set.measure_eq_iInf_isOpen s ξ.toMeasure, Set.measure_eq_iInf_isOpen s η.toMeasure]
  exact iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => hopen U hU

/-- A countable subfamily of smooth compact tests determines the whole configuration. -/
theorem exists_countable_smooth_tests :
    ∃ T : Set Test, T.Countable ∧ Function.Injective (fun ξ : Conf => fun h : T => ξ.stat h.1.1) := by
  let U (h : Test) : Set (Conf × Conf) := {p | p.1.stat h.1 ≠ p.2.stat h.1}
  have hu (h : Test) : IsOpen (U h) :=
    isOpen_ne_fun ((continuous_stat h.1).comp continuous_fst)
      ((continuous_stat h.1).comp continuous_snd)
  obtain ⟨T, hT, hUT⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  refine ⟨T, hT, fun ξ η he => smooth_stats_separate fun h => ?_⟩
  by_contra hne
  have hp : (ξ, η) ∈ ⋃ h, U h := mem_iUnion.2 ⟨h, hne⟩
  rw [← hUT] at hp
  obtain ⟨g, hg⟩ := mem_iUnion.1 hp
  obtain ⟨hTg, hneq⟩ := mem_iUnion.1 hg
  exact hneq (congrFun he ⟨g, hTg⟩)

private def realIntervals : Set (Set ℝ) :=
  {s | ∃ a b : ℚ, (a : ℝ) < (b : ℝ) ∧ Ioo (a : ℝ) (b : ℝ) = s}

private theorem generateFrom_realIntervals :
    MeasurableSpace.generateFrom realIntervals = (inferInstance : MeasurableSpace ℝ) := by
  rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
  congr 1
  ext s
  simp [realIntervals, eq_comm]

private def intervalEvents {ι : Type*} (f : ι → Test) (i : ι) : Set (Set Conf) :=
  (fun s => (fun ξ : Conf => ξ.stat (f i).1) ⁻¹' s) '' realIntervals

private def cylinders {ι : Type*} (f : ι → Test) : Set (Set Conf) :=
  piiUnionInter (intervalEvents f) univ

private theorem isPiSystem_cylinders {ι : Type*} (f : ι → Test) : IsPiSystem (cylinders f) :=
  isPiSystem_piiUnionInter _ (fun i =>
    (isPiSystem_Ioo ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).comap (fun ξ : Conf => ξ.stat (f i).1)) _

private theorem measurableSet_cylinder {ι : Type*} {f : ι → Test} {E : Set Conf}
    (hE : E ∈ cylinders f) : MeasurableSet E := by
  obtain ⟨s, _, A, hA, rfl⟩ := hE
  refine s.measurableSet_biInter fun i hi => ?_
  obtain ⟨_, ⟨a, b, _, rfl⟩, he⟩ := hA i hi
  rw [← he]
  exact (measurable_stat (f i).1) measurableSet_Ioo

private theorem univ_mem_cylinders {ι : Type*} (f : ι → Test) : univ ∈ cylinders f := by
  refine ⟨∅, subset_univ _, fun _ => univ, by simp, ?_⟩
  simp

private theorem generateFrom_cylinders {ι : Type*} [Countable ι] (f : ι → Test)
    (hf : Function.Injective (fun ξ : Conf => fun i => ξ.stat (f i).1)) :
    (inferInstance : MeasurableSpace Conf) = MeasurableSpace.generateFrom (cylinders f) := by
  let S : Conf → ι → ℝ := fun ξ i => ξ.stat (f i).1
  have hm : Measurable S := measurable_pi_iff.2 fun i => measurable_stat (f i).1
  have he := (hm.measurableEmbedding hf).comap_eq
  have hgen (i : ι) :
      MeasurableSpace.comap (fun ξ : Conf => ξ.stat (f i).1) inferInstance =
        MeasurableSpace.generateFrom (intervalEvents f i) := by
    rw [← generateFrom_realIntervals, MeasurableSpace.comap_generateFrom]
    rfl
  have he' : (inferInstance : MeasurableSpace Conf) =
      ⨆ i, MeasurableSpace.generateFrom (intervalEvents f i) := by
    rw [← he]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup_congr fun i => hgen i
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ => measurableSet_cylinder)
  rw [he']
  exact iSup_le fun i => le_generateFrom_piiUnionInter univ (mem_univ i)

/-- Smooth compact cutoffs of a bounded interval, equal to the indicator eventually
at each fixed real argument. -/
private theorem exists_interval_bumps (a b : ℝ) :
    ∃ B : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (B n)) ∧
      (∀ n, HasCompactSupport (B n)) ∧ (∀ n x, B n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, (fun n => B n x) =ᶠ[atTop] fun _ => (Ioo a b).indicator 1 x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K n := Icc (a + r n) (b - r n)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hK (n : ℕ) : K n ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1, hr n], by linarith [hx.2, hr n]⟩
  choose B hB hR hS h1 using fun n => exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioo : IsOpen (Ioo a b)) isClosed_Icc (hK n)
  refine ⟨B, hB, ?_, fun n x => hR n ⟨x, rfl⟩, fun x => ?_⟩
  · intro n
    apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    intro x hx
    exact notMem_support.mp (by rw [hS n]; exact fun hh => hx (Ioo_subset_Icc_self hh))
  by_cases hx : x ∈ Ioo a b
  · have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually_lt_const (show 0 < x - a by linarith [hx.1]),
        ht.eventually_lt_const (show 0 < b - x by linarith [hx.2])] with n hna hnb
    have hh : x ∈ K n := ⟨by linarith, by linarith⟩
    rw [(h1 n x).mp hh, indicator_of_mem hx]
    rfl
  · exact Eventually.of_forall fun n => by
      rw [indicator_of_notMem hx]
      exact notMem_support.mp (by rwa [hS n])

private theorem exists_cylinder_approx {ι : Type*} {f : ι → Test} {E : Set Conf}
    (hE : E ∈ cylinders f) :
    ∃ F : ℕ → Conf → ℝ, (∀ n, F n ∈ D0 mu) ∧ (∀ n ξ, ‖F n ξ‖ ≤ 1) ∧
      ∀ ξ, (fun n => F n ξ) =ᶠ[atTop] fun _ => E.indicator 1 ξ := by
  classical
  obtain ⟨s, _, A, hA, rfl⟩ := hE
  have hrepr (i : s) :
      ∃ a b : ℚ, A i = (fun ξ : Conf => ξ.stat (f i).1) ⁻¹' Ioo (a : ℝ) (b : ℝ) := by
    obtain ⟨_, ⟨a, b, _, rfl⟩, he⟩ := hA i i.2
    exact ⟨a, b, he.symm⟩
  choose a b hab using hrepr
  choose B hd hc hb hlim using fun i : s => exists_interval_bumps (a i) (b i)
  let F (n : ℕ) : Conf → ℝ := ∏ i ∈ s.attach, fun ξ : Conf => B i n (ξ.stat (f i).1)
  have hF (n : ℕ) : F n ∈ D0 mu ∧ ∀ ξ, ‖F n ξ‖ ≤ 1 :=
    prod_mem_D0 s.attach _ (fun i _ => scalarCylinder_mem_D0 (f i) (hd i n) (hc i n))
      (fun i _ ξ =>
        abs_le.2 ⟨by linarith [(hb i n (ξ.stat (f i).1)).1], (hb i n (ξ.stat (f i).1)).2⟩)
  refine ⟨F, fun n => (hF n).1, fun n => (hF n).2, fun ξ => ?_⟩
  have he : ∀ᶠ n in atTop, ∀ i ∈ s.attach,
      B i n (ξ.stat (f i).1) = (A i).indicator 1 ξ := by
    rw [eventually_all_finset]
    intro i _
    simpa only [hab i, indicator, mem_preimage, Pi.one_apply, EventuallyEq]
      using hlim i (ξ.stat (f i).1)
  filter_upwards [he] with n hn
  change (∏ i ∈ s.attach, fun ξ : Conf => B i n (ξ.stat (f i).1)) ξ = _
  rw [Finset.prod_apply]
  rw [Finset.prod_congr rfl hn]
  by_cases h : ξ ∈ ⋂ i ∈ s, A i
  · rw [indicator_of_mem h]
    apply Finset.prod_eq_one
    intro i _
    rw [indicator_of_mem (mem_iInter.1 (mem_iInter.1 h i) i.2)]
    rfl
  · rw [indicator_of_notMem h]
    have hbad : ∃ i : s, ξ ∉ A i := by
      by_contra! hh
      exact h (mem_iInter.2 fun i => mem_iInter.2 fun hi => hh ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_attach s i) (indicator_of_notMem hi 1)

private theorem setIntegral_eq_zero_on_cylinders {ι : Type*} {f : ι → Test}
    (u : Lp ℝ 2 mu)
    (hu : ∀ g : D0Subtype mu, ∫ ξ, u ξ * g.1 ξ ∂mu = 0)
    {E : Set Conf} (hE : E ∈ cylinders f) : ∫ ξ in E, u ξ ∂mu = 0 := by
  obtain ⟨F, hmem, hB, ht⟩ := exists_cylinder_approx hE
  have hI := (Lp.memLp u).integrable (by norm_num)
  have hlim : Tendsto (fun n => ∫ ξ, u ξ * F n ξ ∂mu) atTop
      (𝓝 (∫ ξ, E.indicator (fun y => u y) ξ ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖u ξ‖)
    · intro n
      exact (Lp.aestronglyMeasurable u).mul (hmem n).2.1.aestronglyMeasurable
    · exact hI.norm
    · intro n
      exact Eventually.of_forall fun ξ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hB n ξ)
    · refine Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
      filter_upwards [ht ξ] with n hn
      rw [hn]
      by_cases hx : ξ ∈ E <;> simp [hx]
  have hzero : Tendsto (fun n => ∫ ξ, u ξ * F n ξ ∂mu) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ ξ, u ξ * F n ξ ∂mu) = 0 := hu ⟨F n, hmem n⟩
    simp_rw [he]
    exact tendsto_const_nhds
  rw [← integral_indicator (measurableSet_cylinder hE)]
  exact tendsto_nhds_unique hlim hzero

/-- M10.2, dB3. The raw unmarked core values are dense in the Ginibre value space. -/
theorem denseRange_value_mu : DenseRange (fun f : D0Subtype mu => value f) := by
  obtain ⟨T, hT, hinj⟩ := exists_countable_smooth_tests
  have : Countable T := hT.to_subtype
  let f : T → Test := Subtype.val
  let K := LinearMap.range (valueLinear mu)
  have hbot : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    have horth (g : D0Subtype mu) : ∫ ξ, u ξ * g.1 ξ ∂mu = 0 := by
      have h := (K.mem_orthogonal' u).1 hu (value g) ⟨g, rfl⟩
      rw [L2.inner_def] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [MemLp.coeFn_toLp g.2.2.1] with ξ hx
      change u ξ * g.1 ξ = inner ℝ (u ξ) (value g ξ)
      rw [Real.inner_apply]
      rw [show value g ξ = g.1 ξ from hx]
    have hi := (Lp.memLp u).integrable (by norm_num)
    have hz (s : Set Conf) (hs : s ∈ cylinders f) :
        mu.withDensityᵥ (fun x => u x) s = (0 : SignedMeasure Conf) s := by
      rw [withDensityᵥ_apply hi (measurableSet_cylinder hs), zero_apply]
      exact setIntegral_eq_zero_on_cylinders u horth hs
    have he : mu.withDensityᵥ (fun x => u x) = (0 : SignedMeasure Conf) :=
      VectorMeasure.ext_of_generateFrom (cylinders f) hz (generateFrom_cylinders f hinj)
        (isPiSystem_cylinders f) (hz univ (univ_mem_cylinders f))
    apply Lp.ext
    exact (hi.ae_eq_of_withDensityᵥ_eq (integrable_zero Conf ℝ mu)
      (he.trans withDensityᵥ_zero.symm)).trans (Lp.coeFn_zero ℝ 2 mu).symm
  have htop := K.topologicalClosure_eq_top_iff.2 hbot
  change Dense (K : Set (Lp ℝ 2 mu))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]
  rfl

end

end Ginibre.Dyn.UnmarkedDense
