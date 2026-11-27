import Ginibre.Dyn.ChartEnergy
import Ginibre.Dyn.OccurrenceSemigroup
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The occurrence-level gradient and energy computation for C5. -/

noncomputable section

namespace Ginibre.Dyn.ChartEnergyC5

open Filter Function MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.Core Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.UnmarkedCore (mu particleMeasure particleGrad)
open Ginibre.Dyn.UnmarkedForm (coreEmbed)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.ChartEnergy
open scoped Topology ENNReal NNReal ContDiff CompactlySupported RealInnerProductSpace

private theorem move_zero (ξ : Conf) {y : ℂ} (hy : 1 ≤ ξ.toMeasure {y}) :
    GinInst.kin.move (ξ,y) 0 = ξ := by
  apply Conf.ext
  simpa only [GinInst.kin, GinInst.addDirac, add_zero] using (eraseAt_add ξ y hy).symm

private theorem stat_move (a : C_c(ℂ,ℝ)) (ξ : Conf) (y h : ℂ) :
    (GinInst.kin.move (ξ,y) h).stat a = (eraseAt ξ y).stat a + a (y+h) := by
  change (∫ z, a z ∂((eraseAt ξ y).toMeasure + Measure.dirac (y+h))) =
    (∫ z, a z ∂(eraseAt ξ y).toMeasure) + a (y+h)
  rw [integral_add_measure (f := a) ((eraseAt ξ y).integrable a)
    (integrable_dirac (by simp)), integral_dirac]

private theorem eq_of_atoms {ξ : Conf} {V : Set ℂ} (hV : ξ.toMeasure V ≤ 1)
    {y z : ℂ} (hy : y ∈ V) (hz : z ∈ V)
    (hy' : 1 ≤ ξ.toMeasure {y}) (hz' : 1 ≤ ξ.toMeasure {z}) : y = z := by
  by_contra hne
  have hh := measure_mono (μ := ξ.toMeasure)
    (union_subset (singleton_subset_iff.2 hy) (singleton_subset_iff.2 hz))
  rw [measure_union (disjoint_singleton.2 hne) (measurableSet_singleton _)] at hh
  have hh' := ((add_le_add hy' hz').trans hh).trans hV
  norm_num at hh'

private theorem restrict_eq {ξ : Conf} {V : Set ℂ} {z : ℂ} (hz : z ∈ V)
    (hz' : 1 ≤ ξ.toMeasure {z}) (hV : ξ.toMeasure V ≤ 1) :
    ξ.toMeasure.restrict V = Measure.dirac z := by
  have hle : Measure.dirac z ≤ ξ.toMeasure.restrict V := by
    apply Measure.le_iff.2
    intro B hB
    rw [Measure.restrict_apply hB, Measure.dirac_apply' _ hB]
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB, Pi.one_apply]
      exact hz'.trans (measure_mono (singleton_subset_iff.2 ⟨hzB,hz⟩))
    · simp [hzB]
  have hs : (ξ.toMeasure.restrict V) univ = 1 := by
    apply le_antisymm _ (by simpa using hle univ)
    simpa only [Measure.restrict_apply_univ] using hV
  let : IsFiniteMeasure (ξ.toMeasure.restrict V) := ⟨hs ▸ ENNReal.one_lt_top⟩
  exact (Measure.eq_of_le_of_measure_univ_eq hle (by simp [hs])).symm

private theorem grad_zero_of_nonneg_value_zero {f : ℂ → ℝ} {x : ℂ}
    (hf : ∀ y, 0 ≤ f y) (hx : f x = 0) : gradient f x = 0 := by
  have hmin : IsLocalMin f x := (show IsMinOn f univ x from fun y _ => hx ▸ hf y).isLocalMin univ_mem
  simp [gradient,hmin.fderiv_eq_zero]

private theorem grad_zero_off_support {f : ℂ → ℝ} {x : ℂ} (hx : x ∉ tsupport f) :
    gradient f x = 0 := by
  have hz : fderiv ℝ f x = 0 :=
    Function.notMem_support.mp fun h => hx (support_fderiv_subset ℝ h)
  simp [gradient,hz]

/-- The gradient array of a test on a selected occurrence. The slot being
differentiated is `y`, and the selected mark is `z`. -/
def field (ψ : Conf → ℝ) (a : ℂ → ℝ) (ξ : Conf) (y z : ℂ) : ℂ :=
  a z • particleGrad ψ (ξ,y) + if y = z then ψ ξ • gradient a z else 0

private theorem field_zero_of_test_zero {ψ : Conf → ℝ} {a : ℂ → ℝ} {ξ : Conf} {y z : ℂ}
    (ha : ∀ x, 0 ≤ a x) (hz : a z = 0) : field ψ a ξ y z = 0 := by
  simp [field,hz,grad_zero_of_nonneg_value_zero ha hz]

private theorem field_zero_of_mask_zero {ψ : Conf → ℝ} {a : ℂ → ℝ} {ξ : Conf} {y z : ℂ}
    (hψ : ∀ ξ, 0 ≤ ψ ξ) (hzero : ψ ξ = 0) (hy : 1 ≤ ξ.toMeasure {y}) :
    field ψ a ξ y z = 0 := by
  have hzero' : ψ (GinInst.kin.move (ξ,y) 0) = 0 := by rw [move_zero ξ hy,hzero]
  have hd : particleGrad ψ (ξ,y) = 0 :=
    grad_zero_of_nonneg_value_zero (fun h => hψ (GinInst.kin.move (ξ,y) h)) hzero'
  simp [field,hd,hzero]

private theorem field_zero_off_support {ψ : Conf → ℝ} {a : ℂ → ℝ} {ξ : Conf} {y z : ℂ}
    (hz : z ∉ tsupport a) : field ψ a ξ y z = 0 := by
  have hv := Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))
  simp [field,hv,grad_zero_off_support hz]

/-- Pointwise derivative on a live sheet. The probe agrees locally with the
target at the selected mark and vanishes, with its derivative, at every
other occupied position. -/
theorem masked_stat_gradient_at_chart {ψ : Conf → ℝ} (hψ : ψ ∈ Csector)
    (a : C_c(ℂ,ℝ)) {target : ℂ → ℝ} (htarget : Differentiable ℝ target)
    {ξ : Conf} {y z : ℂ} (hy : 1 ≤ ξ.toMeasure {y}) (hz : 1 ≤ ξ.toMeasure {z})
    {U V : Set ℂ} (hU : IsOpen U) (hUV : U ⊆ V) (hzU : z ∈ U) (hV : ξ.toMeasure V ≤ 1)
    (hsupp : tsupport (a : ℂ → ℝ) ⊆ V) (hprobe : ∀ x ∈ U, a x = target x) :
    particleGrad (fun η => ψ η * η.stat a) (ξ,y) = field ψ target ξ y z := by
  let move := GinInst.kin.move (ξ,y)
  have hm : move 0 = ξ := move_zero ξ hy
  have hp : DifferentiableAt ℝ (fun h => ψ (move h)) 0 := (guard_kin_Csector hψ).2 (ξ,y)
  have hstat : ξ.stat a = target z := by
    change (∫ x, a x ∂ξ.toMeasure) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => Function.notMem_support.mp fun h => hx (hsupp (subset_tsupport _ h))),
      restrict_eq (hUV hzU) hz hV,integral_dirac,hprobe z hzU]
  change gradient (fun h : ℂ => ψ (move h) * (move h).stat a) 0 = _
  by_cases he : y = z
  · subst y
    have hb : (eraseAt ξ z).stat a = 0 := by
      have h := stat_move a ξ z 0
      change (move 0).stat a = _ at h
      rw [hm,hstat,add_zero,hprobe z hzU] at h
      linarith
    have hloc : (fun h : ℂ => ψ (move h) * (move h).stat a) =ᶠ[𝓝 0]
        fun h => ψ (move h) * target (z+h) := by
      have hu : ∀ᶠ h : ℂ in 𝓝 0, z+h ∈ U := by
        have hh : ContinuousAt (fun h : ℂ => z+h) 0 := (continuous_const.add continuous_id).continuousAt
        exact hh.tendsto.eventually (hU.mem_nhds (by simpa using hzU))
      filter_upwards [hu] with h hh
      change ψ (move h) * (GinInst.kin.move (ξ,z) h).stat a = _
      rw [stat_move,hb,zero_add,hprobe _ hh]
    have ht : HasFDerivAt (fun h : ℂ => target (z+h)) (fderiv ℝ target z) 0 := by
      apply (hasFDerivAt_comp_add_left z).2
      simpa using (htarget z).hasFDerivAt
    rw [hloc.gradient_eq]
    unfold field gradient
    rw [fderiv_fun_mul hp ht.differentiableAt, ht.fderiv, map_add, map_smul, map_smul, hm]
    simp only [add_zero,ite_true]
    apply add_comm
  · have hyV : y ∉ V := fun hyV => he (eq_of_atoms hV hyV (hUV hzU) hy hz)
    have hyS : y ∉ tsupport (a : ℂ → ℝ) := fun h => hyV (hsupp h)
    have hay : a y = 0 := Function.notMem_support.mp fun h => hyS (subset_tsupport _ h)
    have hb : (eraseAt ξ y).stat a = target z := by
      have h := stat_move a ξ y 0
      change (move 0).stat a = _ at h
      rwa [hm,hstat,add_zero,hay,add_zero,eq_comm] at h
    have hloc : (fun h : ℂ => ψ (move h) * (move h).stat a) =ᶠ[𝓝 0]
        fun h => target z * ψ (move h) := by
      have hh : ContinuousAt (fun h : ℂ => y+h) 0 := (continuous_const.add continuous_id).continuousAt
      have hu : ∀ᶠ h : ℂ in 𝓝 0, y+h ∈ (tsupport (a : ℂ → ℝ))ᶜ :=
        hh.tendsto.eventually ((isClosed_tsupport (f := (a : ℂ → ℝ))).isOpen_compl.mem_nhds (by simpa using hyS))
      filter_upwards [hu] with h hloc
      change ψ (move h) * (GinInst.kin.move (ξ,y) h).stat a = _
      rw [stat_move,hb,Function.notMem_support.mp (fun hx => hloc (subset_tsupport _ hx)),
        add_zero,mul_comm]
    rw [hloc.gradient_eq]
    unfold field gradient
    rw [ite_eq_right he,add_zero,fderiv_const_mul hp,map_smul]
    rfl

/-- The mixed cell integrand equals the marked array, including at zeros of
the projected test. All slot derivatives on the left use the raw core. -/
theorem cell_inner_eq_integral (C : Cell) (hψ : C.ψ ∈ Csector)
    (hb : Differentiable ℝ C.b) (hbi : Differentiable ℝ (C.bi : ℂ → ℝ))
    (hU : IsOpen C.inner) (his : tsupport (C.bi : ℂ → ℝ) ⊆ C.inner)
    (hps : tsupport (C.probe : ℂ → ℝ) ⊆ C.outer) (ξ : Conf) {y : ℂ}
    (hy : 1 ≤ ξ.toMeasure {y}) :
    ⟪particleGrad C.F.1 (ξ,y), particleGrad C.G.1 (ξ,y)⟫ =
      ∫ z, ⟪field C.ψ C.bi ξ y z, field C.ψ C.b ξ y z⟫ ∂ξ.toMeasure := by
  have hUV := subset_closure.trans C.nested
  by_cases hF : C.F.1 ξ = 0
  · have hgrad : particleGrad C.F.1 (ξ,y) = 0 := by
      apply grad_zero_of_nonneg_value_zero
      · intro h
        exact mul_nonneg (C.ψ_nonneg _) (integral_nonneg C.bi_nonneg)
      · rw [move_zero ξ hy,hF]
    rw [hgrad,inner_zero_left,← integral_zero (μ := ξ.toMeasure) (G := ℝ)]
    apply integral_congr_ae
    by_cases hc : C.ψ ξ = 0
    · exact Eventually.of_forall fun z => by
        change 0 = ⟪field C.ψ C.bi ξ y z, field C.ψ C.b ξ y z⟫
        rw [field_zero_of_mask_zero C.ψ_nonneg hc hy,inner_zero_left]
    · have hzstat : ξ.stat C.bi = 0 := (mul_eq_zero.1 hF).resolve_left hc
      have hz := (integral_eq_zero_iff_of_nonneg (fun z => C.bi_nonneg z) (ξ.integrable C.bi)).1 hzstat
      exact hz.mono fun z hz => by
        change 0 = ⟪field C.ψ C.bi ξ y z, field C.ψ C.b ξ y z⟫
        rw [field_zero_of_test_zero C.bi_nonneg hz,inner_zero_left]
  · have hu := C.plateau ξ hF
    have hcap := C.counts ξ (by rw [hu]; norm_num)
    obtain ⟨z,hzU,hzs⟩ := Measure.nonempty_inter_support_of_pos hcap.1
    have hz := CompactCaps.one_le_singleton_of_mem_support ξ hzs
    have h₁ := masked_stat_gradient_at_chart hψ C.bi hbi hy hz hU hUV hzU hcap.2
      (his.trans hUV) (fun _ _ => rfl)
    have h₂ := masked_stat_gradient_at_chart hψ C.probe hb hy hz hU hUV hzU hcap.2 hps C.probe_flat
    change ⟪particleGrad (fun η => C.ψ η * η.stat C.bi) (ξ,y),
      particleGrad (fun η => C.ψ η * η.stat C.probe) (ξ,y)⟫ = _
    rw [h₁,h₂,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w hw => by rw [field_zero_off_support (fun h => hw (his.trans hUV h)),inner_zero_left]),
      restrict_eq (hUV hzU) hz hcap.2,integral_dirac]


section Kernel

open Ginibre.Dyn.AtomBranches (Path «continue?» endpoint)
open Ginibre.Dyn.GinConfKernel (P)
local notation "m" => OccurrenceSemigroup.m
local notation "mkOp" => OccurrenceSemigroup.operator

private theorem measurable_start_value (t : ℝ≥0)
    {f g : Conf × ℂ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : Path × ℂ => f (p.1 0,p.2) * endTest t g p) :=
  (hf.comp (((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk measurable_snd)).mul
    (measurable_endTest t hg)

private theorem endTest_eq_value (t : ℝ≥0) (g : Conf × ℂ → ℝ) (p : Path × ℂ) :
    ENNReal.ofReal (endTest t g p) = OccurrenceSemigroup.value (ENNReal.ofReal ∘ g) (p.1,0,t,p.2) := by
  rw [OccurrenceSemigroup.value_eq]
  cases h : «continue?» p.1 0 t p.2 <;> simp [endTest,endpoint,h]

private theorem endTest_nonneg (t : ℝ≥0) {g : Conf × ℂ → ℝ}
    (hg : ∀ p, 0 ≤ g p) (p : Path × ℂ) : 0 ≤ endTest t g p := by
  cases h : «continue?» p.1 0 t p.2 <;> simp [endTest,endpoint,h,hg]

/-- The real occurrence-kernel pairing as a path integral with each
initial mark counted once. Representatives are taken in the original
incidence space, for the same `P` and the same killed branch endpoint. -/
theorem operator_inner_eq_path (t : ℝ≥0) {f g : Conf × ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hf₂ : MemLp f 2 m) (hg₂ : MemLp g 2 m) {M : ℝ}
    (hgM : ∀ a, ‖g a‖ ≤ M) :
    ⟪hf₂.toLp f,mkOp t (hg₂.toLp g)⟫ =
      ∫ w : Path, ∫ z, f (w 0,z) * endTest t g (w,z) ∂(w 0).toMeasure
        ∂OccurrenceSemigroup.equilibrium := by
  let v := hg₂.toLp g
  let r (a : Conf × ℂ) := ∫ b, g b ∂OccurrenceSemigroup.T t a
  have hga : ∀ᵐ a ∂m, ⇑v =ᵐ[OccurrenceSemigroup.T t a] g :=
    Measure.ae_ae_of_ae_comp (κ := OccurrenceSemigroup.T t) (μ := m)
      (ae_mono (OccurrenceSemigroup.subinvariant t) hg₂.coeFn_toLp)
  have hr : ⇑(mkOp t v) =ᵐ[m] r := by
    filter_upwards [OccurrenceSemigroup.operator_apply t v,hga] with a ha h
    exact ha.trans (integral_congr_ae h)
  have hri (a : Conf × ℂ) : Integrable g (OccurrenceSemigroup.T t a) :=
    (integrable_const M).mono' hg.aestronglyMeasurable (Eventually.of_forall hgM)
  have hrm : Measurable r :=
    hg.stronglyMeasurable.integral_kernel (κ := OccurrenceSemigroup.T t) |>.measurable
  rw [MeasureTheory.L2.inner_def]
  have he : (fun a => ⟪(hf₂.toLp f) a,(mkOp t v) a⟫) =ᵐ[m] fun a => f a * r a := by
    filter_upwards [hf₂.coeFn_toLp,hr] with a ha h
    simp [ha,h,mul_comm]
  rw [integral_congr_ae he,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun a => mul_nonneg (hf0 a) (integral_nonneg hg0))
      (hf.mul hrm).aestronglyMeasurable]
  let G (p : Path × ℂ) := ENNReal.ofReal (f (p.1 0,p.2) * endTest t g p)
  have hG : Measurable G := (measurable_start_value t hf hg).ennreal_ofReal
  have hp : (∫⁻ a : Conf × ℂ, ENNReal.ofReal (f a * r a) ∂m) =
      ∫⁻ w, OccurrenceSemigroup.startCount G w ∂OccurrenceSemigroup.equilibrium := by
    rw [← OccurrenceSemigroup.integrate_starts hG]
    apply lintegral_congr
    intro a
    change ENNReal.ofReal (f a * ∫ b, g b ∂OccurrenceSemigroup.T t a) =
      ∫⁻ w, G (w,a.2) ∂P a.1
    rw [ENNReal.ofReal_mul (hf0 a),ofReal_integral_eq_lintegral_ofReal (hri a)
      (Eventually.of_forall hg0)]
    change ENNReal.ofReal (f a) * OccurrenceSemigroup.act t (ENNReal.ofReal ∘ g) a = _
    rw [OccurrenceSemigroup.act_eq (f := ENNReal.ofReal ∘ g) (hg.ennreal_ofReal)]
    have hm : Measurable (fun w : Path => OccurrenceSemigroup.value (ENNReal.ofReal ∘ g) (w,0,t,a.2)) :=
      (OccurrenceSemigroup.measurable_value (hg.ennreal_ofReal)).comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr_ae
    filter_upwards [GinConfKernel.P_normal a.1] with w hw
    change w 0 = a.1 at hw
    simp only [G,hw,ENNReal.ofReal_mul (hf0 a),endTest_eq_value]
  rw [hp]
  have hZ (w : Path) : (∫ z, f (w 0,z) * endTest t g (w,z) ∂(w 0).toMeasure) =
      (OccurrenceSemigroup.startCount G w).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (hf0 _) (endTest_nonneg t hg0 _))
      (((measurable_start_value t hf hg).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  simp_rw [hZ]
  rw [integral_toReal]
  · exact hG.lintegral_kernel_prod_right' (κ :=
      confKernel.comap (fun w : Path => w 0) (ContinuousMap.measurable_eval 0)) |>.aemeasurable
  · have hfin : (∫⁻ a, ENNReal.ofReal (f a * r a) ∂m) ≠ ⊤ := by
      apply ne_of_lt
      rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun a =>
        mul_nonneg (hf0 a) (show 0 ≤ r a from integral_nonneg hg0))]
      have hv : MemLp r 2 m := (Lp.memLp (mkOp t v)).ae_eq hr
      exact (hf₂.integrable_mul hv).2
    have hmeas : Measurable (OccurrenceSemigroup.startCount G) :=
      hG.lintegral_kernel_prod_right' (κ :=
        confKernel.comap (fun w : Path => w 0) (ContinuousMap.measurable_eval 0))
    exact ae_lt_top hmeas (hp ▸ hfin)

private theorem memLp_masked_cc {ψ : Conf → ℝ} (hm : Measurable ψ)
    (hbox : ∀ ξ, ψ ξ ∈ Icc (0 : ℝ) 1) (a : C_c(ℂ,ℝ)) :
    MemLp (fun p : Conf × ℂ => ψ p.1 * a p.2) 2 m := by
  have hbase : MemLp (a ∘ Prod.snd : Conf × ℂ → ℝ) 2 m := by
    apply MemLp.comp_of_map _ measurable_snd.aemeasurable
    rw [particleMeasure_position_marginal]
    exact (a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport).smul_measure ENNReal.ofReal_ne_top
  refine hbase.mono (((hm.comp measurable_fst).mul (a.continuous.measurable.comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hbox p.1).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbox p.1).2

/-- The concrete MK pairing discharged for every finite partition from C5. -/
theorem operator_pairing_cells {ι : Type*} (s : Finset ι) (C : ι → Cell)
    (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hb : ∀ z, 0 ≤ b.1 z) (hC : ∀ j ∈ s, (C j).ψ = closePairMask θ ε ∧ (C j).b = b.1)
    (hsum : ∀ z, ∑ j ∈ s, (C j).bi z = b.1 z) (t : ℝ≥0) :
    ⟪maskedLift θ b hε hε',mkOp t (maskedLift θ b hε hε')⟫ =
      ∑ j ∈ s, cellPair t (C j).ψ (C j).bi (C j).b := by
  classical
  let ψ := closePairMask θ ε
  let mψ := (closePairMask_mem_Csector θ hε hε').1
  let g (p : Conf × ℂ) := ψ p.1 * b.1 p.2
  let f (j : ι) (p : Conf × ℂ) := ψ p.1 * (C j).bi p.2
  let hf (j : ι) := memLp_masked_cc mψ (closePairMask_mem_Icc θ ε) (C j).bi
  let hv := memLp_maskedLift θ b hε hε'
  have hsumLp : (∑ j ∈ s, (hf j).toLp (f j)) = hv.toLp g := by
    apply Lp.ext
    have hae := (eventually_all_finset s).2 (fun j _ => (hf j).coeFn_toLp)
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun j => (hf j).toLp (f j)),hae,hv.coeFn_toLp] with p hp hpa hpg
    rw [hp,hpg]
    change (∑ j ∈ s, (hf j).toLp (f j) p) = _
    rw [Finset.sum_congr rfl (fun j hj => hpa j hj)]
    change (∑ j ∈ s, ψ p.1 * (C j).bi p.2) = ψ p.1 * b.1 p.2
    rw [← Finset.mul_sum,hsum]
  change ⟪hv.toLp g,mkOp t (hv.toLp g)⟫ = _
  conv_lhs => arg 2; rw [← hsumLp]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hC j hj).1,(hC j hj).2]
  have hg : Measurable g := (mψ.comp measurable_fst).mul (b.2.continuous.measurable.comp measurable_snd)
  have hm : Measurable (f j) :=
    (mψ.comp measurable_fst).mul ((C j).bi.continuous.measurable.comp measurable_snd)
  obtain ⟨M,hM⟩ := b.1.hasCompactSupport.exists_bound_of_continuous b.1.continuous
  have hbnd (p : Conf × ℂ) : ‖g p‖ ≤ M := by
    have h := closePairMask_mem_Icc θ ε p.1
    unfold g
    rw [norm_mul,Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (hM _)
  exact operator_inner_eq_path t hm hg
    (fun p => mul_nonneg (closePairMask_mem_Icc θ ε p.1).1 ((C j).bi_nonneg p.2))
    (fun p => mul_nonneg (closePairMask_mem_Icc θ ε p.1).1 (hb p.2)) (hf j) hv hbnd

end Kernel


section Array

local notation "m" => OccurrenceSemigroup.m
local notation "ρ" => Real.pi⁻¹

/-- Two slots in the same full configuration, with repetitions permitted.
The diagonal has exactly one occurrence at each location almost surely. -/
def arrayMeasure : Measure ((Conf × ℂ) × ℂ) :=
  m ⊗ₘ (confKernel.comap Prod.fst measurable_fst)

private def diagonal (b : UnmarkedDense.Test) (p : (Conf × ℂ) × ℂ) : ℂ :=
  if p.1.2 = p.2 then gradient (b.1 : ℂ → ℝ) p.1.2 else 0

private theorem continuous_grad (b : UnmarkedDense.Test) : Continuous (gradient (b.1 : ℂ → ℝ)) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (b.2.continuous_fderiv (by simp))

private theorem compact_grad (b : UnmarkedDense.Test) : HasCompactSupport (gradient (b.1 : ℂ → ℝ)) :=
  (b.1.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)

private theorem measurable_diagonal (b : UnmarkedDense.Test) : Measurable (diagonal b) :=
  ((continuous_grad b).measurable.comp (measurable_snd.comp measurable_fst)).ite
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd) measurable_const

private def offTerm (ψ : Conf → ℝ) (b : UnmarkedDense.Test) (p : (Conf × ℂ) × ℂ) : ℂ :=
  b.1 p.2 • particleGrad ψ p.1

private def diagTerm (ψ : Conf → ℝ) (b : UnmarkedDense.Test) (p : (Conf × ℂ) × ℂ) : ℂ :=
  ψ p.1.1 • diagonal b p

private theorem measurable_offTerm {ψ : Conf → ℝ} (hψ : ψ ∈ Csector) (b : UnmarkedDense.Test) :
    Measurable (offTerm ψ b) :=
  (b.2.continuous.measurable.comp measurable_snd).smul
    ((UnmarkedCore.particleGrad_measurable hψ).comp measurable_fst)

private theorem measurable_diagTerm {ψ : Conf → ℝ} (hψ : Measurable ψ) (b : UnmarkedDense.Test) :
    Measurable (diagTerm ψ b) :=
  (hψ.comp (measurable_fst.comp measurable_fst)).smul (measurable_diagonal b)

private theorem field_split (ψ : Conf → ℝ) (b : UnmarkedDense.Test) (p : (Conf × ℂ) × ℂ) :
    field ψ b.1 p.1.1 p.1.2 p.2 = offTerm ψ b p + diagTerm ψ b p := by
  rcases p with ⟨⟨ξ,y⟩,z⟩
  by_cases h : y = z
  · subst z; simp [field,offTerm,diagTerm,diagonal]
  · simp [field,offTerm,diagTerm,diagonal,h]

private theorem sq_lintegral_eq_l2 {g : ((Conf × ℂ) × ℂ) → ℂ} (h : MemLp g 2 arrayMeasure) :
    ‖h.toLp g‖ ^ 2 = ∫ a, ‖g a‖ ^ 2 ∂arrayMeasure := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (h.coeFn_toLp.mono fun a ha => by
    change ⟪h.toLp g a, h.toLp g a⟫ = ‖g a‖ ^ 2
    rw [ha,real_inner_self_eq_norm_sq])

private theorem memLp_of_square_lt_top {g : ((Conf × ℂ) × ℂ) → ℂ} (hm : Measurable g)
    (h : (∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂arrayMeasure) < ⊤) : MemLp g 2 arrayMeasure :=
  (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    ⟨(hm.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2 h⟩

local instance : SFinite m := by unfold OccurrenceSemigroup.m particleMeasure; infer_instance

private theorem ae_simple_occupied :
    ∀ᵐ p : Conf × ℂ ∂m, p.1.toMeasure {p.2} = 1 :=
  OccurrenceSemigroup.ae_incidence

private theorem square_diagonal_lintegral (b : UnmarkedDense.Test) :
    (∫⁻ p, ENNReal.ofReal (‖diagonal b p‖^2) ∂arrayMeasure) =
      ENNReal.ofReal ρ * ∫⁻ z : ℂ, ENNReal.ofReal (‖gradient (b.1 : ℂ → ℝ) z‖^2) := by
  let f (z : ℂ) := ENNReal.ofReal (‖gradient (b.1 : ℂ → ℝ) z‖^2)
  have hf : Measurable f := (((continuous_grad b).norm.pow 2).measurable).ennreal_ofReal
  rw [arrayMeasure,Measure.lintegral_compProd (((measurable_diagonal b).norm.pow_const 2).ennreal_ofReal)]
  change (∫⁻ p : Conf × ℂ, ∫⁻ z, ENNReal.ofReal (‖diagonal b (p,z)‖^2) ∂p.1.toMeasure ∂m) = _
  have h : (fun p : Conf × ℂ => ∫⁻ z, ENNReal.ofReal (‖diagonal b (p,z)‖^2) ∂p.1.toMeasure)
      =ᵐ[m] fun p => f p.2 := by
    filter_upwards [ae_simple_occupied] with p hp
    have he : (fun z => ENNReal.ofReal (‖diagonal b (p,z)‖^2)) =
        ({p.2} : Set ℂ).indicator (fun _ => f p.2) := by
      funext z
      by_cases hz : z = p.2 <;> simp [diagonal,f,hz,eq_comm]
    rw [he,lintegral_indicator_const (measurableSet_singleton _),hp,mul_one]
  rw [lintegral_congr_ae h, ← lintegral_map hf measurable_snd,particleMeasure_position_marginal,
    lintegral_smul_measure,smul_eq_mul]

private theorem memLp_diagonal (b : UnmarkedDense.Test) : MemLp (diagonal b) 2 arrayMeasure := by
  apply memLp_of_square_lt_top (measurable_diagonal b)
  rw [square_diagonal_lintegral]
  have h := (continuous_grad b).memLp_of_hasCompactSupport (μ := (volume : Measure ℂ))
    (p := 2) (compact_grad b)
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).1 hi.2)

private theorem exact_diag_norm (b : UnmarkedDense.Test) :
    ‖(memLp_diagonal b).toLp (diagonal b)‖^2 =
      ρ * ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖^2 := by
  rw [sq_lintegral_eq_l2,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((measurable_diagonal b).norm.pow_const 2).aestronglyMeasurable),
    square_diagonal_lintegral,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ)]
  congr 1
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (((continuous_grad b).norm.pow 2).aestronglyMeasurable)).symm

private theorem square_offTerm_le {ψ : Conf → ℝ} (hψ : ψ ∈ Csector)
    (b : UnmarkedDense.Test) {D : Set ℂ} (hD : MeasurableSet D)
    (hs : tsupport (b.1 : ℂ → ℝ) ⊆ D) {M : ℝ} (hM : ∀ z, ‖b.1 z‖ ≤ M) :
    (∫⁻ p, ENNReal.ofReal (‖offTerm ψ b p‖^2) ∂arrayMeasure) ≤
      ENNReal.ofReal (M^2) * (∫⁻ ξ : Conf, ξ.toMeasure D * ∫⁻ y,
        ENNReal.ofReal (‖particleGrad ψ (ξ,y)‖^2) ∂ξ.toMeasure ∂mu) := by
  let A (p : Conf × ℂ) := ENNReal.ofReal (‖particleGrad ψ p‖^2)
  let I : ℂ → ℝ≥0∞ := D.indicator 1
  let B := ENNReal.ofReal (M^2)
  have hI : Measurable I := measurable_one.indicator hD
  have hA : Measurable A :=
    ((UnmarkedCore.particleGrad_measurable hψ).norm.pow_const 2).ennreal_ofReal
  have hle (p : (Conf × ℂ) × ℂ) :
      ENNReal.ofReal (‖offTerm ψ b p‖^2) ≤ (B * A p.1) * I p.2 := by
    by_cases hp : p.2 ∈ D
    · rw [show I p.2 = 1 from indicator_of_mem hp _ ,mul_one]
      unfold offTerm B A
      rw [norm_smul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM _) _)) _
    · have hz : b.1 p.2 = 0 :=
        Function.notMem_support.mp fun hz => hp (hs (subset_tsupport _ hz))
      simp [offTerm,hz,I,hp]
  refine (lintegral_mono hle).trans_eq ?_
  have hm' : Measurable (fun p : (Conf × ℂ) × ℂ => B * A p.1 * I p.2) :=
    ((hA.const_mul B).comp measurable_fst).mul (hI.comp measurable_snd)
  rw [arrayMeasure, Measure.lintegral_compProd hm']
  change (∫⁻ p : Conf × ℂ, ∫⁻ z, (B * A p) * I z ∂p.1.toMeasure ∂m) = _
  have hmass : Measurable (fun p : Conf × ℂ => A p * p.1.toMeasure D) :=
    hA.mul ((measurable_count hD).comp measurable_fst)
  calc
    _ = ∫⁻ p : Conf × ℂ, B * (A p * p.1.toMeasure D) ∂m := by
      apply lintegral_congr
      intro p
      rw [lintegral_const_mul _ hI, show (∫⁻ z, I z ∂p.1.toMeasure) = p.1.toMeasure D from
        lintegral_indicator_one hD, mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul _ hmass,OccurrenceSemigroup.m,particleMeasure,Measure.lintegral_compProd hmass]
      congr 1
      apply lintegral_congr
      intro ξ
      change (∫⁻ y, A (ξ,y) * ξ.toMeasure D ∂ξ.toMeasure) = _
      have ha : Measurable (fun y : ℂ => A (ξ,y)) :=
        hA.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_mul_const _ ha).trans (mul_comm _ _)

private theorem offTerm_memLp (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    MemLp (offTerm (closePairMask θ ε) b) 2 arrayMeasure := by
  obtain ⟨R,hR⟩ := (θ.1.hasCompactSupport.isCompact.isBounded.union
    b.1.hasCompactSupport.isCompact.isBounded).subset_ball (0 : ℂ)
  obtain ⟨M,hM⟩ := b.1.hasCompactSupport.exists_bound_of_continuous b.1.continuous
  have hc := closePairMask_mem_Csector θ hε hε'
  apply memLp_of_square_lt_top (measurable_offTerm hc b)
  exact (square_offTerm_le hc b Metric.isOpen_ball.measurableSet (subset_union_right.trans hR) hM).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (weighted_mask_gradient_lt_top θ (subset_union_left.trans hR) hε hε'))

private theorem diagTerm_memLp {ψ : Conf → ℝ} (hm : Measurable ψ) (hb : ∀ ξ, ψ ξ ∈ Icc (0 : ℝ) 1)
    (b : UnmarkedDense.Test) : MemLp (diagTerm ψ b) 2 arrayMeasure :=
  (memLp_diagonal b).mono (measurable_diagTerm hm b).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [diagTerm,norm_smul,Real.norm_of_nonneg (hb p.1.1).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb p.1.1).2)


private theorem array_memLp (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    MemLp (fun p : (Conf × ℂ) × ℂ => field (closePairMask θ ε) b.1 p.1.1 p.1.2 p.2) 2 arrayMeasure := by
  simp_rw [field_split]
  exact (offTerm_memLp θ b hε hε').add
    (diagTerm_memLp (closePairMask_mem_Csector θ hε hε').1 (closePairMask_mem_Icc θ ε) b)

/-- (L^2) vector of the two-occurrence gradient array at fixed separation. -/
def arrayLp (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Lp ℂ 2 arrayMeasure := (array_memLp θ b hε hε').toLp _

private theorem offTerm_tendsto (θ b : UnmarkedDense.Test)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (offTerm_memLp θ b (hε n) (hε' n)).toLp _) atTop
      (𝓝 (0 : Lp ℂ 2 arrayMeasure)) := by
  let f (n : ℕ) := offTerm (closePairMask θ (ε n)) b
  have hf (n : ℕ) : MemLp (f n) 2 arrayMeasure := offTerm_memLp θ b (hε n) (hε' n)
  obtain ⟨R,hR⟩ := (θ.1.hasCompactSupport.isCompact.isBounded.union
    b.1.hasCompactSupport.isCompact.isBounded).subset_ball (0 : ℂ)
  obtain ⟨M,hM⟩ := b.1.hasCompactSupport.exists_bound_of_continuous b.1.continuous
  have hmain := weighted_mask_gradient_tendsto θ (subset_union_left.trans hR) hε hε' hlim
  have hupper := ENNReal.Tendsto.const_mul hmain (Or.inr (ENNReal.ofReal_ne_top (r := M^2)))
  have hs : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (‖f n p‖^2) ∂arrayMeasure) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa only [mul_zero] using hupper)
      (fun _ => bot_le) ?_
    exact fun n => square_offTerm_le (closePairMask_mem_Csector θ (hε n) (hε' n)) b
      Metric.isOpen_ball.measurableSet (subset_union_right.trans hR) hM
  have hreal : Tendsto (fun n => ‖(hf n).toLp (f n)‖^2) atTop (𝓝 (0 : ℝ)) := by
    have he (n : ℕ) : ‖(hf n).toLp (f n)‖^2 =
        (∫⁻ p, ENNReal.ofReal (‖f n p‖^2) ∂arrayMeasure).toReal := by
      rw [sq_lintegral_eq_l2]
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (((hf n).aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
    simp_rw [he]
    simpa [Function.comp_def] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hs)
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hreal
  apply tendsto_iff_dist_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    dist_zero_right] using hnorm

private theorem diagTerm_tendsto (θ b : UnmarkedDense.Test)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (diagTerm_memLp (closePairMask_mem_Csector θ (hε n) (hε' n)).1
      (closePairMask_mem_Icc θ (ε n)) b).toLp _) atTop (𝓝 ((memLp_diagonal b).toLp _)) := by
  have hsimple : ∀ᵐ p : Conf × ℂ ∂m, GinibreLimit.Simple.simple p.1 :=
    (Measure.ae_compProd_iff (GinibreLimit.Simple.measurableSet_simple.preimage measurable_fst)).2
      (GinibreLimit.Simple.ginibre_simple.mono fun _ h => Eventually.of_forall fun _ => h)
  have hm : ∀ᵐ p : (Conf × ℂ) × ℂ ∂arrayMeasure, GinibreLimit.Simple.simple p.1.1 := by
    apply (Measure.ae_compProd_iff (GinibreLimit.Simple.measurableSet_simple.preimage
      (measurable_fst.comp measurable_fst))).2
    exact hsimple.mono fun _ h => Eventually.of_forall fun _ => h
  refine Ginibre.Static.tendsto_toLp_of_dominated _ (memLp_diagonal b) (memLp_diagonal b) ?_ ?_
  · intro n
    refine Eventually.of_forall fun p => ?_
    have h := closePairMask_mem_Icc θ (ε n) p.1.1
    change ‖closePairMask θ (ε n) p.1.1 • diagonal b p - diagonal b p‖ ≤ ‖diagonal b p‖
    have he : closePairMask θ (ε n) p.1.1 • diagonal b p - diagonal b p =
        (closePairMask θ (ε n) p.1.1 - 1) • diagonal b p := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_of_nonpos (sub_nonpos.2 h.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])
  · filter_upwards [hm] with p hp
    have he : (fun _ : ℕ => diagonal b p) =ᶠ[atTop] fun n => diagTerm (closePairMask θ (ε n)) b p := by
      filter_upwards [closePairMask_eventually_eq_one θ hp hε hε' hlim] with n hn
      simp [diagTerm,hn]
    exact tendsto_const_nhds.congr' he

/-- The scalar limit of the full field energy. The first part of the array
vanishes by the count-weighted bound and the diagonal part has exactly
one mark and intensity (1/π). -/
theorem array_energy_tendsto (θ b : UnmarkedDense.Test)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (1/2 : ℝ) * ‖arrayLp θ b (hε n) (hε' n)‖^2) atTop
      (𝓝 ((ρ/2) * ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖^2)) := by
  have h := (offTerm_tendsto θ b hε hε' hlim).add (diagTerm_tendsto θ b hε hε' hlim)
  have he (n : ℕ) : arrayLp θ b (hε n) (hε' n) =
      (offTerm_memLp θ b (hε n) (hε' n)).toLp _ +
      (diagTerm_memLp (closePairMask_mem_Csector θ (hε n) (hε' n)).1
        (closePairMask_mem_Icc θ (ε n)) b).toLp _ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (field_split _ b)
  have ht : Tendsto (fun n => arrayLp θ b (hε n) (hε' n)) atTop
      (𝓝 ((memLp_diagonal b).toLp (diagonal b))) := by
    simpa only [he,zero_add] using h
  have hs := (ht.norm.pow 2).const_mul (1/2 : ℝ)
  rw [exact_diag_norm] at hs
  simpa only [div_eq_mul_inv,one_mul,← mul_assoc,mul_comm (2 : ℝ)⁻¹ ρ] using hs

private theorem local_field_memLp (ψ : Conf → ℝ) (a : C_c(ℂ,ℝ)) (ξ : Conf) (y : ℂ) :
    MemLp (field ψ a ξ y) 2 ξ.toMeasure := by
  have ha : MemLp (a : ℂ → ℝ) 2 ξ.toMeasure :=
    a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport
  have ho : MemLp (fun z => a z • particleGrad ψ (ξ,y)) 2 ξ.toMeasure :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (particleGrad ψ (ξ,y))).comp_memLp' ha
  have hsingle : ξ.toMeasure {y} ≠ ⊤ := by
    obtain ⟨n,hn⟩ := ξ.count_nat {y} (measurableSet_singleton _) Bornology.isBounded_singleton
    rw [hn]; exact ENNReal.natCast_ne_top _
  have hd := memLp_indicator_const (μ := ξ.toMeasure) 2 (measurableSet_singleton y)
    (ψ ξ • gradient (a : ℂ → ℝ) y) (Or.inr hsingle)
  refine (ho.add hd).ae_eq (Eventually.of_forall fun z => ?_)
  by_cases hz : y = z
  · subst z; simp [field]
  · simp [field, hz, Ne.symm hz]

private theorem integrable_inner_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => ⟪f x,g x⟫) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hp hq
  exact congrArg₂ (inner ℝ) hp hq

private theorem field_sum {ι : Type*} (s : Finset ι) {a : ι → C_c(ℂ,ℝ)}
    (b : UnmarkedDense.Test) (hsm : ∀ j ∈ s, ContDiff ℝ ∞ (a j : ℂ → ℝ))
    (hsum : ∀ z, ∑ j ∈ s, a j z = b.1 z) (ψ : Conf → ℝ) (ξ : Conf) (y z : ℂ) :
    ∑ j ∈ s, field ψ (a j) ξ y z = field ψ b.1 ξ y z := by
  have hb : (b.1 : ℂ → ℝ) = fun z => ∑ j ∈ s, a j z := (funext hsum).symm
  have hg : gradient (b.1 : ℂ → ℝ) z = ∑ j ∈ s, gradient (a j : ℂ → ℝ) z := by
    unfold gradient
    rw [hb,fderiv_fun_sum (fun j hj => ((hsm j hj).differentiable (by simp)) z),map_sum]
  by_cases he : y = z
  · simp only [field,ite_eq_left he,Finset.sum_add_distrib,← Finset.sum_smul,hsum, hg,Finset.smul_sum]
  · simp only [field,ite_eq_right he,add_zero,← Finset.sum_smul,hsum]

/-- The sum of mixed cell energies is exactly half the squared norm of the
occurrence gradient array at this separation. -/
theorem mixed_energy_eq_array {ι : Type*} (s : Finset ι) (C : ι → Cell)
    (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hC : ∀ j ∈ s, (C j).ψ = closePairMask θ ε ∧ (C j).b = b.1 ∧
      IsOpen (C j).inner ∧ tsupport ((C j).bi : ℂ → ℝ) ⊆ (C j).inner ∧
      tsupport ((C j).probe : ℂ → ℝ) ⊆ (C j).outer ∧ ContDiff ℝ ∞ ((C j).bi : ℂ → ℝ))
    (hsum : ∀ z, ∑ j ∈ s, (C j).bi z = b.1 z) :
    (∑ j ∈ s, ginForm.energy (coreEmbed (C j).F) (coreEmbed (C j).G)) =
      (1/2 : ℝ) * ‖arrayLp θ b hε hε'‖^2 := by
  let ψ := closePairMask θ ε
  have hψ := closePairMask_mem_Csector θ hε hε'
  let H (j : ι) (p : Conf × ℂ) := ⟪particleGrad (C j).F.1 p, particleGrad (C j).G.1 p⟫
  let a (q : (Conf × ℂ) × ℂ) := field ψ b.1 q.1.1 q.1.2 q.2
  have ha := array_memLp θ b hε hε'
  have hi : Integrable (fun q => ‖a q‖^2) arrayMeasure :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha
  have hh (j : ι) : ginForm.energy (coreEmbed (C j).F) (coreEmbed (C j).G) =
      (1/2 : ℝ) * ∫ p, H j p ∂m := UnmarkedForm.E_coreEmbed _ _
  simp_rw [hh]
  rw [← Finset.mul_sum, ← integral_finsetSum s
    (fun j _ => UnmarkedCore.integrable_particlePair (C j).F (C j).G)]
  rw [show ‖arrayLp θ b hε hε'‖^2 = ∫ q, ‖a q‖^2 ∂arrayMeasure from sq_lintegral_eq_l2 ha,
    arrayMeasure,Measure.integral_compProd hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_simple_occupied] with p hp
  change (∑ j ∈ s, H j p) = ∫ z, ‖field ψ b.1 p.1 p.2 z‖^2 ∂p.1.toMeasure
  have hcell (j : ι) (hj : j ∈ s) : H j p =
      ∫ z, ⟪field ψ (C j).bi p.1 p.2 z,field ψ b.1 p.1 p.2 z⟫ ∂p.1.toMeasure := by
    obtain ⟨hψj,hbj,hU,hsb,hsp,hsm⟩ := hC j hj
    have hb' : Differentiable ℝ (C j).b := by rw [hbj]; exact b.2.differentiable (by simp)
    have hk : (C j).ψ ∈ Csector := hψj ▸ hψ
    have he := cell_inner_eq_integral (C j) hk hb' (hsm.differentiable (by simp)) hU hsb hsp p.1 hp.ge
    rw [hψj,hbj] at he
    exact he
  rw [Finset.sum_congr rfl hcell,← integral_finsetSum s
    (fun j _ => integrable_inner_memLp (local_field_memLp ψ (C j).bi p.1 p.2)
      (local_field_memLp ψ b.1 p.1 p.2))]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (∑ j ∈ s, ⟪field ψ (C j).bi p.1 p.2 z,field ψ b.1 p.1 p.2 z⟫) = _
  rw [← sum_inner,field_sum s b (fun j hj => (hC j hj).2.2.2.2.2) hsum,
    real_inner_self_eq_norm_sq]

end Array


section Conclusion

/-- Construct the same concrete cells as in ChartEnergy and retain the
smoothness of each partition piece for differentiation of the finite sum. -/
theorem exists_smooth_cell_partition (θ b : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hb : ∀ z, 0 ≤ b.1 z) (hθ : ∀ z, 0 ≤ θ.1 z)
    (hbuffer : ∀ z x, x ∈ tsupport (b.1 : ℂ → ℝ) → ‖z-x‖ ≤ ε → θ.1 z = 1) :
    ∃ (s : Finset (tsupport (b.1 : ℂ → ℝ))) (C : (tsupport (b.1 : ℂ → ℝ)) → Cell),
      (∀ j, (C j).ψ = closePairMask θ ε ∧ (C j).b = b.1 ∧
        IsOpen (C j).inner ∧ tsupport ((C j).bi : ℂ → ℝ) ⊆ (C j).inner ∧
        tsupport ((C j).probe : ℂ → ℝ) ⊆ (C j).outer ∧ ContDiff ℝ ∞ ((C j).bi : ℂ → ℝ)) ∧
      ∀ z, ∑ j ∈ s, (C j).bi z = b.1 z := by
  obtain ⟨s,bi,hnonneg,hsupp,hsum⟩ := exists_test_partition b hb (r := ε^2/16) (by positivity)
  choose C hC using fun j => exists_concrete_cell θ b (bi j) hε hε' hθ hbuffer
    j.2 (hnonneg j) (hsupp j)
  refine ⟨s,C,fun j => ?_,fun z => ?_⟩
  · obtain ⟨hψ,hbi,hb,hU,hs,hp⟩ := hC j
    exact ⟨hψ,hb,hU,hs,hp,by rw [hbi]; exact (bi j).2⟩
  · simp_rw [fun j => (hC j).2.1]
    exact hsum z

/-- C5 on the actual killed occurrence transition of `GinConfKernel.P`.
The scalar right-hand side uses intensity (1/π) and the full planar
real gradient of the unmasked marked test. -/
theorem c5_ginibre (b : UnmarkedDense.Test) (hb : ∀ z, 0 ≤ b.1 z) (t : ℝ≥0) (ht : 0 < t) :
    ‖(memLp_liftedTest b).toLp (liftedTest b) -
        OccurrenceSemigroup.operator t ((memLp_liftedTest b).toLp (liftedTest b))‖^2 ≤
      (t : ℝ) * Real.pi⁻¹ * ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖^2 := by
  obtain ⟨θ,hθ,hbuffer⟩ := exists_theta b (ε := 1) one_pos
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlt (n : ℕ) : ε n < 1 := by
    dsimp [ε]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hlim : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n => (hp n).le) ?_
    intro n
    exact one_div_le_one_div_of_le (by positivity) (by dsimp; linarith)
  obtain ⟨s,C,hC,hsum⟩ : ∃ (s : ℕ → Finset (tsupport (b.1 : ℂ → ℝ)))
    (C : ℕ → (tsupport (b.1 : ℂ → ℝ)) → Cell),
      (∀ n j, (C n j).ψ = closePairMask θ (ε n) ∧ (C n j).b = b.1 ∧
        IsOpen (C n j).inner ∧ tsupport ((C n j).bi : ℂ → ℝ) ⊆ (C n j).inner ∧
        tsupport ((C n j).probe : ℂ → ℝ) ⊆ (C n j).outer ∧ ContDiff ℝ ∞ ((C n j).bi : ℂ → ℝ)) ∧
      ∀ n z, ∑ j ∈ s n, (C n j).bi z = b.1 z := by
    have hh (n : ℕ) := exists_smooth_cell_partition θ b (hp n) (hlt n) hb
      (fun z => (hθ z).1) (fun z x hx hz => hbuffer z x hx (hz.trans (hlt n).le))
    choose s C hs hsum using hh
    exact ⟨s,C,hs,hsum⟩
  have hE := array_energy_tendsto θ b hp hlt hlim
  have hmix (n : ℕ) := mixed_energy_eq_array (s n) (C n) θ b (hp n) (hlt n)
    (fun j _ => hC n j) (hsum n)
  refine c5_bound_of_partition_limit s C OccurrenceSemigroup.operator
    (fun n => maskedLift θ b (hp n) (hlt n)) _ (maskedLift_tendsto θ b hp hlt hlim) b.1
    (hE.congr (fun n => (hmix n).symm))
    (fun n u => operator_pairing_cells (s n) (C n) θ b (hp n) (hlt n) hb
      (fun j _ => ⟨(hC n j).1,(hC n j).2.1⟩) (hsum n) u)
    (fun n => by rw [OccurrenceSemigroup.operator_zero]; rfl)
    (fun d n => by simpa only [nsmul_eq_mul] using OccurrenceSemigroup.operator_subdivide d n)
    OccurrenceSemigroup.operator_symmetric OccurrenceSemigroup.operator_positive t ht
    (OccurrenceSemigroup.operator_norm_le t)

end Conclusion

end Ginibre.Dyn.ChartEnergyC5
