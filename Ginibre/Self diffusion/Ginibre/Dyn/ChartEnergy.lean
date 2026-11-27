import Ginibre.Dyn.DyadicSurvival
import Ginibre.Dyn.AtomBranches
import Ginibre.Dyn.NonCollisionCap
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Local chart pairings for the continuation of a single occurrence, and
logarithmic separation masks with count-weighted particle-gradient control.
-/

noncomputable section

namespace Ginibre.Dyn.ChartEnergy

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace ContDiff CompactlySupported
open Ginibre.ConfSpace Ginibre.Core
open Ginibre.Dyn.UnmarkedCore (D0 D0Subtype mu particleMeasure particleGrad)
open Ginibre.Dyn.UnmarkedForm (FormSpace coreEmbed)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.AtomBranches (Path «continue?»)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.DyadicSurvival (equilibrium avoid weightedVisit)

local notation "ρ" => Real.pi⁻¹

/-- The smooth composition and product needed for the nonnegative cell test. -/
theorem maskedStat_mem_Csector {ψ : Conf → ℝ} (hψ : ψ ∈ Csector)
    (b : UnmarkedDense.Test) (hb : ∀ z, 0 ≤ b.1 z) :
    (fun ξ : Conf => ψ ξ * ξ.stat b.1) ∈ Csector :=
  ConfQuasiRegular.mul_mem_Csector hψ (ConfFormNest.statisticCore b hb).2.1

private theorem positive_singleton_of_mem_open {ξ : Conf} {U V : Set ℂ}
    (hUV : U ⊆ V) (hU : 0 < ξ.toMeasure U) (hV : ξ.toMeasure V ≤ 1) :
    ∃ z ∈ U, ξ.toMeasure {z} = 1 := by
  obtain ⟨z, hzU, hz⟩ := Measure.nonempty_inter_support_of_pos hU
  refine ⟨z, hzU, le_antisymm ?_ (CompactCaps.one_le_singleton_of_mem_support ξ hz)⟩
  exact (measure_mono (singleton_subset_iff.2 (hUV hzU))).trans hV

private theorem eq_of_two_atoms_in {ξ : Conf} {V : Set ℂ} (hV : ξ.toMeasure V ≤ 1)
    {a b : ℂ} (haV : a ∈ V) (hbV : b ∈ V)
    (ha : 1 ≤ ξ.toMeasure {a}) (hb : 1 ≤ ξ.toMeasure {b}) : a = b := by
  by_contra hne
  have hj := measure_mono (μ := ξ.toMeasure)
    (union_subset (singleton_subset_iff.2 haV) (singleton_subset_iff.2 hbV))
  rw [measure_union (disjoint_singleton.2 hne) (measurableSet_singleton _)] at hj
  have hh := ((add_le_add ha hb).trans hj).trans hV
  norm_num at hh

private theorem restrict_eq_dirac_of_chart {ξ : Conf} {V : Set ℂ}
    (_hV : MeasurableSet V) {z : ℂ} (hz : z ∈ V)
    (h₁ : ξ.toMeasure {z} = 1) (h₂ : ξ.toMeasure V ≤ 1) :
    ξ.toMeasure.restrict V = Measure.dirac z := by
  have hle : Measure.dirac z ≤ ξ.toMeasure.restrict V := by
    apply Measure.le_iff.2
    intro B hB
    rw [Measure.restrict_apply hB, Measure.dirac_apply' _ hB]
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB, Pi.one_apply, ← h₁]
      exact measure_mono (singleton_subset_iff.2 ⟨hzB, hz⟩)
    · simp [hzB]
  have hs : (ξ.toMeasure.restrict V) univ = 1 := by
    apply le_antisymm
    · simpa only [Measure.restrict_apply_univ] using h₂
    · simpa using hle univ
  let : IsFiniteMeasure (ξ.toMeasure.restrict V) := ⟨hs ▸ ENNReal.one_lt_top⟩
  exact (Measure.eq_of_le_of_measure_univ_eq hle (by simp [hs])).symm

private theorem stat_chart {ξ : Conf} {V : Set ℂ} (hV : MeasurableSet V)
    {z : ℂ} (hz : z ∈ V) (h₁ : ξ.toMeasure {z} = 1) (h₂ : ξ.toMeasure V ≤ 1)
    (b : C_c(ℂ, ℝ)) (hb : ∀ a ∉ V, b a = 0) :
    ξ.stat b = b z := by
  change (∫ a, b a ∂ξ.toMeasure) = b z
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hb,
    restrict_eq_dirac_of_chart hV hz h₁ h₂, integral_dirac]

/-- If the same bounded chart contains a unique atom throughout a closed
segment, its continuation stays in that chart, including both endpoints. -/
theorem continue_of_chart {w : Path} {t : ℝ≥0} {U V : Set ℂ}
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    (hchart : ∀ q ∈ Icc (0 : ℝ≥0) t,
      0 < (w q).toMeasure U ∧ (w q).toMeasure V ≤ 1)
    {z : ℂ} (hz : z ∈ V) (hz1 : (w 0).toMeasure {z} = 1) :
    ∃ y ∈ U, (w t).toMeasure {y} = 1 ∧ «continue?» w 0 t z = some y := by
  have hocc (q : ↥(uIcc (0 : ℝ≥0) t)) :
      ∃ a ∈ U, (w q.val).toMeasure {a} = 1 := by
    have hq : q.val ∈ Icc 0 t := by
      simpa only [uIcc_of_le zero_le] using q.property
    exact positive_singleton_of_mem_open (subset_closure.trans hUV) (hchart _ hq).1 (hchart _ hq).2
  choose a haU ha using hocc
  let c (q : ↥(uIcc (0 : ℝ≥0) t)) : ↥(closure U) := ⟨a q, subset_closure (haU q)⟩
  have hc : Continuous c := by
    have : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp hUc
    apply continuous_of_isClosed_graph
    have he : c.graph =
        (fun p : ↥(uIcc (0 : ℝ≥0) t) × ↥(closure U) => (w p.1.val, p.2.val)) ⁻¹'
          {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}} := by
      ext ⟨q,y⟩
      change c q = y ↔ 1 ≤ (w q.val).toMeasure {y.val}
      constructor
      · rintro rfl
        exact (ha q).ge
      · intro hy
        have hq : q.val ∈ Icc 0 t := by
          simpa only [uIcc_of_le zero_le] using q.property
        exact Subtype.ext (eq_of_two_atoms_in (hchart _ hq).2
          (hUV (subset_closure (haU q))) (hUV y.property) (ha q).ge hy)
    rw [he]
    exact (by simpa using AtomBranches.isClosed_singleton_ge 1 :
      IsClosed {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}}).preimage
      ((w.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  let b : C(↥(uIcc (0 : ℝ≥0) t), ℂ) := ⟨a, continuous_subtype_val.comp hc⟩
  refine ⟨a ⟨t,right_mem_uIcc⟩, haU _,ha ⟨t,right_mem_uIcc⟩,AtomBranches.continue_eq_some_iff_segment.mpr
    ⟨b,?_,rfl,ha⟩⟩
  exact eq_of_two_atoms_in (hchart 0 ⟨le_rfl,zero_le⟩).2
    (hUV (subset_closure (haU _))) hz (ha ⟨0,left_mem_uIcc⟩).ge hz1.ge

/-- A trajectory test evaluated at the continued atom, and zero on failure. -/
def endTest (t : ℝ≥0) (f : Conf × ℂ → ℝ) (p : Path × ℂ) : ℝ :=
  match AtomBranches.endpoint (p.1, 0, t, p.2) with
  | Sum.inl z => f (p.1 t,z)
  | Sum.inr () => 0

theorem measurable_endTest (t : ℝ≥0) {f : Conf × ℂ → ℝ} (hf : Measurable f) :
    Measurable (endTest t f) := by
  classical
  let args (p : Path × ℂ) : AtomBranches.EndpointInput := (p.1,0,t,p.2)
  have ha : Measurable args := by fun_prop
  let out (p : Path × ℂ) := Sum.elim id (fun _ : Unit => (0 : ℂ)) (AtomBranches.endpoint (args p))
  have ho : Measurable out := (measurable_id.sumElim measurable_const).comp
    (AtomBranches.measurable_endpoint.comp ha)
  have hb : MeasurableSet {p : Path × ℂ | «continue?» p.1 0 t p.2 = none} :=
    AtomBranches.measurableSet_continue_none.preimage ha
  have hm : Measurable (fun p : Path × ℂ => f (p.1 t, out p)) :=
    hf.comp ((by fun_prop : Measurable (fun p : Path × ℂ => p.1 t)).prodMk ho)
  have he : endTest t f = fun p : Path × ℂ =>
      if «continue?» p.1 0 t p.2 = none then 0 else f (p.1 t,out p) := by
    funext p
    cases h : «continue?» p.1 0 t p.2 <;> simp [endTest, AtomBranches.endpoint, out, args, h]
  rw [he]
  exact measurable_const.ite hb hm

private theorem norm_endTest_le (t : ℝ≥0) {f : Conf × ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ q, ‖f q‖ ≤ M) (p : Path × ℂ) :
    ‖endTest t f p‖ ≤ M := by
  unfold endTest
  rcases AtomBranches.endpoint (p.1,0,t,p.2) with y | ⟨⟩
  · exact hf _
  · simpa using hM

/-- The single-cell trajectory pairing before integration over equilibrium. -/
def sheet (t : ℝ≥0) (ψ : Conf → ℝ) (b : C_c(ℂ,ℝ)) (f : Conf × ℂ → ℝ)
    (w : Path) : ℝ :=
  ∫ z, (ψ (w 0) * b z) * endTest t f (w,z) ∂(w 0).toMeasure

theorem measurable_sheet (t : ℝ≥0) {ψ : Conf → ℝ} (hψ : Measurable ψ)
    (b : C_c(ℂ,ℝ)) {f : Conf × ℂ → ℝ} (hf : Measurable f) :
    Measurable (sheet t ψ b f) := by
  have h : Measurable (fun p : Path × ℂ =>
      (ψ (p.1 0) * b p.2) * endTest t f p) :=
    ((hψ.comp (by fun_prop)).mul (b.continuous.measurable.comp measurable_snd)).mul
      (measurable_endTest t hf)
  exact (h.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Campbell.confKernel.comap (fun w : Path => w 0)
      (ContinuousMap.measurable_eval 0))).measurable

private theorem norm_sheet_le_mul (t : ℝ≥0) {ψ : Conf → ℝ} (hψ : ∀ ξ, 0 ≤ ψ ξ)
    (b : C_c(ℂ,ℝ)) (hb : ∀ z, 0 ≤ b z)
    {f : Conf × ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ q, ‖f q‖ ≤ M) (w : Path) :
    ‖sheet t ψ b f w‖ ≤ M * (ψ (w 0) * (w 0).stat b) := by
  rw [sheet]
  refine (norm_integral_le_of_norm_le (((w 0).integrable b).const_mul (M * ψ (w 0))) ?_).trans_eq ?_
  · exact ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hψ _) (hb _))]
      calc
        _ ≤ (ψ (w 0) * b z) * M :=
          mul_le_mul_of_nonneg_left (norm_endTest_le t hM hf (w,z)) (mul_nonneg (hψ _) (hb _))
        _ = _ := by ring
  · rw [integral_const_mul]
    change M * ψ (w 0) * (w 0).stat b = _
    ring

/-- The exact pointwise pairing on a surviving chart, with the chosen
test supported in the inner region and the terminal probe supported in the
larger region. -/
theorem sheet_eq_on_chart {t : ℝ≥0} {w : Path} {U V : Set ℂ}
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hVm : MeasurableSet V)
    (hchart : ∀ q ∈ Icc (0 : ℝ≥0) t,
      0 < (w q).toMeasure U ∧ (w q).toMeasure V ≤ 1)
    (ψ : Conf → ℝ) (bi probe : C_c(ℂ, ℝ)) (b : ℂ → ℝ)
    (hi : ∀ z ∉ U, bi z = 0) (hp : ∀ z ∉ V, probe z = 0)
    (hflat : ∀ z ∈ U, probe z = b z) :
    sheet t ψ bi (fun q => ψ q.1 * b q.2) w =
      (ψ (w 0) * (w 0).stat bi) * (ψ (w t) * (w t).stat probe) := by
  obtain ⟨z,hz,hz1⟩ := positive_singleton_of_mem_open (subset_closure.trans hUV)
    (hchart 0 ⟨le_rfl,zero_le⟩).1 (hchart 0 ⟨le_rfl,zero_le⟩).2
  have hzV : z ∈ V := hUV (subset_closure hz)
  obtain ⟨y,hy,hy1,he⟩ := continue_of_chart hUc hUV hchart hzV hz1
  have hiV : ∀ z ∉ V, bi z = 0 := fun z hz => hi z fun hzU => hz (hUV (subset_closure hzU))
  have hI := stat_chart hVm hzV hz1 (hchart 0 ⟨le_rfl,zero_le⟩).2 bi hiV
  have hP := stat_chart hVm (hUV (subset_closure hy)) hy1
    (hchart t ⟨zero_le,le_rfl⟩).2 probe hp
  rw [hI, hP, hflat y hy, sheet]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hiV z hz,mul_zero,zero_mul]),
    restrict_eq_dirac_of_chart hVm hzV hz1 (hchart 0 ⟨le_rfl,zero_le⟩).2, integral_dirac]
  simp [endTest, AtomBranches.endpoint, he]


section Pairing

/-- Path integral of the deterministically continued single-cell test. -/
def cellPair (t : ℝ≥0) (ψ : Conf → ℝ) (bi : C_c(ℂ, ℝ)) (b : ℂ → ℝ) : ℝ :=
  ∫ w, sheet t ψ bi (fun q => ψ q.1 * b q.2) w ∂equilibrium

private theorem incl_core_ae (F : D0Subtype mu) :
    (⇑(ginForm.incl (coreEmbed F))) =ᵐ[mu] F.1 := by
  change (⇑(UnmarkedForm.i (coreEmbed F))) =ᵐ[mu] F.1
  rw [UnmarkedForm.i_coreEmbed]
  exact MemLp.coeFn_toLp F.2.2.1

private theorem integral_unmarked_pair (F G : D0Subtype mu) (t : ℝ≥0) (ht : 0 < t)
    {M : ℝ} (hG : ∀ ξ, ‖G.1 ξ‖ ≤ M) :
    (∫ w : Path, F.1 (w 0) * G.1 (w t) ∂equilibrium) =
      ⟪ginForm.incl (coreEmbed F), ginForm.semigroup t (ginForm.incl (coreEmbed G))⟫ := by
  let J : Measure (Conf × Path) := mu ⊗ₘ P
  let u := ginForm.incl (coreEmbed F)
  let v := ginForm.incl (coreEmbed G)
  have hFd : Measurable F.1 := F.2.1.1
  have hGd : Measurable G.1 := G.2.1.1
  have hstart : MeasurePreserving (Prod.fst : Conf × Path → Conf) J mu :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hpath : MeasurePreserving (Prod.snd : Conf × Path → Path) J equilibrium :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  have hJt : MeasurePreserving (fun p : Conf × Path => p.2 t) J mu :=
    (DyadicSurvival.equilibrium_eval t).comp hpath
  have hEval : ∀ᵐ p : Conf × Path ∂J, p.2 0 = p.1 := by
    have hm : MeasurableSet {p : Conf × Path | p.2 0 = p.1} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_fst
    exact (Measure.ae_compProd_iff hm).mpr (Eventually.of_forall GinConfKernel.P_normal)
  have hge : DyadicSurvival.eventOp univ MeasurableSet.univ t v = ginForm.semigroup t v := by
    have hv : v = G.2.2.1.toLp G.1 := UnmarkedForm.i_coreEmbed G
    rw [hv]
    apply Lp.ext
    have hqc := (GinConfAssociation.P_representsQC t ht G.1 hGd
      ⟨M, fun ξ => by simpa only [Real.norm_eq_abs] using hG ξ⟩ G.2.2.1).2.2
    have hrow (x : Conf) : (∫ w : Path, G.1 (w t) ∂P x) =
        Dirichlet.ClosedForm.act (Dirichlet.DiffusionUniqueness.pt P t) G.1 x := by
      rw [Dirichlet.ClosedForm.act, Dirichlet.DiffusionUniqueness.pt]
      change _ = ∫ y, G.1 y ∂(P.map (fun w : Path => w t)) x
      rw [Kernel.map_apply _ (ContinuousMap.measurable_eval t),
        integral_map (ContinuousMap.measurable_eval t).aemeasurable hGd.aestronglyMeasurable]
    filter_upwards [DyadicSurvival.eventOp_row_test univ MeasurableSet.univ t G.2.2.1, hqc] with x hx hy
    rw [hx, hy, Measure.restrict_univ, hrow]
  change _ = ⟪u, ginForm.semigroup t v⟫
  rw [← hge, DyadicSurvival.inner_eventOp univ MeasurableSet.univ t u v]
  have hm : Measurable (fun w : Path => F.1 (w 0) * G.1 (w t)) :=
    (hFd.comp (ContinuousMap.measurable_eval 0)).mul (hGd.comp (ContinuousMap.measurable_eval t))
  rw [← hpath.map_eq, integral_map hpath.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hEval, hstart.quasiMeasurePreserving.ae (incl_core_ae F),
    hJt.quasiMeasurePreserving.ae (incl_core_ae G)] with p hp hF hG'
  change F.1 (p.2 0) * G.1 (p.2 t) =
    u p.1 * univ.indicator (fun w : Path => v (w t)) p.2
  rw [hp, indicator_of_mem (mem_univ _), hF, hG']

private theorem integral_start_pair (F G : D0Subtype mu) :
    (∫ w : Path, F.1 (w 0) * G.1 (w 0) ∂equilibrium) =
      ⟪ginForm.incl (coreEmbed F), ginForm.incl (coreEmbed G)⟫ := by
  have hp := DyadicSurvival.equilibrium_eval 0
  have hm : Measurable (fun ξ : Conf => F.1 ξ * G.1 ξ) := F.2.1.1.mul G.2.1.1
  calc
    _ = ∫ ξ, F.1 ξ * G.1 ξ ∂(equilibrium.map (Dirichlet.DiffusionUniqueness.ev 0)) :=
      (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ ξ, F.1 ξ * G.1 ξ ∂mu :=
      congrArg (fun ν : Measure Conf => ∫ ξ, F.1 ξ * G.1 ξ ∂ν) hp.map_eq
    _ = _ := ?_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [incl_core_ae F, incl_core_ae G] with ξ hF hG
  simp [hF, hG, mul_comm]

/-- Exact hypotheses of the single-cell comparison. Geometry and core
membership are recorded for the actual projected tests and plateau. -/
structure Cell where
  ψ : Conf → ℝ
  ψ_measurable : Measurable ψ
  ψ_nonneg : ∀ ξ, 0 ≤ ψ ξ
  bi : C_c(ℂ,ℝ)
  bi_nonneg : ∀ z, 0 ≤ bi z
  b : ℂ → ℝ
  b_measurable : Measurable b
  probe : C_c(ℂ,ℝ)
  inner : Set ℂ
  outer : Set ℂ
  compact_inner : IsCompact (closure inner)
  nested : closure inner ⊆ outer
  outer_measurable : MeasurableSet outer
  bi_zero : ∀ z ∉ inner, bi z = 0
  probe_zero : ∀ z ∉ outer, probe z = 0
  probe_flat : ∀ z ∈ inner, probe z = b z
  F_mem : (fun ξ => ψ ξ * ξ.stat bi) ∈ D0 mu
  G_mem : (fun ξ => ψ ξ * ξ.stat probe) ∈ D0 mu
  M : ℝ
  M_nonneg : 0 ≤ M
  terminal_le : ∀ q : Conf × ℂ, ‖ψ q.1 * b q.2‖ ≤ M
  probe_le : ∀ ξ, ‖ψ ξ * ξ.stat probe‖ ≤ M
  u : Conf → ℝ
  u_cont : Continuous u
  plateau : ∀ ξ, ψ ξ * ξ.stat bi ≠ 0 → u ξ = 1
  counts : ∀ ξ, (1 : ℝ) / 2 ≤ u ξ →
    0 < ξ.toMeasure inner ∧ ξ.toMeasure outer ≤ 1
  κ : FormSpace
  κ_bounds : ∀ᵐ ξ ∂mu, ginForm.incl κ ξ ∈ Icc (0 : ℝ) 1
  κ_one : ∀ᵐ ξ ∂mu, u ξ = 1 → ginForm.incl κ ξ = 1
  κ_zero : ∀ᵐ ξ ∂mu, u ξ < 1 / 2 → ginForm.incl κ ξ = 0

def Cell.F (c : Cell) : D0Subtype mu := ⟨_,c.F_mem⟩
def Cell.G (c : Cell) : D0Subtype mu := ⟨_,c.G_mem⟩
def Cell.exit (c : Cell) : Set Conf := {ξ | c.u ξ < 1 / 2}

private theorem Cell.open_exit (c : Cell) : IsOpen c.exit := isOpen_lt c.u_cont continuous_const

private theorem Cell.F_nonneg (c : Cell) (ξ : Conf) : 0 ≤ c.F.1 ξ :=
  mul_nonneg (c.ψ_nonneg ξ) (integral_nonneg c.bi_nonneg)

private theorem Cell.norm_sheet_le (c : Cell) (t : ℝ≥0) (w : Path) :
    ‖sheet t c.ψ c.bi (fun q => c.ψ q.1 * c.b q.2) w‖ ≤ c.M * c.F.1 (w 0) :=
  norm_sheet_le_mul t c.ψ_nonneg c.bi c.bi_nonneg c.M_nonneg c.terminal_le w

private theorem Cell.sheet_eq_of_avoid (c : Cell) {t : ℝ≥0} {w : Path}
    (hw : w ∈ avoid c.exit t) :
    sheet t c.ψ c.bi (fun q => c.ψ q.1 * c.b q.2) w = c.F.1 (w 0) * c.G.1 (w t) :=
  sheet_eq_on_chart c.compact_inner c.nested c.outer_measurable
    (fun q hq => c.counts _ (le_of_not_gt (hw q hq.2)))
    c.ψ c.bi c.probe c.b c.bi_zero c.probe_zero c.probe_flat

private theorem Cell.sheet_zero_time (c : Cell) (w : Path) :
    sheet 0 c.ψ c.bi (fun q => c.ψ q.1 * c.b q.2) w = c.F.1 (w 0) * c.G.1 (w 0) := by
  by_cases hf : c.F.1 (w 0) = 0
  · have h := c.norm_sheet_le 0 w
    rw [hf,mul_zero] at h
    rw [norm_le_zero_iff] at h
    rw [h,hf,zero_mul]
  · apply c.sheet_eq_of_avoid
    intro q hq
    have hq' : q = 0 := le_antisymm hq zero_le
    subst q
    have hp := c.plateau (w 0) hf
    simp only [Cell.exit,mem_ofPred_eq,hp]
    norm_num

private theorem Cell.integrable_start (c : Cell) :
    Integrable (fun w : Path => c.F.1 (w 0)) equilibrium :=
  (c.F_mem.2.1.comp_measurePreserving (DyadicSurvival.equilibrium_eval 0)).integrable (by norm_num)

private theorem Cell.integrable_sheet (c : Cell) (t : ℝ≥0) :
    Integrable (sheet t c.ψ c.bi (fun q => c.ψ q.1 * c.b q.2)) equilibrium :=
  (c.integrable_start.const_mul c.M).mono'
    (measurable_sheet t c.ψ_measurable c.bi
      ((c.ψ_measurable.comp measurable_fst).mul (c.b_measurable.comp measurable_snd))).aestronglyMeasurable
    (Eventually.of_forall (c.norm_sheet_le t))

private theorem Cell.integrable_pair (c : Cell) (t : ℝ≥0) :
    Integrable (fun w : Path => c.F.1 (w 0) * c.G.1 (w t)) equilibrium :=
  (c.integrable_start.const_mul c.M).mono'
    ((c.F_mem.1.1.comp (ContinuousMap.measurable_eval 0)).mul
      (c.G_mem.1.1.comp (ContinuousMap.measurable_eval t))).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [norm_mul, Real.norm_of_nonneg (c.F_nonneg _),mul_comm c.M]
      exact mul_le_mul_of_nonneg_left (c.probe_le _) (c.F_nonneg _))

private theorem Cell.weightedVisit_ae_eq (c : Cell) (t : ℝ≥0) :
    weightedVisit c.exit t (ginForm.incl (coreEmbed c.F)) =
      ∫ w in (avoid c.exit t)ᶜ, c.F.1 (w 0) ∂equilibrium := by
  unfold weightedVisit
  exact integral_congr_ae (((DyadicSurvival.equilibrium_eval 0).quasiMeasurePreserving.ae
    (incl_core_ae c.F)).filter_mono (ae_mono Measure.restrict_le_self))

/-- The exact single-cell pairing error is bounded by twice the common
terminal bound times the weighted probability of leaving that cell. -/
theorem Cell.pairing_error (c : Cell) (t : ℝ≥0) (ht : 0 < t) :
    ‖cellPair t c.ψ c.bi c.b -
        ⟪ginForm.incl (coreEmbed c.F), ginForm.semigroup t (ginForm.incl (coreEmbed c.G))⟫‖ ≤
      (2 * c.M) * weightedVisit c.exit t (ginForm.incl (coreEmbed c.F)) := by
  rw [← integral_unmarked_pair c.F c.G t ht c.probe_le, cellPair,
    ← integral_sub (c.integrable_sheet t) (c.integrable_pair t), c.weightedVisit_ae_eq t]
  let A := (avoid c.exit t)ᶜ
  have hA : MeasurableSet A := (DyadicSurvival.measurableSet_avoid c.open_exit t).compl
  have hi : Integrable (A.indicator (fun w : Path => (2 * c.M) * c.F.1 (w 0))) equilibrium :=
    (c.integrable_start.const_mul _).indicator hA
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun w => ?_)).trans_eq ?_
  · by_cases hw : w ∈ avoid c.exit t
    · rw [c.sheet_eq_of_avoid hw,sub_self,norm_zero,indicator_of_notMem (show w ∉ A from fun h => h hw)]
    · rw [indicator_of_mem (show w ∈ A from hw)]
      calc
        _ ≤ ‖sheet t c.ψ c.bi (fun q => c.ψ q.1 * c.b q.2) w‖ +
            ‖c.F.1 (w 0) * c.G.1 (w t)‖ := norm_sub_le _ _
        _ ≤ c.M * c.F.1 (w 0) + c.M * c.F.1 (w 0) := by
          apply add_le_add (c.norm_sheet_le t w)
          rw [norm_mul, Real.norm_of_nonneg (c.F_nonneg _),mul_comm c.M]
          exact mul_le_mul_of_nonneg_left (c.probe_le _) (c.F_nonneg _)
        _ = _ := by ring
  · rw [integral_indicator hA, integral_const_mul]

/-- The single-cell loss has the mixed unmarked energy as its small-time
secant, using the actual occurrence continuation under the fixed path law. -/
theorem Cell.secant (c : Cell) :
    Tendsto (fun t : ℝ => t⁻¹ *
      (cellPair 0 c.ψ c.bi c.b - cellPair t.toNNReal c.ψ c.bi c.b))
      (𝓝[>] 0) (𝓝 (ginForm.energy (coreEmbed c.F) (coreEmbed c.G))) := by
  let F := coreEmbed c.F
  let G := coreEmbed c.G
  let err (t : ℝ) := cellPair t.toNNReal c.ψ c.bi c.b -
      ⟪ginForm.incl F, ginForm.semigroup t.toNNReal (ginForm.incl G)⟫
  have hFsupport : ∀ᵐ ξ ∂mu, ginForm.incl F ξ ≠ 0 → c.u ξ = 1 :=
    (incl_core_ae c.F).mono fun ξ h hne => c.plateau ξ (by
      change ginForm.incl (coreEmbed c.F) ξ ≠ 0 at hne
      rw [h] at hne
      exact hne)
  have hFe : ginForm.energy F c.κ = 0 :=
    DyadicSurvival.plateau_energy_eq_zero F c.κ (by
      filter_upwards [hFsupport,c.κ_one] with ξ hF hκ using fun h => hκ (hF h))
  have hv := DyadicSurvival.weighted_visit_open_isLittleO_of_plateau c.u c.u_cont F c.κ
    ((incl_core_ae c.F).mono fun ξ h => by rw [h]; exact c.F_nonneg ξ)
    c.κ_bounds hFsupport c.κ_one c.κ_zero hFe
  have hb : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) err
      (fun t : ℝ => weightedVisit c.exit t.toNNReal (ginForm.incl F)) := by
    apply Asymptotics.IsBigO.of_bound (2 * c.M)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := c.pairing_error t.toNNReal (Real.toNNReal_pos.mpr ht)
    exact h.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (mul_nonneg (by norm_num) c.M_nonneg))
  have hErr : Tendsto (fun t : ℝ => t⁻¹ * err t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, div_eq_mul_inv, mul_comm] using
      (hb.trans_isLittleO hv).tendsto_div_nhds_zero
  have hmain := Dirichlet.LocalHuntContinuity.bilinear_secant ginForm G F
  rw [ginForm.energy_symm G F] at hmain
  have h0 : cellPair 0 c.ψ c.bi c.b = ⟪ginForm.incl F, ginForm.incl G⟫ := by
    unfold cellPair
    exact (integral_congr_ae (Eventually.of_forall c.sheet_zero_time)).trans (integral_start_pair c.F c.G)
  simpa only [sub_zero] using (hmain.sub hErr).congr (fun t => by
    rw [h0, inner_sub_left, real_inner_comm (ginForm.incl F) (ginForm.incl G),
      real_inner_comm (ginForm.incl F) (ginForm.semigroup t.toNNReal (ginForm.incl G))]
    dsimp [err]
    ring)

end Pairing


section Assembly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite partition of the marked pairing gives the sum of the local
unmarked energies. The pairing identity is the integration interface for MK. -/
theorem secant_of_cell_partition {ι : Type*} (s : Finset ι) (c : ι → Cell)
    (T : ℝ≥0 → H →L[ℝ] H) (f : H)
    (hpair : ∀ t : ℝ≥0,
      ⟪f,T t f⟫ = ∑ j ∈ s, cellPair t (c j).ψ (c j).bi (c j).b)
    (hzero : T 0 f = f) :
    Tendsto (fun t : ℝ => t⁻¹ * ⟪f, f - T t.toNNReal f⟫) (𝓝[>] 0)
      (𝓝 (∑ j ∈ s, ginForm.energy (coreEmbed (c j).F) (coreEmbed (c j).G))) := by
  have h := tendsto_finsetSum s (fun j _ => (c j).secant)
  have h0 : ⟪f,f⟫ = ∑ j ∈ s, cellPair 0 (c j).ψ (c j).bi (c j).b := by
    simpa only [hzero] using hpair 0
  refine h.congr fun t => ?_
  rw [inner_sub_right, h0, hpair, ← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Finite-time estimate from a right secant and symmetric positive
subdivision. No stochastic continuity of the occurrence operator is needed. -/
theorem loss_le_of_right_secant (T : ℝ≥0 → H →L[ℝ] H) (f : H) (L : ℝ)
    (hsub : ∀ (d : ℝ≥0) (n : ℕ), T ((n : ℝ≥0) * d) = T d ^ n)
    (hsym : ∀ d, (T d).toLinearMap.IsSymmetric)
    (hpos : ∀ d v, 0 ≤ ⟪v, T d v⟫)
    (hsec : Tendsto (fun t : ℝ => t⁻¹ * ⟪f, f - T t.toNNReal f⟫) (𝓝[>] 0) (𝓝 L))
    (t : ℝ≥0) (ht : 0 < t) :
    ⟪f, f - T t f⟫ ≤ (t : ℝ) * L := by
  let d (n : ℕ) : ℝ≥0 := t / (n+1)
  have hdpos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  have hdlim : Tendsto (fun n : ℕ => (d n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => hdpos n⟩
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    simpa only [mul_zero,d,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,
      NNReal.coe_one,mul_one_div] using h
  apply ge_of_tendsto ((hsec.comp hdlim).const_mul (t : ℝ))
  refine Eventually.of_forall fun n => ?_
  have he : (n+1 : ℝ≥0) * d n = t := by
    dsimp [d]
    field_simp
  have hp := DyadicSurvival.power_loss_le (T (d n)) (hsym (d n)) (hpos (d n)) f (n+1)
  rw [← hsub, Nat.cast_add, Nat.cast_one, he] at hp
  have hreal : (t : ℝ) * (d n : ℝ)⁻¹ = (n : ℝ) + 1 := by
    have hh : ((n : ℝ) + 1) * (d n : ℝ) = (t : ℝ) := by exact_mod_cast he
    have hn : (d n : ℝ) ≠ 0 := by exact_mod_cast (hdpos n).ne'
    rw [← hh,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  simpa only [Function.comp_apply,Real.toNNReal_coe,← mul_assoc,hreal,Nat.cast_add,Nat.cast_one]
    using hp

private theorem sq_norm_loss_le (A : H →L[ℝ] H) (hA : ‖A‖ ≤ 1) (f : H) :
    ‖f - A f‖ ^ 2 ≤ 2 * ⟪f, f - A f⟫ := by
  have ha : ‖A f‖ ≤ ‖f‖ :=
    (A.le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg f))
  have ha2 := pow_le_pow_left₀ (norm_nonneg (A f)) ha 2
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith

/-- The finite-chart estimate with its MK interfaces exposed individually.
The small-time limit is the sum of the mixed cell energies. -/
theorem finite_partition_loss_sq_le {ι : Type*} (s : Finset ι) (c : ι → Cell)
    (T : ℝ≥0 → H →L[ℝ] H) (f : H)
    (hpair : ∀ t : ℝ≥0,
      ⟪f,T t f⟫ = ∑ j ∈ s, cellPair t (c j).ψ (c j).bi (c j).b)
    (hzero : T 0 f = f)
    (hsub : ∀ (d : ℝ≥0) (n : ℕ), T ((n : ℝ≥0) * d) = T d ^ n)
    (hsym : ∀ d, (T d).toLinearMap.IsSymmetric)
    (hpos : ∀ d v, 0 ≤ ⟪v,T d v⟫)
    (t : ℝ≥0) (ht : 0 < t) (hcontract : ‖T t‖ ≤ 1) :
    ‖f - T t f‖ ^ 2 ≤ 2 * (t : ℝ) *
      (∑ j ∈ s, ginForm.energy (coreEmbed (c j).F) (coreEmbed (c j).G)) := by
  have h := loss_le_of_right_secant T f _ hsub hsym hpos
    (secant_of_cell_partition s c T f hpair hzero) t ht
  linarith [sq_norm_loss_le (T t) hcontract f]

/-- Final removal of the mask, conditional on the analytic and MK inputs.
The energy is in the normalization of (C5.2), with its prefactor one half. -/
theorem c5_bound_of_partition_limit {ι : Type*} (s : ℕ → Finset ι) (c : ℕ → ι → Cell)
    (T : ℝ≥0 → H →L[ℝ] H) (f : ℕ → H) (bUp : H)
    (hval : Tendsto f atTop (𝓝 bUp)) (b : ℂ → ℝ)
    (hE : Tendsto (fun n => ∑ j ∈ s n,
          ginForm.energy (coreEmbed (c n j).F) (coreEmbed (c n j).G))
        atTop (𝓝 ((ρ / 2) * ∫ z, ‖gradient b z‖ ^ 2)))
    (hpair : ∀ n (t : ℝ≥0),
      ⟪f n,T t (f n)⟫ = ∑ j ∈ s n, cellPair t (c n j).ψ (c n j).bi (c n j).b)
    (hzero : ∀ n, T 0 (f n) = f n)
    (hsub : ∀ (d : ℝ≥0) (n : ℕ), T ((n : ℝ≥0) * d) = T d ^ n)
    (hsym : ∀ d, (T d).toLinearMap.IsSymmetric)
    (hpos : ∀ d v, 0 ≤ ⟪v,T d v⟫)
    (t : ℝ≥0) (ht : 0 < t) (hcontract : ‖T t‖ ≤ 1) :
    ‖bUp - T t bUp‖ ^ 2 ≤ (t : ℝ) * ρ * ∫ z, ‖gradient b z‖ ^ 2 := by
  have hleft := (hval.sub ((T t).continuous.continuousAt.tendsto.comp hval)).norm.pow 2
  have hright := hE.const_mul (2 * (t : ℝ))
  have h := le_of_tendsto_of_tendsto' hleft hright
    (fun n => finite_partition_loss_sq_le (s n) (c n) T (f n) (hpair n)
      (hzero n) hsub hsym hpos t ht hcontract)
  convert h using 1; ring

end Assembly


section LogarithmicCutoff

private abbrev bumpScalar : ℝ → ℝ := ConfFormNest.nestCutoff

private theorem bumpScalar_smooth : ContDiff ℝ ∞ bumpScalar :=
  ConfFormNest.nestCutoff.contDiff

theorem exists_nestCutoff_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖deriv ConfFormNest.nestCutoff s‖ ≤ M := by
  obtain ⟨M,hM⟩ := ConfFormNest.nestCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (bumpScalar_smooth.continuous_deriv (by simp))
  exact ⟨max M 0,le_max_right _ _,fun s => (hM s).trans (le_max_left _ _)⟩

private theorem bumpScalar_plateau {s : ℝ} (hs : ‖s‖ ≤ 1 / 2) : bumpScalar s = 1 :=
  ConfFormNest.nestCutoff.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall,dist_zero_right])

private theorem bumpScalar_eq_zero {s : ℝ} (hs : 1 ≤ ‖s‖) : bumpScalar s = 0 := by
  apply Function.notMem_support.mp
  rw [ConfFormNest.nestCutoff.support_eq,Metric.mem_ball,dist_zero_right]
  exact not_lt_of_ge hs

/-- Scalar transition with a unit plateau to the left of zero and zero from
one onwards. The junction lies inside the plateau of the smooth bump. -/
def logStep (s : ℝ) : ℝ := if s ≤ 0 then 1 else bumpScalar s

theorem logStep_smooth : ContDiff ℝ ∞ logStep := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_trichotomy s 0 with h | rfl | h
  · apply contDiffAt_const.congr_of_eventuallyEq
    exact (eventually_lt_nhds h).mono fun x hx => ite_eq_left hx.le
  · apply contDiffAt_const.congr_of_eventuallyEq
    have h : {x : ℝ | ‖x‖ < 1 / 2} ∈ 𝓝 (0 : ℝ) := by
      apply (isOpen_lt continuous_norm continuous_const).mem_nhds
      simp
    filter_upwards [h] with x hx
    by_cases he : x ≤ 0
    · exact ite_eq_left he
    · exact (ite_eq_right he).trans (bumpScalar_plateau hx.le)
  · apply bumpScalar_smooth.contDiffAt.congr_of_eventuallyEq
    exact (eventually_gt_nhds h).mono fun x hx => ite_eq_right (not_le_of_gt hx)

theorem logStep_mem_Icc (s : ℝ) : logStep s ∈ Icc (0 : ℝ) 1 := by
  unfold logStep
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨ConfFormNest.nestCutoff.nonneg,ConfFormNest.nestCutoff.le_one⟩

theorem logStep_eq_zero {s : ℝ} (hs : 1 ≤ s) : logStep s = 0 := by
  rw [logStep,ite_eq_right (by linarith : ¬s ≤ 0)]
  exact bumpScalar_eq_zero (hs.trans (Real.le_norm_self s))

theorem exists_logStep_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖deriv logStep s‖ ≤ C := by
  obtain ⟨B,hB⟩ := ConfFormNest.nestCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (bumpScalar_smooth.continuous_deriv (by simp))
  refine ⟨max B 0,le_max_right _ _,fun s => ?_⟩
  rcases lt_trichotomy s 0 with h | rfl | h
  · have he : logStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      (eventually_lt_nhds h).mono fun s hs => ite_eq_left hs.le
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_right _ _
  · have he : logStep =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
      have h : {x : ℝ | ‖x‖ < 1 / 2} ∈ 𝓝 (0 : ℝ) := by
        apply (isOpen_lt continuous_norm continuous_const).mem_nhds
        simp
      filter_upwards [h] with x hx
      by_cases hh : x ≤ 0
      · exact ite_eq_left hh
      · exact (ite_eq_right hh).trans (bumpScalar_plateau hx.le)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_right _ _
  · have he : logStep =ᶠ[𝓝 s] bumpScalar :=
      (eventually_gt_nhds h).mono fun s hs => ite_eq_right (not_le_of_gt hs)
    rw [he.deriv_eq]
    exact (hB s).trans (le_max_left _ _)

/-- Smooth radial log cutoff, with inner radius ε² and outer radius ε. -/
def logClose (ε : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 1 else logStep (Real.log ‖z‖ / (-Real.log ε) + 2)

theorem logClose_mem_Icc (ε : ℝ) (z : ℂ) : logClose ε z ∈ Icc (0 : ℝ) 1 := by
  unfold logClose
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact logStep_mem_Icc _

theorem logClose_eq_one {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {z : ℂ} (hz : ‖z‖ ≤ ε ^ 2) : logClose ε z = 1 := by
  by_cases hzero : z = 0
  · simp [logClose,hzero]
  · rw [logClose,ite_eq_right hzero,logStep]
    apply ite_eq_left
    have hl : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε hε')
    have h := Real.log_le_log (norm_pos_iff.mpr hzero) hz
    rw [Real.log_pow] at h
    have hd : Real.log ‖z‖ / (-Real.log ε) ≤ -2 :=
      (div_le_iff₀ hl).2 (by simpa only [Nat.cast_ofNat] using (show
        Real.log ‖z‖ ≤ -2 * -Real.log ε by push_cast at h; linarith))
    linarith

theorem logClose_eq_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {z : ℂ} (hz : ε ≤ ‖z‖) : logClose ε z = 0 := by
  have hzero : z ≠ 0 := norm_pos_iff.mp (hε.trans_le hz)
  rw [logClose,ite_eq_right hzero]
  apply logStep_eq_zero
  have hl : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε hε')
  have hd : -1 ≤ Real.log ‖z‖ / (-Real.log ε) :=
    (le_div_iff₀ hl).2 (by simpa using Real.log_le_log hε hz)
  linarith

theorem logClose_smooth {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ContDiff ℝ ∞ (logClose ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hzero : z = 0
  · subst z
    apply (show ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℝ)) 0 from
      contDiffAt_const).congr_of_eventuallyEq
    have h : {z : ℂ | ‖z‖ < ε ^ 2} ∈ 𝓝 (0 : ℂ) := by
      apply (isOpen_lt continuous_norm continuous_const).mem_nhds
      show ‖(0 : ℂ)‖ < ε ^ 2
      rw [norm_zero]
      positivity
    exact Filter.mem_of_superset h fun z hz =>
      logClose_eq_one hε hε' (show ‖z‖ < ε ^ 2 from hz).le
  · have hn : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) z := contDiffAt_norm ℝ hzero
    have hl : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) z :=
      (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hzero)).comp z hn
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖ / (-Real.log ε) + 2) z :=
      (hl.div_const (-Real.log ε)).add contDiffAt_const
    apply (logStep_smooth.contDiffAt.comp z hi).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hzero] with a ha
    exact ite_eq_right ha

theorem logClose_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    HasCompactSupport (logClose ε) := by
  apply (isCompact_closedBall (0 : ℂ) ε).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hh
  exact hz (logClose_eq_zero hε hε' hh.le)

/-- Pointwise derivative bound on the annular transition of the cutoff. -/
theorem norm_gradient_logClose_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {z : ℂ}
    (hz : z ≠ 0) {C : ℝ} (hbound : ∀ s, ‖deriv logStep s‖ ≤ C) :
    ‖gradient (logClose ε) z‖ ≤ C / (‖z‖ * (-Real.log ε)) := by
  have hn : DifferentiableAt ℝ (norm : ℂ → ℝ) z :=
    (contDiffAt_norm ℝ (n := 1) hz).differentiableAt (by norm_num)
  have hdlog := (Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z hn.hasFDerivAt
  let f (y : ℂ) : ℝ := Real.log ‖y‖ / (-Real.log ε) + 2
  have hf : HasFDerivAt f ((-Real.log ε)⁻¹ • (‖z‖⁻¹ • fderiv ℝ norm z)) z := by
    have he : f = fun x => ((-Real.log ε)⁻¹ • (Real.log ∘ norm : ℂ → ℝ)) x + 2 :=
      funext fun x => by simp [f, div_eq_inv_mul]
    rw [he]
    exact (hdlog.const_smul ((-Real.log ε)⁻¹)).add_const 2
  have hs : HasDerivAt logStep (deriv logStep (f z)) (f z) :=
    ((logStep_smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have hd := hs.comp_hasFDerivAt z hf
  have he : logClose ε =ᶠ[𝓝 z] logStep ∘ f := by
    filter_upwards [isOpen_ne.mem_nhds hz] with a ha
    simp [logClose,ha,f]
  have hd' := hd.congr_of_eventuallyEq he
  rw [gradient,LinearIsometryEquiv.norm_map,hd'.fderiv]
  have hl : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε hε')
  simp only [norm_smul,norm_fderiv_norm hn,norm_inv,Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (norm_nonneg z)]
  calc
    _ ≤ C * ((-Real.log ε)⁻¹ * (‖z‖⁻¹ * 1)) := by gcongr; apply hbound
    _ = _ := by rw [mul_one,div_eq_mul_inv,mul_inv_rev]

theorem gradient_logClose_eq_zero_of_off_annulus {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {z : ℂ} (hz : ‖z‖ ∉ Icc (ε ^ 2) ε) : gradient (logClose ε) z = 0 := by
  have ho : ‖z‖ < ε ^ 2 ∨ ε < ‖z‖ := by
    by_cases hlo : ‖z‖ < ε ^ 2
    · exact Or.inl hlo
    · exact Or.inr (lt_of_not_ge fun hhi => hz ⟨le_of_not_gt hlo,hhi⟩)
  rcases ho with hlo | hhi
  · have h : logClose ε =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt tendsto_const_nhds hlo] with w hw
      exact logClose_eq_one hε hε' hw.le
    rw [h.gradient_eq,gradient_fun_const]
  · have h : logClose ε =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [tendsto_const_nhds.eventually_lt continuous_norm.continuousAt hhi] with w hw
      exact logClose_eq_zero hε hε' hw.le
    rw [h.gradient_eq,gradient_fun_const]

/-- Planar square integral of the radial majorant. The inner and outer
radii are `ε²` and `ε`, so the radial integral contributes `-log ε`. -/
theorem integral_log_gradient_majorant {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (∫ z : ℂ, (Icc (ε ^ 2) ε).indicator (fun r : ℝ => (r⁻¹)^2) ‖z‖) =
      2 * Real.pi * (-Real.log ε) := by
  have ha : 0 < ε^2 := sq_pos_of_pos hε
  have hab : ε^2 ≤ ε := by nlinarith
  have he (r : ℝ) : r * (Icc (ε ^ 2) ε).indicator (fun r : ℝ => (r⁻¹)^2) r =
      (Icc (ε ^ 2) ε).indicator (fun r : ℝ => r⁻¹) r := by
    by_cases hr : r ∈ Icc (ε ^ 2) ε
    · rw [indicator_of_mem hr,indicator_of_mem hr]
      have hp : r ≠ 0 := (ha.trans_le hr.1).ne'
      field_simp
    · simp [hr]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ =>
    (Icc (ε ^ 2) ε).indicator (fun r : ℝ => (r⁻¹)^2) r)]
  simp only [Complex.finrank_real_complex,show 2 - 1 = 1 by decide,pow_one,smul_eq_mul,he]
  have hs : Icc (ε^2) ε ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans_le hr.1
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.2 hs,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha hε, Real.log_div hε.ne' ha.ne',Real.log_pow,
    Measure.real,Complex.volume_ball]
  norm_num
  ring

/-- Integrated square-gradient estimate for the actual smooth cutoff. -/
theorem integral_sq_gradient_logClose_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {C : ℝ} (hbound : ∀ s, ‖deriv logStep s‖ ≤ C) :
    (∫ z : ℂ, ‖gradient (logClose ε) z‖ ^ 2) ≤ 2 * Real.pi * C^2 / (-Real.log ε) := by
  let A : Set ℂ := {z | ‖z‖ ∈ Icc (ε^2) ε}
  let g : ℂ → ℝ := A.indicator (fun z : ℂ => (‖z‖⁻¹)^2)
  have hA : IsCompact A := by
    have ha : IsClosed A := isClosed_Icc.preimage continuous_norm
    exact (isCompact_closedBall (0 : ℂ) ε).of_isClosed_subset ha (fun z hz => by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2)
  have hc : ContinuousOn (fun z : ℂ => (‖z‖⁻¹)^2) A :=
    (continuous_norm.continuousOn.inv₀ fun z hz => ((sq_pos_of_pos hε).trans_le hz.1).ne').pow 2
  have hgi : Integrable g := (integrable_indicator_iff hA.measurableSet).2 (hc.integrableOn_compact hA)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  have hl : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε hε')
  let a : ℝ := (C / (-Real.log ε)) ^ 2
  have hdom (z : ℂ) : ‖gradient (logClose ε) z‖ ^ 2 ≤ a * g z := by
    by_cases hz : z ∈ A
    · have hp : 0 < ‖z‖ := (sq_pos_of_pos hε).trans_le hz.1
      have hle := norm_gradient_logClose_le hε hε' (norm_pos_iff.1 hp) hbound
      unfold a g
      rw [indicator_of_mem hz]
      calc
        _ ≤ (C / (‖z‖ * (-Real.log ε))) ^ 2 := by gcongr
        _ = _ := by field_simp
    · have hz' : ‖z‖ ∉ Icc (ε^2) ε := hz
      rw [gradient_logClose_eq_zero_of_off_annulus hε hε' hz']
      simp [g,hz]
  have hF : Continuous (fun z : ℂ => ‖gradient (logClose ε) z‖ ^ 2) :=
    ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((logClose_smooth hε hε').continuous_fderiv (by simp))).norm.pow 2
  have hi : Integrable (fun z => a * g z) := hgi.const_mul a
  have hf : Integrable (fun z : ℂ => ‖gradient (logClose ε) z‖ ^ 2) :=
    hi.mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg ‖gradient (logClose ε) z‖)]
        exact hdom z)
  refine (integral_mono hf hi hdom).trans_eq ?_
  rw [integral_const_mul]
  have hg : (∫ z : ℂ, g z) = 2 * Real.pi * (-Real.log ε) := by
    rw [← integral_log_gradient_majorant hε hε']
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change A.indicator (fun w : ℂ => (‖w‖⁻¹)^2) z =
      (Icc (ε^2) ε).indicator (fun r : ℝ => (r⁻¹)^2) ‖z‖
    by_cases hz : ‖z‖ ∈ Icc (ε^2) ε
    · rw [indicator_of_mem (show z ∈ A from hz),indicator_of_mem hz]
    · rw [indicator_of_notMem (show z ∉ A from hz),indicator_of_notMem hz]
  rw [hg]
  dsimp [a]
  field_simp

end LogarithmicCutoff


section SpatialCore

/-- Subtract the repeated occurrence from the two-fold count integral. This
leaves ordered distinct occurrences, also when locations have multiplicity. -/
def pairStat (k : ℂ × ℂ → ℝ) (ξ : Conf) : ℝ :=
  (∫ x, ∫ y, k (x,y) ∂ξ.toMeasure ∂ξ.toMeasure) -
    ∫ x, k (x,x) ∂ξ.toMeasure

private theorem measurable_pairStat {k : ℂ × ℂ → ℝ} (hk : Measurable k) :
    Measurable (pairStat k) := by
  have hK : Measurable (fun p : (Conf × ℂ) × ℂ => k (p.1.2,p.2)) := hk.comp (by fun_prop)
  have hi : Measurable (fun p : Conf × ℂ => ∫ y, k (p.2,y) ∂p.1.toMeasure) :=
    (hK.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Campbell.confKernel.comap Prod.fst measurable_fst)).measurable
  have ho : Measurable (fun ξ : Conf => ∫ x, ∫ y, k (x,y) ∂ξ.toMeasure ∂ξ.toMeasure) :=
    (hi.stronglyMeasurable.integral_kernel_prod_right' (κ := Campbell.confKernel)).measurable
  have hdiag : Measurable (fun p : Conf × ℂ => k (p.2,p.2)) := hk.comp (by fun_prop)
  have hd : Measurable (fun ξ : Conf => ∫ x, k (x,x) ∂ξ.toMeasure) :=
    (hdiag.stronglyMeasurable.integral_kernel_prod_right' (κ := Campbell.confKernel)).measurable
  exact ho.sub hd

private theorem integral_ofTuple {n : ℕ} (x : Fin n → ℂ) (f : ℂ → ℝ) :
    (∫ z, f z ∂(ofTuple x).toMeasure) = ∑ i, f (x i) := by
  simp only [ofTuple_toMeasure,Ginibre.Finite.conf]
  rw [integral_finsetSum_measure (f := f) (fun i _ =>
    integrable_dirac (enorm_lt_top (x := f (x i))))]
  simp [integral_dirac]

theorem pairStat_ofTuple {n : ℕ} (x : Fin n → ℂ) (k : ℂ × ℂ → ℝ) :
    pairStat k (ofTuple x) = (∑ i, ∑ j, k (x i,x j)) - ∑ i, k (x i,x i) := by
  simp only [pairStat, integral_ofTuple]

theorem pairStat_ofTuple_offDiag {n : ℕ} (x : Fin n → ℂ) (k : ℂ × ℂ → ℝ) :
    pairStat k (ofTuple x) = ∑ i, ∑ j ∈ Finset.univ.erase i, k (x i,x j) := by
  rw [pairStat_ofTuple, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith [Finset.sum_erase_add Finset.univ (fun j => k (x i,x j)) (Finset.mem_univ i)]

theorem pairStat_ofTuple_cons {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (k : ℂ × ℂ → ℝ) :
    pairStat k (ofTuple (Fin.cons z x)) = pairStat k (ofTuple x) +
      ∑ i, (k (z,x i) + k (x i,z)) := by
  simp only [pairStat_ofTuple,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib]
  ring

/-- Locality of the pair statistic uses the same spatial window in both slots. -/
theorem pairStat_isLocal {k : ℂ × ℂ → ℝ} (R : ℝ)
    (hx : ∀ x ∉ Metric.ball 0 R, ∀ y, k (x,y) = 0)
    (hy : ∀ y ∉ Metric.ball 0 R, ∀ x, k (x,y) = 0) : IsLocal R (pairStat k) := by
  intro ξ η h
  unfold pairStat
  have hs (q : Conf) : (∫ x, ∫ y, k (x,y) ∂q.toMeasure ∂q.toMeasure) =
      ∫ x in Metric.ball 0 R, ∫ y in Metric.ball 0 R, k (x,y) ∂q.toMeasure ∂q.toMeasure := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx' => by simp only [hx x hx',integral_zero])]
    congr 1
    funext x
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy' => hy y hy' x)).symm
  rw [hs ξ, hs η, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx' => hx x hx' x) (μ := ξ.toMeasure),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx' => hx x hx' x) (μ := η.toMeasure),h]

/-- Smooth two-point statistics, with the diagonal removed, are in the full
sector core when the kernel is supported in a common bounded window. -/
theorem pairStat_mem_Csector {k : ℂ × ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
    (R : ℝ) (hx : ∀ x ∉ Metric.ball 0 R, ∀ y, k (x,y) = 0)
    (hy : ∀ y ∉ Metric.ball 0 R, ∀ x, k (x,y) = 0) :
    pairStat k ∈ Csector := by
  refine ⟨measurable_pairStat hk.continuous.measurable, ⟨R,pairStat_isLocal R hx hy⟩,?_⟩
  intro n
  simp_rw [pairStat_ofTuple _ k]
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    hk.comp ((contDiff_apply ℝ ℂ i).prodMk (contDiff_apply ℝ ℂ j))).sub
      (ContDiff.sum fun i _ => hk.comp ((contDiff_apply ℝ ℂ i).prodMk (contDiff_apply ℝ ℂ i)))

/-- A physical slot move adds exactly the two ordered incidences with that
slot. The tuple represents all residual occurrences in the support window. -/
theorem pairStat_move_eq {k : ℂ × ℂ → ℝ} {R : ℝ} (hl : IsLocal R (pairStat k))
    (ξ : Conf) (z : ℂ) {n : ℕ} (x : Fin n → ℂ)
    (hx : (Campbell.eraseAt ξ z).toMeasure.restrict (Metric.ball 0 R) = Ginibre.Finite.conf x)
    (a : ℂ) :
    pairStat k (GinInst.kin.move (ξ,z) a) = pairStat k (ofTuple x) +
      ∑ i, (k (z+a,x i) + k (x i,z+a)) := by
  rw [← pairStat_ofTuple_cons x (z+a) k]
  apply hl
  change ((Campbell.eraseAt ξ z).toMeasure + Measure.dirac (z+a)).restrict (Metric.ball 0 R) =
    (ofTuple (Fin.cons (z+a) x)).toMeasure.restrict (Metric.ball 0 R)
  rw [ofTuple_toMeasure,Ginibre.Finite.conf,Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [Measure.restrict_add, Measure.restrict_add,hx,add_comm]
  have hres := congrArg (fun m : Measure ℂ => m.restrict (Metric.ball 0 R)) hx
  rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,inter_self] at hres
  rw [← Ginibre.Finite.conf,← hres,hx]

/-- Exact differentiation of the two ordered incidences of the moved slot. -/
theorem particleGrad_pairStat {k : ℂ × ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
    {R : ℝ} (hl : IsLocal R (pairStat k)) (ξ : Conf) (z : ℂ) {n : ℕ} (x : Fin n → ℂ)
    (hx : (Campbell.eraseAt ξ z).toMeasure.restrict (Metric.ball 0 R) = Ginibre.Finite.conf x) :
    particleGrad (pairStat k) (ξ,z) =
      ∑ i, gradient (fun a : ℂ => k (z+a,x i) + k (x i,z+a)) 0 := by
  change gradient (fun a : ℂ => pairStat k (GinInst.kin.move (ξ,z) a)) 0 = _
  simp_rw [pairStat_move_eq hl ξ z x hx]
  let f (i : Fin n) (a : ℂ) : ℝ := k (z+a,x i) + k (x i,z+a)
  have hsm (i : Fin n) : ContDiff ℝ ∞ (f i) :=
    (hk.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).add
      (hk.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id)))
  change gradient (fun a : ℂ => pairStat k (ofTuple x) + ∑ i, f i a) 0 =
    ∑ i, gradient (f i) 0
  unfold gradient
  rw [fderiv_const_add]
  rw [fderiv_fun_sum (fun i _ => (hsm i).differentiable (by simp) 0),map_sum]

/-- Weighted close-pair kernel with a compact spatial buffer. -/
def logPairKernel (θ : UnmarkedDense.Test) (ε : ℝ) (p : ℂ × ℂ) : ℝ :=
  θ.1 p.1 * θ.1 p.2 * logClose ε (p.1-p.2)

theorem logPairKernel_smooth (θ : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ContDiff ℝ ∞ (logPairKernel θ ε) :=
  ((θ.2.comp contDiff_fst).mul (θ.2.comp contDiff_snd)).mul
    ((logClose_smooth hε hε').comp (contDiff_fst.sub contDiff_snd))

/-- Nonnegative smooth mask of the logarithmic pair statistic. -/
def closePairMask (θ : UnmarkedDense.Test) (ε : ℝ) (ξ : Conf) : ℝ :=
  bumpScalar (pairStat (logPairKernel θ ε) ξ)

private theorem logPairKernel_isLocal (θ : UnmarkedDense.Test) (ε R : ℝ)
    (hR : tsupport θ.1 ⊆ Metric.ball 0 R) : IsLocal R (pairStat (logPairKernel θ ε)) := by
  have hz : ∀ z ∉ Metric.ball 0 R, θ.1 z = 0 := fun z hz =>
    Function.notMem_support.mp fun h => hz (hR (subset_tsupport _ h))
  exact pairStat_isLocal R (fun x hx y => by simp [logPairKernel,hz x hx])
    (fun y hy x => by simp [logPairKernel,hz y hy])

theorem closePairMask_mem_Csector (θ : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    closePairMask θ ε ∈ Csector := by
  obtain ⟨R,hR⟩ := θ.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  have hz : ∀ z ∉ Metric.ball 0 R, θ.1 z = 0 := fun z hz =>
    Function.notMem_support.mp fun h => hz (hR (subset_tsupport _ h))
  apply comp_mem_Csector bumpScalar_smooth
  apply pairStat_mem_Csector (logPairKernel_smooth θ hε hε') R
  · intro x hx y
    simp [logPairKernel,hz x hx]
  · intro y hy x
    simp [logPairKernel,hz y hy]

theorem closePairMask_mem_Icc (θ : UnmarkedDense.Test) (ε : ℝ) (ξ : Conf) :
    closePairMask θ ε ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨ConfFormNest.nestCutoff.nonneg, ConfFormNest.nestCutoff.le_one⟩

/-- The spatial kernel is symmetric in the two marked positions. -/
theorem logPairKernel_swap (θ : UnmarkedDense.Test) (ε : ℝ) (z w : ℂ) :
    logPairKernel θ ε (w,z) = logPairKernel θ ε (z,w) := by
  have he : w-z = -(z-w) := by ring
  have hl : logClose ε (w-z) = logClose ε (z-w) := by
    simp only [he,logClose,neg_eq_zero,norm_neg]
  simp only [logPairKernel,hl]
  rw [mul_comm (θ.1 w) (θ.1 z)]

/-- Mask slot gradient at an actual occurrence, expressed with the residual
finite tuple. The factor two records both ordered incidences. -/
theorem particleGrad_closePairMask (θ : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) {R : ℝ} (hR : tsupport θ.1 ⊆ Metric.ball 0 R)
    {ξ : Conf} {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) {n : ℕ} (x : Fin n → ℂ)
    (hx : (Campbell.eraseAt ξ z).toMeasure.restrict (Metric.ball 0 R) = Ginibre.Finite.conf x) :
    particleGrad (closePairMask θ ε) (ξ,z) =
      deriv ConfFormNest.nestCutoff (pairStat (logPairKernel θ ε) ξ) •
        (2 : ℝ) • ∑ i, gradient (fun a : ℂ => logPairKernel θ ε (z+a,x i)) 0 := by
  let k := logPairKernel θ ε
  let g := pairStat k
  have hk := logPairKernel_smooth θ hε hε'
  have hloc := logPairKernel_isLocal θ ε R hR
  have hc : g ∈ Csector := by
    have hzero (w : ℂ) (hw : w ∉ Metric.ball 0 R) : θ.1 w = 0 :=
      Function.notMem_support.mp fun h => hw (hR (subset_tsupport _ h))
    exact pairStat_mem_Csector hk R (fun a ha b => by simp [k,logPairKernel,hzero a ha])
      (fun b hb a => by simp [k,logPairKernel,hzero b hb])
  have hmove : GinInst.kin.move (ξ,z) 0 = ξ := by
    apply Conf.ext
    simpa only [GinInst.kin, GinInst.addDirac, add_zero] using (Campbell.eraseAt_add ξ z hz).symm
  have hD : DifferentiableAt ℝ (fun a => g (GinInst.kin.move (ξ,z) a)) 0 :=
    (guard_kin_Csector hc).2 (ξ,z)
  have hscalar : HasDerivAt bumpScalar (deriv bumpScalar (g (GinInst.kin.move (ξ,z) 0)))
      (g (GinInst.kin.move (ξ,z) 0)) :=
    (bumpScalar_smooth.differentiable (by simp) _).hasDerivAt
  change gradient (fun a => bumpScalar (g (GinInst.kin.move (ξ,z) a))) 0 = _
  rw [Ginibre.Static.gradient_comp_hasDerivAt hD hscalar,hmove]
  change deriv bumpScalar (g ξ) • particleGrad g (ξ,z) = _
  rw [particleGrad_pairStat hk hloc ξ z x hx]
  congr 1
  have he (i : Fin n) :
      gradient (fun a : ℂ => k (z+a,x i) + k (x i,z+a)) 0 =
        (2 : ℝ) • gradient (fun a : ℂ => k (z+a,x i)) 0 := by
    simp_rw [show ∀ a : ℂ, k (x i,z+a) = k (z+a,x i) from fun a =>
      logPairKernel_swap θ ε (z+a) (x i)]
    have hdiff : DifferentiableAt ℝ (fun a : ℂ => k (z+a,x i)) 0 :=
      (hk.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).differentiable (by simp) _
    unfold gradient
    rw [fderiv_fun_add hdiff hdiff,map_add,two_smul]
  change (∑ i, gradient (fun a : ℂ => k (z+a,x i) + k (x i,z+a)) 0) =
    (2 : ℝ) • ∑ i, gradient (fun a : ℂ => k (z+a,x i)) 0
  simp_rw [he,Finset.smul_sum]

/-- Cauchy–Schwarz for the residual row of the actual mask gradient. -/
theorem sq_particleGrad_closePairMask_le (θ : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) {R : ℝ} (hR : tsupport θ.1 ⊆ Metric.ball 0 R)
    {ξ : Conf} {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) {n : ℕ} (x : Fin n → ℂ)
    (hx : (Campbell.eraseAt ξ z).toMeasure.restrict (Metric.ball 0 R) = Ginibre.Finite.conf x)
    {M : ℝ} (hM : ∀ s, ‖deriv ConfFormNest.nestCutoff s‖ ≤ M) :
    ‖particleGrad (closePairMask θ ε) (ξ,z)‖ ^ 2 ≤
      (2 * M) ^ 2 * (n : ℝ) *
        ∑ i, ‖gradient (fun a : ℂ => logPairKernel θ ε (z+a,x i)) 0‖ ^ 2 := by
  let g (i : Fin n) := gradient (fun a : ℂ => logPairKernel θ ε (z+a,x i)) 0
  have hrow : ‖∑ i, g i‖ ^ 2 ≤ (n : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
    calc
      _ ≤ (∑ i, ‖g i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
          (fun _ => 1) (fun i => ‖g i‖)
  have hD := hM (pairStat (logPairKernel θ ε) ξ)
  rw [particleGrad_closePairMask θ hε hε' hR hz x hx]
  change ‖deriv bumpScalar (pairStat (logPairKernel θ ε) ξ) • (2 : ℝ) • ∑ i, g i‖ ^ 2 ≤
     (2*M)^2 * (n:ℝ) * ∑ i, ‖g i‖ ^ 2
  simp only [norm_smul,Real.norm_two]
  calc
    _ ≤ (M * (2 * ‖∑ i, g i‖)) ^ 2 := by gcongr
    _ = (2*M)^2 * ‖∑ i, g i‖ ^ 2 := by ring
    _ ≤ (2*M)^2 * ((n:ℝ) * ∑ i, ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hrow (sq_nonneg _)
    _ = _ := by ring

/-- Gradient in the first argument, using the physical displacement variable. -/
def logPairGradient (θ : UnmarkedDense.Test) (ε : ℝ) (z w : ℂ) : ℂ :=
  gradient (fun a : ℂ => logPairKernel θ ε (z+a,w)) 0

theorem logPairGradient_eq (θ : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (z w : ℂ) :
    logPairGradient θ ε z w =
      θ.1 w • (logClose ε (z-w) • gradient (θ.1 : ℂ → ℝ) z +
        θ.1 z • gradient (logClose ε) (z-w)) := by
  let f (x : ℂ) : ℝ := θ.1 x * logClose ε (x-w)
  have hθ : DifferentiableAt ℝ (θ.1 : ℂ → ℝ) z := θ.2.differentiable (by simp) z
  have hl : DifferentiableAt ℝ (fun x : ℂ => logClose ε (x-w)) z :=
    ((logClose_smooth hε hε').comp (contDiff_id.sub contDiff_const)).differentiable (by simp) z
  have he : (fun a : ℂ => logPairKernel θ ε (z+a,w)) = fun a => θ.1 w * f (z+a) := by
    funext a
    dsimp [logPairKernel,f]
    ring
  have ht : fderiv ℝ (fun x : ℂ => logClose ε (x-w)) z = fderiv ℝ (logClose ε) (z-w) := by
    simpa only [sub_eq_add_neg] using (fderiv_comp_add_right (f := logClose ε) (x := z) (-w))
  have hf : DifferentiableAt ℝ (fun a : ℂ => f (z+a)) 0 := by
    apply (differentiableAt_comp_add_left z).2
    rw [add_zero]
    change DifferentiableAt ℝ ((θ.1 : ℂ → ℝ) * fun y => logClose ε (y - w)) z
    exact hθ.mul hl
  unfold logPairGradient gradient
  rw [he, fderiv_const_mul hf (θ.1 w), map_smul, fderiv_comp_add_left, add_zero]
  change _ • (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ (fun x : ℂ => θ.1 x * logClose ε (x-w)) z) = _
  rw [fderiv_fun_mul hθ hl, ht, map_add, map_smul, map_smul, add_comm]

theorem continuous_logPairGradient (θ : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) :
    Continuous (fun p : ℂ × ℂ => logPairGradient θ ε p.1 p.2) := by
  simp_rw [logPairGradient_eq θ hε hε']
  have hθ : Continuous (gradient (θ.1 : ℂ → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (θ.2.continuous_fderiv (by simp))
  have hℓ : Continuous (gradient (logClose ε)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((logClose_smooth hε hε').continuous_fderiv (by simp))
  exact (θ.2.continuous.comp continuous_snd).smul
    ((((logClose_smooth hε hε').continuous.comp (continuous_fst.sub continuous_snd)).smul
      (hθ.comp continuous_fst)).add
      ((θ.2.continuous.comp continuous_fst).smul (hℓ.comp (continuous_fst.sub continuous_snd))))

theorem logPairGradient_eq_zero {θ : UnmarkedDense.Test} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {z w : ℂ} (h : z ∉ tsupport θ.1 ∨ w ∉ tsupport θ.1) :
    logPairGradient θ ε z w = 0 := by
  rw [logPairGradient_eq θ hε hε']
  rcases h with hz | hw
  · have hg : gradient (θ.1 : ℂ → ℝ) z = 0 := by
      unfold gradient
      rw [Function.notMem_support.mp (fun h => hz (support_fderiv_subset ℝ h)), map_zero]
    have h0 := Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))
    simp [h0,hg]
  · have h0 := Function.notMem_support.mp (fun h => hw (subset_tsupport _ h))
    simp [h0]

theorem closePairMask_ofTuple_sep {n : ℕ} (x : Fin n → ℂ) (θ : UnmarkedDense.Test)
    (hθ : ∀ z, 0 ≤ θ.1 z) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {i j : Fin n} (hij : i ≠ j) (hi : θ.1 (x i) = 1) (hj : θ.1 (x j) = 1)
    (hmask : 0 < closePairMask θ ε (ofTuple x)) : ε ^ 2 < ‖x i - x j‖ := by
  by_contra! hdist
  have hk : ∀ a b, 0 ≤ logPairKernel θ ε (x a,x b) := fun a b =>
    mul_nonneg (mul_nonneg (hθ _) (hθ _)) (logClose_mem_Icc _ _).1
  have hsingle : logPairKernel θ ε (x i,x j) = 1 := by
    simp [logPairKernel,hi,hj,logClose_eq_one hε hε' hdist]
  have hinner : 1 ≤ ∑ b ∈ Finset.univ.erase i, logPairKernel θ ε (x i,x b) := by
    rw [← hsingle]
    exact Finset.single_le_sum (fun b _ => hk i b) (Finset.mem_erase.2 ⟨hij.symm,Finset.mem_univ _⟩)
  have hpair : 1 ≤ pairStat (logPairKernel θ ε) (ofTuple x) := by
    rw [pairStat_ofTuple_offDiag]
    exact hinner.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hk a b))
      (Finset.mem_univ i))
  rw [closePairMask,bumpScalar_eq_zero (hpair.trans (Real.le_norm_self _))] at hmask
  exact (lt_irrefl 0) hmask

/-- The positive-mask chart contains at most one occurrence, with
multiplicity counted. The set may have diameter exactly `ε²`. -/
theorem closePairMask_count_le_one (θ : UnmarkedDense.Test) (hθ : ∀ z, 0 ≤ θ.1 z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ξ : Conf) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hplateau : ∀ z ∈ B, θ.1 z = 1) (hdiam : ∀ z ∈ B, ∀ w ∈ B, ‖z-w‖ ≤ ε^2)
    (hmask : 0 < closePairMask θ ε ξ) : ξ.toMeasure B ≤ 1 := by
  classical
  obtain ⟨R,hR⟩ := (θ.1.hasCompactSupport.isCompact.isBounded.union hBb).subset_ball (0 : ℂ)
  have hBR : B ⊆ Metric.ball 0 R := subset_union_right.trans hR
  obtain ⟨n,x,hr⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 R
  have hrestr : ξ.toMeasure.restrict (Metric.ball 0 R) =
      (ofTuple x).toMeasure.restrict (Metric.ball 0 R) := by
    rw [ofTuple_toMeasure,← hr,Measure.restrict_restrict Metric.isOpen_ball.measurableSet,inter_self]
  have hm : 0 < closePairMask θ ε (ofTuple x) := by
    rw [closePairMask,← logPairKernel_isLocal θ ε R (subset_union_left.trans hR) _ _ hrestr]
    exact hmask
  have hc : ξ.toMeasure B = Ginibre.Finite.conf x B := by
    rw [← hr,Measure.restrict_apply hB,inter_eq_left.2 hBR]
  rw [hc,conf_apply_eq_card x hB]
  have hone : (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := by norm_num
  rw [hone]
  apply Nat.cast_le.mpr
  by_contra! hn
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.1 hn
  have hi' := (Finset.mem_filter.1 hi).2
  have hj' := (Finset.mem_filter.1 hj).2
  exact (not_lt_of_ge (hdiam _ hi' _ hj'))
    (closePairMask_ofTuple_sep x θ hθ hε hε' hij (hplateau _ hi') (hplateau _ hj') hm)

/-- Along any positive sequence tending to zero the mask is eventually exactly
one at each simple configuration. The finite tuple represents a fixed window. -/
theorem closePairMask_eventually_eq_one (θ : UnmarkedDense.Test) {ξ : Conf}
    (hξ : GinibreLimit.Simple.simple ξ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closePairMask θ (ε n) ξ = 1 := by
  obtain ⟨R,hR⟩ := θ.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨N,x,hx,hr⟩ := exists_injective_tuple_restrict hξ 0 R
  have hrestr : ξ.toMeasure.restrict (Metric.ball 0 R) =
      (ofTuple x).toMeasure.restrict (Metric.ball 0 R) := by
    rw [ofTuple_toMeasure,← hr,Measure.restrict_restrict Metric.isOpen_ball.measurableSet,inter_self]
  have hall : ∀ᶠ n in atTop, ∀ i j : Fin N, i ≠ j → ε n ≤ ‖x i - x j‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn => False.elim (hn h))
    · exact (hlim.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (hx.ne h)))).mono
        fun _ hl _ => hl.le
  filter_upwards [hall] with n hn
  rw [closePairMask, logPairKernel_isLocal θ (ε n) R hR _ _ hrestr, pairStat_ofTuple_offDiag]
  have hzero : (∑ i, ∑ j ∈ Finset.univ.erase i, logPairKernel θ (ε n) (x i,x j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := (Finset.mem_erase.1 hj).1.symm
    simp [logPairKernel,logClose_eq_zero (hε n) (hε' n) (hn i j hj')]
  rw [hzero]
  exact bumpScalar_plateau (by norm_num)

/-- The position marginal of the full-configuration occurrence measure has
the manuscript intensity. -/
theorem particleMeasure_position_marginal :
    (particleMeasure mu).map Prod.snd = ENNReal.ofReal ρ • (volume : Measure ℂ) := by
  rw [← Ginibre.Limit.BadWeight.bind_ginInf_eq]
  ext S hS
  rw [Measure.map_apply measurable_snd hS, Measure.bind_apply hS measurable_toMeasure.aemeasurable,
    ← Set.univ_prod]
  rw [particleMeasure, Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ]
  rfl

/-- The marked-coordinate function before insertion of the separation mask. -/
def liftedTest (b : UnmarkedDense.Test) (p : Conf × ℂ) : ℝ := b.1 p.2

theorem memLp_liftedTest (b : UnmarkedDense.Test) : MemLp (liftedTest b) 2 (particleMeasure mu) := by
  apply MemLp.comp_of_map _ measurable_snd.aemeasurable
  rw [particleMeasure_position_marginal]
  exact (b.2.continuous.memLp_of_hasCompactSupport b.1.hasCompactSupport).smul_measure
    ENNReal.ofReal_ne_top

theorem memLp_maskedLift (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    MemLp (fun p : Conf × ℂ => closePairMask θ ε p.1 * b.1 p.2) 2 (particleMeasure mu) :=
  (memLp_liftedTest b).mono
    (((closePairMask_mem_Csector θ hε hε').1.comp measurable_fst).mul
      (b.2.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      change ‖closePairMask θ ε p.1 * b.1 p.2‖ ≤ ‖b.1 p.2‖
      rw [norm_mul]
      have h := closePairMask_mem_Icc θ ε p.1
      rw [Real.norm_of_nonneg h.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2 (norm_nonneg (b.1 p.2)))

/-- The marked L² vectors with the close-pair mask. -/
def maskedLift (θ b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Lp ℝ 2 (particleMeasure mu) := (memLp_maskedLift θ b hε hε').toLp _

theorem maskedLift_tendsto (θ b : UnmarkedDense.Test) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε' : ∀ n, ε n < 1) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => maskedLift θ b (hε n) (hε' n)) atTop
      (𝓝 ((memLp_liftedTest b).toLp (liftedTest b))) := by
  let m := particleMeasure mu
  let f (n : ℕ) (p : Conf × ℂ) : ℝ := closePairMask θ (ε n) p.1 * b.1 p.2
  have hf (n : ℕ) : MemLp (f n) 2 m := memLp_maskedLift θ b (hε n) (hε' n)
  have hb : MemLp (liftedTest b) 2 m := memLp_liftedTest b
  have hm : MeasurableSet {p : Conf × ℂ | GinibreLimit.Simple.simple p.1} :=
    GinibreLimit.Simple.measurableSet_simple.preimage measurable_fst
  have hs : ∀ᵐ p ∂m, GinibreLimit.Simple.simple p.1 := by
    change ∀ᵐ p ∂mu ⊗ₘ Campbell.confKernel, GinibreLimit.Simple.simple p.1
    exact (Measure.ae_compProd_iff hm).2 (GinibreLimit.Simple.ginibre_simple.mono
      fun _ hξ => Eventually.of_forall fun _ => hξ)
  have hd (n : ℕ) : ∀ᵐ p ∂m, ‖f n p - liftedTest b p‖ ≤ ‖liftedTest b p‖ := by
    filter_upwards with p
    have h := closePairMask_mem_Icc θ (ε n) p.1
    change ‖closePairMask θ (ε n) p.1 * b.1 p.2 - b.1 p.2‖ ≤ ‖b.1 p.2‖
    rw [← sub_one_mul, norm_mul, Real.norm_of_nonpos (sub_nonpos.2 h.2)]
    have hu : -(closePairMask θ (ε n) p.1 - 1) ≤ 1 := by linarith [h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have hl : ∀ᵐ p ∂m, Tendsto (fun n => f n p) atTop (𝓝 (liftedTest b p)) := by
    filter_upwards [hs] with p hp
    have he : (fun _ : ℕ => liftedTest b p) =ᶠ[atTop] fun n => f n p := by
      filter_upwards [closePairMask_eventually_eq_one θ hp hε hε' hlim] with n hn
      simp [f,hn,liftedTest]
    exact tendsto_const_nhds.congr' he
  exact Ginibre.Static.tendsto_toLp_of_dominated hf hb hb hd hl

end SpatialCore


section WeightedCounts

open Ginibre.ConfSpace.Campbell

/-- One more residual mark, prepended to the old mark tuple. -/
theorem lintegral_Gamma_succ (m₀ : Measure Conf) (k : ℕ)
    {F : (Fin (k+1) → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂Gamma m₀ (k+1)) =
      ∫⁻ p, ∫⁻ z, F (Fin.cons z p.1,eraseAt p.2 z) ∂p.2.toMeasure ∂Gamma m₀ k := by
  calc
    _ = ∫⁻ p, ∫⁻ y, F y ∂stepKernel k p ∂Gamma m₀ k := by
      rw [lintegral_Gamma_kernel _ _ hF,
        lintegral_Gamma_kernel _ _ (hF.lintegral_kernel (κ := stepKernel k))]
      apply lintegral_congr
      intro ξ
      rw [campbellKernel, Kernel.lintegral_comp _ _ _ hF]
    _ = _ := lintegral_congr (fun p => lintegral_stepKernel k p hF)

private theorem residual_count_measurable {D : Set ℂ} (hD : MeasurableSet D) :
    Measurable (fun q : Conf × ℂ => (eraseAt q.1 q.2).toMeasure D) :=
  (measurable_count hD).comp (measurable_eraseAt.comp measurable_swap)

private theorem count_sq_eq_residual_count_add {D : Set ℂ} (hD : MeasurableSet D) (ξ : Conf) :
    ξ.toMeasure D ^ 2 =
      (∫⁻ z in D, (eraseAt ξ z).toMeasure D ∂ξ.toMeasure) + ξ.toMeasure D := by
  have hsingle : ∀ᵐ z ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {z} := by
    have he : ∀ᵐ z ∂ξ.toMeasure, z ∈ ξ.toMeasure.support :=
      Measure.support_mem_ae
    exact he.mono fun _ hz => CompactCaps.one_le_singleton_of_mem_support ξ hz
  have he : ∀ᵐ z ∂ξ.toMeasure.restrict D,
      ξ.toMeasure D = (eraseAt ξ z).toMeasure D + 1 := by
    filter_upwards [hsingle.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hD] with z hz hzD
    have hh := congrArg (fun ν : Measure ℂ => ν D) (eraseAt_add ξ z hz)
    simpa [Measure.add_apply,Measure.dirac_apply_of_mem hzD] using hh
  calc
    _ = ∫⁻ z in D, ξ.toMeasure D ∂ξ.toMeasure := by
      rw [lintegral_const,Measure.restrict_apply_univ,pow_two]
    _ = ∫⁻ z in D, (eraseAt ξ z).toMeasure D + 1 ∂ξ.toMeasure := lintegral_congr_ae he
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,one_mul]

private theorem count_plus_two_sq_eq {D : Set ℂ} (hD : MeasurableSet D) (ξ : Conf) :
    (ξ.toMeasure D + 2) ^ 2 =
      (∫⁻ z in D, (eraseAt ξ z).toMeasure D ∂ξ.toMeasure) + 5 * ξ.toMeasure D + 4 := by
  calc
    _ = ξ.toMeasure D ^ 2 + 4 * ξ.toMeasure D + 4 := by ring
    _ = _ := by rw [count_sq_eq_residual_count_add hD ξ]; ring

/-- An exact order-four, order-three and order-two expansion of a squared
window-count charge in the two-mark Campbell law. On a marked window where
both old marks lie in D, the charge is the square of the original count. -/
theorem lintegral_Gamma_two_count_sq (m₀ : Measure Conf) {D : Set ℂ} (hD : MeasurableSet D)
    {K : (Fin 2 → ℂ) → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ p, K p.1 * (p.2.toMeasure D + 2) ^ 2 ∂Gamma m₀ 2) =
      (∫⁻ p, K (Fin.tail (Fin.tail p.1)) *
        D.indicator 1 (p.1 0) * D.indicator 1 (p.1 1) ∂Gamma m₀ 4) +
      5 * (∫⁻ p, K (Fin.tail p.1) * D.indicator 1 (p.1 0) ∂Gamma m₀ 3) +
      4 * (∫⁻ p, K p.1 ∂Gamma m₀ 2) := by
  let I : ℂ → ℝ≥0∞ := D.indicator 1
  have hI : Measurable I := measurable_one.indicator hD
  have hT {j : ℕ} : Measurable (Fin.tail : (Fin (j+1) → ℂ) → (Fin j → ℂ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
  have hK₂ : Measurable (fun p : (Fin 2 → ℂ) × Conf => K p.1) := hK.comp measurable_fst
  have hn : Measurable (fun p : (Fin 2 → ℂ) × Conf => p.2.toMeasure D) :=
    (measurable_count hD).comp measurable_snd
  have hK₃ : Measurable (fun p : (Fin 3 → ℂ) × Conf => K (Fin.tail p.1) * I (p.1 0)) :=
    (hK.comp (hT.comp measurable_fst)).mul (hI.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hK₄ : Measurable (fun p : (Fin 4 → ℂ) × Conf =>
      K (Fin.tail (Fin.tail p.1)) * I (p.1 0) * I (p.1 1)) :=
    (((hK.comp (hT.comp (hT.comp measurable_fst))).mul
      (hI.comp ((measurable_pi_apply 0).comp measurable_fst))).mul
      (hI.comp ((measurable_pi_apply 1).comp measurable_fst)))
  have hK₃N : Measurable (fun p : (Fin 3 → ℂ) × Conf =>
      K (Fin.tail p.1) * I (p.1 0) * p.2.toMeasure D) :=
    hK₃.mul ((measurable_count hD).comp measurable_snd)
  have h3 : (∫⁻ p, K (Fin.tail p.1) * I (p.1 0) ∂Gamma m₀ 3) =
      ∫⁻ p, K p.1 * p.2.toMeasure D ∂Gamma m₀ 2 := by
    rw [lintegral_Gamma_succ _ 2 hK₃]
    apply lintegral_congr
    intro p
    simp only [Fin.tail_cons,Fin.cons_zero,lintegral_const_mul _ hI]
    rw [lintegral_indicator_one hD]
  have h4 : (∫⁻ p, K (Fin.tail (Fin.tail p.1)) * I (p.1 0) * I (p.1 1) ∂Gamma m₀ 4) =
      ∫⁻ p, K p.1 * (∫⁻ z in D, (eraseAt p.2 z).toMeasure D ∂p.2.toMeasure) ∂Gamma m₀ 2 := by
    have he : (∫⁻ p, K (Fin.tail (Fin.tail p.1)) * I (p.1 0) * I (p.1 1) ∂Gamma m₀ 4) =
        ∫⁻ p, K (Fin.tail p.1) * I (p.1 0) * p.2.toMeasure D ∂Gamma m₀ 3 := by
      rw [lintegral_Gamma_succ _ 3 hK₄]
      apply lintegral_congr
      intro p
      simp only [Fin.tail_cons,Fin.cons_zero]
      change (∫⁻ z, K (Fin.tail p.1) * I z * I (p.1 0) ∂p.2.toMeasure) = _
      calc
        _ = ∫⁻ z, (K (Fin.tail p.1) * I (p.1 0)) * I z ∂p.2.toMeasure :=
          lintegral_congr (fun z => mul_right_comm _ _ _)
        _ = _ := by rw [lintegral_const_mul _ hI,lintegral_indicator_one hD]
    rw [he,lintegral_Gamma_succ _ 2 hK₃N]
    apply lintegral_congr
    intro p
    have hmeas : Measurable (fun z => I z * (eraseAt p.2 z).toMeasure D) :=
      hI.mul ((residual_count_measurable hD).comp (measurable_const.prodMk measurable_id))
    simp only [Fin.tail_cons,Fin.cons_zero,mul_assoc,lintegral_const_mul _ hmeas]
    congr 1
    rw [← lintegral_indicator hD]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ D <;> simp [I,hz]
  rw [h3,h4]
  simp_rw [count_plus_two_sq_eq hD,mul_add]
  have hm₄ : Measurable (fun p : (Fin 2 → ℂ) × Conf => K p.1 * 4) :=
    hK₂.mul_const 4
  have hm₅ : Measurable (fun p : (Fin 2 → ℂ) × Conf => K p.1 * (5 * p.2.toMeasure D)) :=
    hK₂.mul (hn.const_mul 5)
  rw [lintegral_add_right _ hm₄, lintegral_add_right _ hm₅]
  have ha : (∫⁻ p, K p.1 * (5 * p.2.toMeasure D) ∂Gamma m₀ 2) =
      5 * ∫⁻ p, K p.1 * p.2.toMeasure D ∂Gamma m₀ 2 := by
    calc
      _ = ∫⁻ p, 5 * (K p.1 * p.2.toMeasure D) ∂Gamma m₀ 2 :=
        lintegral_congr (fun _ => mul_left_comm _ _ _)
      _ = _ := lintegral_const_mul _ (hK₂.mul hn)
  have hb : (∫⁻ p, K p.1 * 4 ∂Gamma m₀ 2) =
      4 * ∫⁻ p, K p.1 ∂Gamma m₀ 2 := by
    calc
      _ = ∫⁻ p, 4 * K p.1 ∂Gamma m₀ 2 := lintegral_congr (fun _ => mul_comm _ _)
      _ = _ := lintegral_const_mul _ hK₂
  rw [ha,hb]

end WeightedCounts


section CellGeometry

/-- The buffer bump is flat on the closed ε-neighborhood of the support of b. -/
theorem exists_theta (b : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : UnmarkedDense.Test,
      (∀ z, θ.1 z ∈ Icc (0 : ℝ) 1) ∧
      ∀ z x, x ∈ tsupport (b.1 : ℂ → ℝ) → ‖z-x‖ ≤ ε → θ.1 z = 1 := by
  obtain ⟨R,hR⟩ := b.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let B : ContDiffBump (0 : ℂ) := ⟨max R 0 + ε, max R 0 + ε + 1, by positivity, by linarith⟩
  refine ⟨⟨⟨⟨B,B.continuous⟩,B.hasCompactSupport⟩,B.contDiff⟩,
    fun z => ⟨B.nonneg,B.le_one⟩,fun z x hx hzx => ?_⟩
  apply B.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hx
  change ‖z‖ ≤ max R 0 + ε
  calc
    ‖z‖ = ‖(z-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ max R 0 + ε := by linarith [le_max_left R 0]

private def asTest {c : ℂ} (B : ContDiffBump c) : UnmarkedDense.Test :=
  ⟨⟨⟨B,B.continuous⟩,B.hasCompactSupport⟩,B.contDiff⟩

private theorem support_asTest {c : ℂ} (B : ContDiffBump c) {r : ℝ} (hr : B.rOut < r) :
    tsupport ((asTest B).1 : ℂ → ℝ) ⊆ Metric.ball c r := by
  change closure (Function.support (B : ℂ → ℝ)) ⊆ Metric.ball c r
  rw [B.support_eq]
  exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball hr)

/-- The single cell radii leave room for compact supports of all three
bumps. Here r = ε²/16, so the outermost diameter is at most 10r < ε². -/
theorem exists_cell_bumps (c : ℂ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    let r := ε ^ 2 / 16
    ∃ i o β : UnmarkedDense.Test,
      0 < r ∧ 2 * (5*r) < ε ^ 2 ∧ 5*r < ε ∧
      (∀ z, i.1 z ∈ Icc (0 : ℝ) 1 ∧ o.1 z ∈ Icc (0 : ℝ) 1 ∧ β.1 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Metric.closedBall c r, i.1 z = 1) ∧
      (tsupport (i.1 : ℂ → ℝ) ⊆ Metric.ball c (2*r)) ∧
      (∀ z ∈ Metric.closedBall c (4*r), o.1 z = 1) ∧
      (tsupport (o.1 : ℂ → ℝ) ⊆ Metric.ball c (5*r)) ∧
      (∀ z ∈ Metric.closedBall c (2*r), β.1 z = 1) ∧
      (tsupport (β.1 : ℂ → ℝ) ⊆ Metric.ball c (4*r)) := by
  dsimp only
  let r := ε ^ 2 / 16
  have hr : 0 < r := by dsimp [r]; positivity
  let i : ContDiffBump c := ⟨r,3*r/2,hr,by linarith⟩
  let o : ContDiffBump c := ⟨4*r,9*r/2,by positivity,by linarith⟩
  let β : ContDiffBump c := ⟨2*r,3*r,by positivity,by linarith⟩
  have hsq : ε ^ 2 < ε := by nlinarith [mul_pos hε (sub_pos.mpr hε')]
  refine ⟨asTest i,asTest o,asTest β,hr,?_,?_,fun z => ?_,
    fun z hz => i.one_of_mem_closedBall hz,support_asTest i ?_,
    fun z hz => o.one_of_mem_closedBall hz,support_asTest o ?_,
    fun z hz => β.one_of_mem_closedBall hz,support_asTest β ?_⟩
  · change 2 * (5*r) < ε ^ 2
    dsimp [r]
    nlinarith [sq_pos_of_pos hε]
  · change 5*r < ε
    dsimp [r]
    linarith
  · exact ⟨⟨i.nonneg,i.le_one⟩,⟨o.nonneg,o.le_one⟩,⟨β.nonneg,β.le_one⟩⟩
  all_goals dsimp [i,o,β,r] at hr ⊢; linarith

/-- A finite nonnegative smooth decomposition with cell centers in the support
of the test. This only chooses test functions and spatial cells. -/
theorem exists_test_partition (b : UnmarkedDense.Test) (hb : ∀ z, 0 ≤ b.1 z)
    {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset (tsupport (b.1 : ℂ → ℝ))) (bi : (tsupport (b.1 : ℂ → ℝ)) → UnmarkedDense.Test),
      (∀ c z, 0 ≤ (bi c).1 z) ∧
      (∀ c, tsupport ((bi c).1 : ℂ → ℝ) ⊆ Metric.ball (c : ℂ) r) ∧
      ∀ z, ∑ c ∈ s, (bi c).1 z = b.1 z := by
  classical
  let K := tsupport (b.1 : ℂ → ℝ)
  have hcover : K ⊆ ⋃ c : K, Metric.ball (c : ℂ) (r / 2) := fun z hz =>
    mem_iUnion.2 ⟨⟨z,hz⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s,hs⟩ := b.1.hasCompactSupport.isCompact.elim_finite_subcover
    (fun c : K => Metric.ball (c : ℂ) (r / 2)) (fun _ => Metric.isOpen_ball) hcover
  let β (c : K) : ContDiffBump (c : ℂ) := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let d (z : ℂ) : ℝ := ∑ c ∈ s, β c z
  have hd : ContDiff ℝ ∞ d := ContDiff.sum fun c _ => (β c).contDiff
  have hd0 (z : ℂ) : 0 ≤ d z := Finset.sum_nonneg fun c _ => (β c).nonneg
  have hd1 {z : ℂ} (hz : z ∈ K) : 1 ≤ d z := by
    obtain ⟨c,hc⟩ := mem_iUnion.1 (hs hz)
    obtain ⟨hcs,hcb⟩ := mem_iUnion.1 hc
    rw [← (β c).one_of_mem_closedBall (Metric.ball_subset_closedBall hcb)]
    exact Finset.single_le_sum (fun c _ => (β c).nonneg) hcs
  let den (z : ℂ) : ℝ := d z + logStep (d z)
  have hden : ContDiff ℝ ∞ den := hd.add (logStep_smooth.comp hd)
  have hpos (z : ℂ) : 0 < den z := by
    rcases (hd0 z).eq_or_lt with h | h
    · simp [den,← h,logStep]
    · exact h.trans_le (le_add_of_nonneg_right (logStep_mem_Icc _).1)
  let f (c : K) (z : ℂ) : ℝ := (b.1 z / den z) * β c z
  have hsm (c : K) : ContDiff ℝ ∞ (f c) :=
    (b.2.div hden (fun z => (hpos z).ne')).mul (β c).contDiff
  let bi (c : K) : UnmarkedDense.Test :=
    ⟨⟨⟨f c,(hsm c).continuous⟩,(β c).hasCompactSupport.mul_left⟩,hsm c⟩
  refine ⟨s,bi,fun c z => mul_nonneg (div_nonneg (hb z) (hpos z).le) (β c).nonneg,
    fun c => ?_,fun z => ?_⟩
  · change tsupport (f c) ⊆ _
    exact (tsupport_mul_subset_right : tsupport (f c) ⊆ tsupport (β c : ℂ → ℝ)).trans
      (support_asTest (β c) (by dsimp [β]; linarith))
  · change (∑ c ∈ s, (b.1 z / den z) * β c z) = b.1 z
    rw [← Finset.mul_sum]
    change b.1 z / den z * d z = b.1 z
    by_cases hz : z ∈ K
    · have he : den z = d z := by simp [den,logStep_eq_zero (hd1 hz)]
      rw [he, div_mul_cancel₀ _ (zero_lt_one.trans_le (hd1 hz)).ne']
    · have hzero : b.1 z = 0 := Function.notMem_support.mp fun h => hz (subset_tsupport _ h)
      simp [hzero]

/-- Both statistics are tested at one, using a scalar cutoff supported in
the interval (1/2,3/2). -/
def occupationPlateau (i o : UnmarkedDense.Test) (ξ : Conf) : ℝ :=
  bumpScalar (2 * (ξ.stat i.1 - 1)) * bumpScalar (2 * (ξ.stat o.1 - 1))

theorem occupationPlateau_mem_Csector (i o : UnmarkedDense.Test)
    (hi : ∀ z, 0 ≤ i.1 z) (ho : ∀ z, 0 ≤ o.1 z) :
    occupationPlateau i o ∈ Csector := by
  have hφ : ContDiff ℝ ∞ (fun s : ℝ => bumpScalar (2 * (s-1))) :=
    bumpScalar_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact ConfQuasiRegular.mul_mem_Csector
    (comp_mem_Csector hφ (ConfFormNest.statisticCore i hi).2.1)
    (comp_mem_Csector hφ (ConfFormNest.statisticCore o ho).2.1)

theorem occupationPlateau_eq_one (i o : UnmarkedDense.Test) {ξ : Conf}
    (hi : ξ.stat i.1 = 1) (ho : ξ.stat o.1 = 1) :
    occupationPlateau i o ξ = 1 := by
  have h : bumpScalar 0 = 1 := bumpScalar_plateau (by norm_num)
  simp [occupationPlateau,hi,ho,h]

/-- On the positive part of the chart indicator there is an atom in the
inner disk and at most one in the larger disk. This implication includes
configurations with multiplicities. -/
theorem occupationPlateau_counts (i o : UnmarkedDense.Test) {U V : Set ℂ}
    (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U)
    (hVb : Bornology.IsBounded V) (hVm : MeasurableSet V)
    (hi : ∀ z, i.1 z ∈ Icc (0 : ℝ) 1) (hio : ∀ z ∉ U, i.1 z = 0)
    (ho : ∀ z, 0 ≤ o.1 z) (hoV : ∀ z ∈ V, o.1 z = 1)
    {ξ : Conf} (hξ : (1 : ℝ) / 2 ≤ occupationPlateau i o ξ) :
    0 < ξ.toMeasure U ∧ ξ.toMeasure V ≤ 1 := by
  have hnonzero : occupationPlateau i o ξ ≠ 0 := by linarith
  have h₁ : 1 / 2 < ξ.stat i.1 := by
    by_contra! h
    have hh : 1 ≤ ‖2 * (ξ.stat i.1 - 1)‖ := by
      rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith
    exact hnonzero (by simp [occupationPlateau,bumpScalar_eq_zero hh])
  have h₂ : ξ.stat o.1 < 3 / 2 := by
    by_contra! h
    have hh : 1 ≤ ‖2 * (ξ.stat o.1 - 1)‖ := by
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    exact hnonzero (by simp [occupationPlateau,bumpScalar_eq_zero hh])
  refine ⟨?_,?_⟩
  · have h := stat_le_measure ξ hUm hi hio (ξ.lt_top_of_bounded hUb).ne
    contrapose! h₁
    rw [nonpos_iff_eq_zero.mp h₁,ENNReal.toReal_zero] at h
    linarith
  · have hdom : (V.indicator (1 : ℂ → ℝ)) ≤ o.1 := fun z => by
      by_cases hz : z ∈ V
      · simp [hz,hoV z hz]
      · simpa [hz] using ho z
    have hint : Integrable (V.indicator (1 : ℂ → ℝ)) ξ.toMeasure :=
      (integrable_indicator_iff hVm).2 (integrableOn_const (ξ.lt_top_of_bounded hVb).ne)
    have h := integral_mono hint (ξ.integrable o.1) hdom
    rw [integral_indicator_one hVm] at h
    change (ξ.toMeasure V).toReal ≤ ξ.stat o.1 at h
    obtain ⟨n,hn⟩ := ξ.count_nat V hVm hVb
    rw [hn,ENNReal.toReal_natCast] at h
    have hn' : (n : ℝ) < 2 := by linarith
    have hn'' : n < 2 := by exact_mod_cast hn'
    rw [hn]
    exact_mod_cast (show n ≤ 1 by omega)

end CellGeometry


section FactorialBound

open Ginibre.ConfSpace.Campbell GinibreLimit

local notation "ρₑ" => ENNReal.ofReal Real.pi⁻¹

private theorem lintegral_prepend_indicator (k : ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Fin (k+1) → ℂ, F (Fin.tail z) * D.indicator 1 (z 0)) =
      volume D * ∫⁻ z, F z := by
  let ins (p : ℂ × (Fin k → ℂ)) : Fin (k+1) → ℂ := Fin.insertNth 0 p.1 p.2
  have hI : Measurable (D.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hD
  have hmp : MeasurePreserving ins
      ((volume : Measure ℂ).prod (volume : Measure (Fin k → ℂ))) volume := by
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => (volume : Measure ℂ)) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) 0)
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at h
    exact h
  have hT : Measurable (Fin.tail : (Fin (k+1) → ℂ) → (Fin k → ℂ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
  have hm : Measurable (fun z : Fin (k+1) → ℂ => F (Fin.tail z) * D.indicator 1 (z 0)) :=
    (hF.comp hT).mul (hI.comp (measurable_pi_apply 0))
  rw [← hmp.lintegral_comp hm]
  have he : (fun p : ℂ × (Fin k → ℂ) =>
      F (Fin.tail (ins p)) * D.indicator 1 (ins p 0)) =
      fun p => D.indicator 1 p.1 * F p.2 := by
    funext p
    simp [ins, Fin.insertNth_zero', mul_comm]
  rw [he,lintegral_prod_mul hI.aemeasurable hF.aemeasurable,lintegral_indicator_one hD]

private theorem lintegral_Gamma_marginal_le (k : ℕ)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p.1 ∂Gamma mu k) ≤ ρₑ ^ k * ∫⁻ z, F z := by
  change (∫⁻ p, (F ∘ Prod.fst) p ∂Gamma mu k) ≤ _
  rw [lintegral_Gamma _ _ _ (hF.comp measurable_fst)]
  change (∫⁻ ξ, ∑' e : Fin k ↪ Occ ξ, F (tuple ξ e) ∂(ginInf : Measure Conf)) ≤ _
  rw [lintegral_ordered_ginInf k hF,← lintegral_const_mul _ hF]
  apply lintegral_mono
  intro z
  change F z * ginibreDensity k z ≤ ρₑ ^ k * F z
  have hd : ginibreDensity k z ≤ ρₑ ^ k := by
    rw [ginibreDensity, ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi⁻¹)]
    exact ENNReal.ofReal_le_ofReal (Ginibre.Finite.det_Kinf_le k z).2
  simpa only [mul_comm (F z)] using mul_le_mul_right hd (F z)

/-- Estimate the charged two-mark integral using correlations only up to
order four. The factors are 4, 5 and 1 from the exact residual expansion. -/
theorem lintegral_Gamma_two_count_sq_le {D : Set ℂ} (hD : MeasurableSet D)
    {K : (Fin 2 → ℂ) → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ p, K p.1 * (p.2.toMeasure D + 2) ^ 2 ∂Gamma mu 2) ≤
      (ρₑ ^ 4 * volume D ^ 2 + 5 * ρₑ ^ 3 * volume D + 4 * ρₑ ^ 2) *
        ∫⁻ z, K z := by
  rw [lintegral_Gamma_two_count_sq mu hD hK]
  let I : ℂ → ℝ≥0∞ := D.indicator 1
  have hI : Measurable I := measurable_one.indicator hD
  have hT {j : ℕ} : Measurable (Fin.tail : (Fin (j+1) → ℂ) → (Fin j → ℂ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
  have hK3 : Measurable (fun p : Fin 3 → ℂ => K (Fin.tail p) * I (p 0)) :=
    (hK.comp hT).mul (hI.comp (measurable_pi_apply 0))
  have hK4 : Measurable (fun p : Fin 4 → ℂ => K (Fin.tail (Fin.tail p)) * I (p 0) * I (p 1)) :=
    ((hK.comp (hT.comp hT)).mul (hI.comp (measurable_pi_apply 0))).mul
      (hI.comp (measurable_pi_apply 1))
  have h3 := lintegral_Gamma_marginal_le 3 hK3
  rw [lintegral_prepend_indicator 2 hD hK] at h3
  have h4 := lintegral_Gamma_marginal_le 4 hK4
  have h₄ : (∫⁻ p : Fin 4 → ℂ, K (Fin.tail (Fin.tail p)) * I (p 0) * I (p 1)) =
      volume D * (volume D * ∫⁻ p, K p) := by
    calc
      _ = ∫⁻ p : Fin 4 → ℂ, (K (Fin.tail (Fin.tail p)) * I ((Fin.tail p) 0)) * I (p 0) :=
        lintegral_congr (fun p => mul_right_comm _ _ _)
      _ = _ := by rw [lintegral_prepend_indicator 3 hD hK3,lintegral_prepend_indicator 2 hD hK]
  rw [h₄] at h4
  have h2 := lintegral_Gamma_marginal_le 2 hK
  refine (add_le_add (add_le_add h4 (mul_le_mul_right h3 _)) (mul_le_mul_right h2 _)).trans_eq ?_
  ring

/-- Bounded-window occurrence version of the count-charge estimate. The two
marks are actual distinct occurrences of the full configuration. -/
theorem lintegral_pair_count_sq_le {D : Set ℂ} (hD : MeasurableSet D)
    {K : (Fin 2 → ℂ) → ℝ≥0∞} (hK : Measurable K)
    (hlocal : ∀ z, ¬(∀ i, z i ∈ D) → K z = 0) :
    (∫⁻ ξ, ξ.toMeasure D ^ 2 * ∑' e : Fin 2 ↪ Occ ξ, K (tuple ξ e) ∂mu) ≤
      (ρₑ ^ 4 * volume D ^ 2 + 5 * ρₑ ^ 3 * volume D + 4 * ρₑ ^ 2) *
        ∫⁻ z, K z := by
  classical
  have hm : Measurable (fun p : (Fin 2 → ℂ) × Conf => K p.1 * (p.2.toMeasure D + 2) ^ 2) :=
    (hK.comp measurable_fst).mul
      ((((measurable_count hD).comp measurable_snd).add_const 2).pow_const _)
  refine le_trans (le_of_eq ?_) (lintegral_Gamma_two_count_sq_le hD hK)
  rw [lintegral_Gamma _ _ _ hm]
  apply lintegral_congr
  intro ξ
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro e
  by_cases hs : ∀ i, tuple ξ e i ∈ D
  · have he := congrArg (fun μ : Measure ℂ => μ D) (erase_add_conf ξ e)
    simp only [Measure.add_apply, conf_apply_eq_card _ hD] at he
    have hcard : (Finset.univ.filter fun i => tuple ξ e i ∈ D).card = 2 := by
      rw [Finset.filter_true_of_mem (fun i _ => hs i), Finset.card_univ, Fintype.card_fin]
    rw [hcard] at he
    change ξ.toMeasure D ^ 2 * K (tuple ξ e) =
      K (tuple ξ e) * ((erase ξ e).toMeasure D + 2) ^ 2
    rw [he, Nat.cast_ofNat, mul_comm]
  · have hz := hlocal _ hs
    simp only [hz, mul_zero, zero_mul]

/-- Pair charging in integrated erase coordinates, with the two marks added
back into the count on the support of the kernel. -/
theorem lintegral_erase_pair_count_sq (m₀ : Measure Conf) {D : Set ℂ} (hD : MeasurableSet D)
    {K : ℂ × ℂ → ℝ≥0∞} (hK : Measurable K)
    (hlocal : ∀ z w, z ∉ D ∨ w ∉ D → K (z,w) = 0) :
    (∫⁻ ξ : Conf, ∫⁻ z, ∫⁻ w, K (z,w) * ξ.toMeasure D^2
      ∂(eraseAt ξ z).toMeasure ∂ξ.toMeasure ∂m₀) =
      ∫⁻ p, K (p.1 1,p.1 0) * (p.2.toMeasure D + 2)^2 ∂Gamma m₀ 2 := by
  let F (p : (Fin 2 → ℂ) × Conf) : ℝ≥0∞ := K (p.1 1,p.1 0) * (p.2.toMeasure D + 2)^2
  have hm : Measurable F := (hK.comp (by fun_prop)).mul
    ((((measurable_count hD).comp measurable_snd).add_const 2).pow_const _)
  change _ = ∫⁻ p, F p ∂Gamma m₀ 2
  have hs (p : (Fin 1 → ℂ) × Conf) := lintegral_stepKernel 1 p hm
  rw [lintegral_Gamma_succ m₀ 1 hm]
  simp_rw [← hs]
  rw [GinibrePalm.lintegral_Gamma_one m₀ (hm.lintegral_kernel (κ := stepKernel 1))]
  simp_rw [hs]
  apply lintegral_congr
  intro ξ
  have hpos (ζ : Conf) : ∀ᵐ z ∂ζ.toMeasure, 1 ≤ ζ.toMeasure {z} := by
    have h : ∀ᵐ z ∂ζ.toMeasure, z ∈ ζ.toMeasure.support := ae_iff.2 Measure.support_mem_ae
    exact h.mono fun _ => CompactCaps.one_le_singleton_of_mem_support ζ
  apply lintegral_congr_ae
  filter_upwards [hpos ξ] with z hz
  apply lintegral_congr_ae
  filter_upwards [hpos (eraseAt ξ z)] with w hw
  change K (z,w) * ξ.toMeasure D^2 = K (z,w) * ((eraseAt (eraseAt ξ z) w).toMeasure D + 2)^2
  by_cases hzD : z ∈ D
  · by_cases hwD : w ∈ D
    · have hc₁ := congrArg (fun μ : Measure ℂ => μ D) (eraseAt_add ξ z hz)
      have hc₂ := congrArg (fun μ : Measure ℂ => μ D) (eraseAt_add (eraseAt ξ z) w hw)
      simp only [Measure.add_apply,Measure.dirac_apply_of_mem hzD,Measure.dirac_apply_of_mem hwD] at hc₁ hc₂
      rw [hc₁,hc₂, add_assoc, one_add_one_eq_two]
    · simp [hlocal z w (Or.inr hwD)]
  · simp [hlocal z w (Or.inl hzD)]

/-- Count-weighted mask energy is controlled by a single spatial two-point
derivative integral. The Ginibre bound uses only orders 2, 3, and 4. -/
theorem weighted_mask_gradient_le (θ : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) {R : ℝ} (hR : tsupport θ.1 ⊆ Metric.ball 0 R)
    {M : ℝ} (hM : ∀ s, ‖deriv ConfFormNest.nestCutoff s‖ ≤ M) :
    let D := Metric.ball (0 : ℂ) R
    (∫⁻ ξ : Conf, ξ.toMeasure D * ∫⁻ z,
        ENNReal.ofReal (‖particleGrad (closePairMask θ ε) (ξ,z)‖^2) ∂ξ.toMeasure ∂mu) ≤
    ENNReal.ofReal ((2*M)^2) *
      ((ρₑ^4 * volume D^2 + 5 * ρₑ^3 * volume D + 4 * ρₑ^2) *
        ∫⁻ p : Fin 2 → ℂ, ENNReal.ofReal (‖logPairGradient θ ε (p 1) (p 0)‖^2)) := by
  dsimp only
  let D := Metric.ball (0 : ℂ) R
  let m := ENNReal.ofReal ((2*M)^2)
  let K (p : ℂ × ℂ) := ENNReal.ofReal (‖logPairGradient θ ε p.1 p.2‖^2)
  have hK : Measurable K := ((continuous_logPairGradient θ hε hε').norm.pow 2).measurable.ennreal_ofReal
  have hlocal (z w : ℂ) (h : z ∉ D ∨ w ∉ D) : K (z,w) = 0 := by
    have hs := h.imp (fun h hz => h (hR hz)) (fun h hw => h (hR hw))
    simp [K,logPairGradient_eq_zero hε hε' hs]
  have hpair := lintegral_Gamma_two_count_sq_le (D := D) Metric.isOpen_ball.measurableSet
    (K := fun z => K (z 1,z 0)) (hK.comp (by fun_prop))
  refine le_trans ?_ (mul_le_mul_right hpair m)
  rw [← lintegral_erase_pair_count_sq mu Metric.isOpen_ball.measurableSet hK hlocal]
  have hmain (ξ : Conf) : Measurable (fun z =>
      ∫⁻ w, K (z,w) ∂(eraseAt ξ z).toMeasure) := by
    let κ : Kernel ℂ ℂ := confKernel.comap (eraseAt ξ) (measurable_eraseAt.comp
      (measurable_id.prodMk measurable_const))
    exact hK.lintegral_kernel_prod_right' (κ := κ)
  have ht (z : ℂ) : Measurable (fun w => K (z,w)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  have hm_inner : Measurable fun ξ : Conf => ∫⁻ z, ∫⁻ w,
      K (z,w) * ξ.toMeasure D^2 ∂(eraseAt ξ z).toMeasure ∂ξ.toMeasure := by
    let κ : Kernel (Conf × ℂ) ℂ := confKernel.comap (fun p => eraseAt p.1 p.2)
      (measurable_eraseAt.comp measurable_swap)
    have hinner : Measurable fun p : Conf × ℂ => ∫⁻ w,
        K (p.2,w) * p.1.toMeasure D^2 ∂(eraseAt p.1 p.2).toMeasure := by
      exact ((hK.comp (by fun_prop)).mul (((measurable_count Metric.isOpen_ball.measurableSet).comp
        (measurable_fst.comp measurable_fst)).pow_const _)).lintegral_kernel_prod_right (κ := κ)
    exact hinner.lintegral_kernel_prod_right' (κ := confKernel)
  rw [← lintegral_const_mul m hm_inner]
  apply lintegral_mono
  intro ξ
  have hξ : ∀ᵐ z ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {z} := by
    have h : ∀ᵐ z ∂ξ.toMeasure, z ∈ ξ.toMeasure.support := ae_iff.2 Measure.support_mem_ae
    exact h.mono fun _ => CompactCaps.one_le_singleton_of_mem_support ξ
  simp_rw [lintegral_mul_const _ (ht _)]
  rw [lintegral_mul_const _ (hmain ξ),mul_left_comm]
  have hgrad : Measurable fun z =>
      ENNReal.ofReal (‖particleGrad (closePairMask θ ε) (ξ,z)‖^2) :=
    (((UnmarkedCore.particleGrad_measurable (closePairMask_mem_Csector θ hε hε')).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const _).ennreal_ofReal
  rw [← lintegral_const_mul _ hgrad,← lintegral_mul_const _ (hmain ξ)]
  apply lintegral_mono_ae
  filter_upwards [hξ] with z hz
  obtain ⟨n,x,hx,_⟩ := Ginibre.ConfSpace.exists_tuple_restrict (eraseAt ξ z)
    Metric.isOpen_ball.measurableSet (Metric.isBounded_ball (x := (0 : ℂ)) (r := R))
  have hn : (n : ℝ≥0∞) ≤ ξ.toMeasure D := by
    have hmass := congrArg (fun μ : Measure ℂ => μ univ) hx
    simp only [Measure.restrict_apply_univ,conf_apply_eq_card _ MeasurableSet.univ,mem_univ,
      Finset.filter_true,Finset.card_univ,Fintype.card_fin] at hmass
    rw [← hmass]
    rw [eraseAt_apply _ _ Metric.isOpen_ball.measurableSet,ite_eq_left hz]
    exact tsub_le_self
  have hG : (∑ i, K (z,x i)) = ∫⁻ w, K (z,w) ∂(eraseAt ξ z).toMeasure := by
    rw [← setLIntegral_eq_of_support_subset (s := D) (fun w hw => by
      by_contra! hwD
      exact hw (hlocal z w (Or.inr hwD))),hx,Ginibre.Finite.conf,lintegral_finsetSum_measure]
    simp only [lintegral_dirac]
  have hh := ENNReal.ofReal_le_ofReal (sq_particleGrad_closePairMask_le θ hε hε' hR hz x hx hM)
  rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => sq_nonneg _)] at hh
  change ENNReal.ofReal (‖particleGrad (closePairMask θ ε) (ξ,z)‖^2) ≤
    m * (n : ℝ≥0∞) * ∑ i, K (z,x i) at hh
  rw [hG] at hh
  have hfinal := mul_le_mul_right (hh.trans
    (mul_le_mul_left (mul_le_mul_right hn m) _)) (ξ.toMeasure D)
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using hfinal

/-- Integrate out the free marked coordinate by translation invariance of
planar volume. The two scalar integrals are the cutoff and its gradient. -/
theorem lintegral_logPairGradient_le (θ : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) {R : ℝ} (hR : tsupport θ.1 ⊆ Metric.ball 0 R)
    {A : ℝ} (hA : 0 ≤ A) (hθ : ∀ z, ‖θ.1 z‖ ≤ A)
    (hgθ : ∀ z, ‖gradient (θ.1 : ℂ → ℝ) z‖ ≤ A) :
    (∫⁻ p : Fin 2 → ℂ, ENNReal.ofReal (‖logPairGradient θ ε (p 1) (p 0)‖ ^ 2)) ≤
      volume (Metric.ball (0 : ℂ) R) * ENNReal.ofReal (2*A^4) *
        ((∫⁻ z : ℂ, ENNReal.ofReal (‖logClose ε z‖^2)) +
          ∫⁻ z : ℂ, ENNReal.ofReal (‖gradient (logClose ε) z‖^2)) := by
  let e : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ := MeasurableEquiv.finTwoArrow
  let D := Metric.ball (0 : ℂ) R
  let c := ENNReal.ofReal (2*A^4)
  let I : ℂ → ℝ≥0∞ := D.indicator 1
  let Q (z : ℂ) := ENNReal.ofReal (‖logClose ε z‖^2) +
    ENNReal.ofReal (‖gradient (logClose ε) z‖^2)
  have hI : Measurable I := measurable_one.indicator Metric.isOpen_ball.measurableSet
  have hl : Continuous (logClose ε) := (logClose_smooth hε hε').continuous
  have hlg : Continuous (gradient (logClose ε)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((logClose_smooth hε hε').continuous_fderiv (by simp))
  have hL : Measurable (fun z : ℂ => ENNReal.ofReal (‖logClose ε z‖^2)) :=
    (hl.norm.pow 2).measurable.ennreal_ofReal
  have hG : Measurable (fun z : ℂ => ENNReal.ofReal (‖gradient (logClose ε) z‖^2)) :=
    (hlg.norm.pow 2).measurable.ennreal_ofReal
  have hQ : Measurable Q := hL.add hG
  let F (p : ℂ × ℂ) := ENNReal.ofReal (‖logPairGradient θ ε p.2 p.1‖^2)
  have hF : Measurable F := (((continuous_logPairGradient θ hε hε').comp
    (continuous_snd.prodMk continuous_fst)).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ p : Fin 2 → ℂ, F (e p)) ≤ _
  rw [(volume_preserving_finTwoArrow ℂ).lintegral_comp hF]
  have hle (p : ℂ × ℂ) : F p ≤ I p.1 * (c * Q (p.2-p.1)) := by
    by_cases hw : p.1 ∈ D
    · have hu : ‖logPairGradient θ ε p.2 p.1‖ ≤
          A^2 * (‖logClose ε (p.2-p.1)‖ + ‖gradient (logClose ε) (p.2-p.1)‖) := by
        rw [logPairGradient_eq θ hε hε',norm_smul]
        calc
          _ ≤ ‖θ.1 p.1‖ * (‖logClose ε (p.2-p.1) • gradient (θ.1 : ℂ → ℝ) p.2‖ +
              ‖θ.1 p.2 • gradient (logClose ε) (p.2-p.1)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
          _ ≤ A * (‖logClose ε (p.2-p.1)‖ * A + A * ‖gradient (logClose ε) (p.2-p.1)‖) := by
            simp only [norm_smul]
            gcongr
            · exact hθ _
            · exact hgθ _
            · exact hθ _
          _ = _ := by ring
      have hsq := mul_le_mul_of_nonneg_left
        (show (‖logClose ε (p.2-p.1)‖ + ‖gradient (logClose ε) (p.2-p.1)‖)^2 ≤
          2 * (‖logClose ε (p.2-p.1)‖^2 + ‖gradient (logClose ε) (p.2-p.1)‖^2) by
          nlinarith [sq_nonneg (‖logClose ε (p.2-p.1)‖ - ‖gradient (logClose ε) (p.2-p.1)‖)])
        (show 0 ≤ A^4 by positivity)
      have hb : ‖logPairGradient θ ε p.2 p.1‖^2 ≤
          (2*A^4) * (‖logClose ε (p.2-p.1)‖^2 + ‖gradient (logClose ε) (p.2-p.1)‖^2) := by
        calc
          _ ≤ (A^2 * (‖logClose ε (p.2-p.1)‖ + ‖gradient (logClose ε) (p.2-p.1)‖))^2 := by
            gcongr
          _ = A^4 * (‖logClose ε (p.2-p.1)‖ +
                ‖gradient (logClose ε) (p.2-p.1)‖)^2 := by ring
          _ ≤ _ := by simpa only [← mul_assoc,mul_comm (A^4) 2] using hsq
      unfold F I c Q
      rw [indicator_of_mem hw,Pi.one_apply,one_mul,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    · simp [F,I,hw,logPairGradient_eq_zero hε hε'
        (Or.inr (fun h => hw (hR h)) : p.2 ∉ tsupport θ.1 ∨ p.1 ∉ tsupport θ.1)]
  refine (lintegral_mono hle).trans_eq ?_
  have hm : Measurable (fun p : ℂ × ℂ => I p.1 * (c * Q (p.2-p.1))) :=
    (hI.comp measurable_fst).mul ((hQ.comp (measurable_snd.sub measurable_fst)).const_mul c)
  change (∫⁻ p : ℂ × ℂ, I p.1 * (c * Q (p.2-p.1)) ∂(volume : Measure ℂ).prod volume) = _
  rw [lintegral_prod _ hm.aemeasurable]
  have he (w : ℂ) : (∫⁻ z : ℂ, Q (z-w)) = ∫⁻ z : ℂ, Q z := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℂ) (-w)).lintegral_comp hQ
  change (∫⁻ w : ℂ, ∫⁻ z : ℂ, I w * (c * Q (z-w))) = _
  calc
    _ = ∫⁻ w : ℂ, I w * (c * ∫⁻ z : ℂ, Q z) := by
      apply lintegral_congr
      intro w
      have h : Measurable (fun z : ℂ => Q (z-w)) := hQ.comp (measurable_id.sub_const w)
      simp only [← mul_assoc]
      rw [lintegral_const_mul _ h,he]
    _ = _ := by
      rw [lintegral_mul_const _ hI,lintegral_indicator_one Metric.isOpen_ball.measurableSet]
      unfold Q
      rw [lintegral_add_right _ hG,mul_assoc]

private theorem lintegral_logClose_sq_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖logClose ε z‖^2)) ≤ ENNReal.ofReal (Real.pi * ε^2) := by
  have h (z : ℂ) : ENNReal.ofReal (‖logClose ε z‖^2) ≤
      (Metric.ball (0 : ℂ) ε).indicator (1 : ℂ → ℝ≥0∞) z := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) ε
    · rw [indicator_of_mem hz,Pi.one_apply, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h := logClose_mem_Icc ε z
      rw [Real.norm_of_nonneg h.1]
      nlinarith [mul_nonneg h.1 (sub_nonneg.2 h.2)]
    · have hh : ε ≤ ‖z‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hz
      simp [hz,logClose_eq_zero hε hε' hh]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_indicator_one Metric.isOpen_ball.measurableSet,Complex.volume_ball,
    ← ENNReal.ofReal_pow hε.le,← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,
    mul_comm,← ENNReal.ofReal_mul Real.pi_pos.le]

private theorem lintegral_logClose_gradient_sq_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {C : ℝ} (hbound : ∀ s, ‖deriv logStep s‖ ≤ C) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖gradient (logClose ε) z‖^2)) ≤
      ENNReal.ofReal (2*Real.pi*C^2 / (-Real.log ε)) := by
  have hg : Continuous (gradient (logClose ε)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((logClose_smooth hε hε').continuous_fderiv (by simp))
  have hc : HasCompactSupport (fun z : ℂ => ‖gradient (logClose ε) z‖^2) := by
    apply (logClose_hasCompactSupport hε hε').mono'
    intro z hz
    by_contra hz'
    apply hz
    have h := Function.notMem_support.mp (fun h => hz' (support_fderiv_subset ℝ h))
    simp [gradient,h]
  have hi : Integrable (fun z : ℂ => ‖gradient (logClose ε) z‖^2) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport hc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_gradient_logClose_le hε hε' hbound)

private theorem exists_buffer_gradient_bound (θ : UnmarkedDense.Test) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ z, ‖θ.1 z‖ ≤ A) ∧
      ∀ z, ‖gradient (θ.1 : ℂ → ℝ) z‖ ≤ A := by
  have hg : Continuous (gradient (θ.1 : ℂ → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (θ.2.continuous_fderiv (by simp))
  have hgs : HasCompactSupport (gradient (θ.1 : ℂ → ℝ)) := by
    apply θ.1.hasCompactSupport.mono'
    intro z hz
    by_contra hz'
    apply hz
    have h := Function.notMem_support.mp (fun h => hz' (support_fderiv_subset ℝ h))
    simp [gradient,h]
  obtain ⟨A₁,h₁⟩ := θ.1.hasCompactSupport.exists_bound_of_continuous θ.2.continuous
  obtain ⟨A₂,h₂⟩ := hgs.exists_bound_of_continuous hg
  let A := max 0 (max A₁ A₂)
  exact ⟨A,le_max_left _ _,fun z => (h₁ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z => (h₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The weighted energy is finite at every separation scale. -/
theorem weighted_mask_gradient_lt_top (θ : UnmarkedDense.Test) {R : ℝ}
    (hR : tsupport θ.1 ⊆ Metric.ball 0 R) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    let D := Metric.ball (0 : ℂ) R
    (∫⁻ ξ : Conf, ξ.toMeasure D * ∫⁻ z,
        ENNReal.ofReal (‖particleGrad (closePairMask θ ε) (ξ,z)‖^2) ∂ξ.toMeasure ∂mu) < ⊤ := by
  dsimp only
  let D := Metric.ball (0 : ℂ) R
  obtain ⟨M,_,hM⟩ := exists_nestCutoff_deriv_bound
  obtain ⟨C,_,hC⟩ := exists_logStep_deriv_bound
  obtain ⟨A,hA,h₁,h₂⟩ := exists_buffer_gradient_bound θ
  have hD : volume D ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top (μ := (volume : Measure ℂ))).ne
  have hb := lintegral_logPairGradient_le θ hε hε' hR hA h₁ h₂
  have hb' := hb.trans (mul_le_mul_right
    (add_le_add (lintegral_logClose_sq_le hε hε')
      (lintegral_logClose_gradient_sq_le hε hε' hC)) _)
  have htop : (volume D * ENNReal.ofReal (2*A^4)) *
      (ENNReal.ofReal (Real.pi * ε^2) + ENNReal.ofReal (2*Real.pi*C^2 / (-Real.log ε))) < ⊤ := by
    finiteness
  have hp := hb'.trans_lt htop
  refine (weighted_mask_gradient_le θ hε hε' hR hM).trans_lt ?_
  change ENNReal.ofReal ((2*M)^2) * ((ρₑ^4 * volume D^2 + 5*ρₑ^3 * volume D + 4*ρₑ^2) *
    ∫⁻ p : Fin 2 → ℂ, ENNReal.ofReal (‖logPairGradient θ ε (p 1) (p 0)‖^2)) < ⊤
  finiteness

/-- The count-weighted particle gradient of the actual separation mask
converges to zero on every fixed buffer containing the cutoff support. -/
theorem weighted_mask_gradient_tendsto (θ : UnmarkedDense.Test) {R : ℝ}
    (hR : tsupport θ.1 ⊆ Metric.ball 0 R)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    let D := Metric.ball (0 : ℂ) R
    Tendsto (fun n => ∫⁻ ξ : Conf, ξ.toMeasure D * ∫⁻ z,
        ENNReal.ofReal (‖particleGrad (closePairMask θ (ε n)) (ξ,z)‖^2) ∂ξ.toMeasure ∂mu)
      atTop (𝓝 0) := by
  dsimp only
  let D := Metric.ball (0 : ℂ) R
  obtain ⟨M,_,hM⟩ := exists_nestCutoff_deriv_bound
  obtain ⟨C,_,hC⟩ := exists_logStep_deriv_bound
  obtain ⟨A,hA,ha₁,ha₂⟩ := exists_buffer_gradient_bound θ
  let dimConst : ℝ≥0∞ := ENNReal.ofReal ((2*M)^2) *
    (ρₑ^4 * volume D^2 + 5 * ρₑ^3 * volume D + 4 * ρₑ^2) *
    (volume D * ENNReal.ofReal (2*A^4))
  have hDtop : volume D ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top (μ := (volume : Measure ℂ))).ne
  have hcTop : dimConst ≠ ⊤ := by
    dsimp [dimConst]
    finiteness
  let q (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.pi * (ε n)^2) +
    ENNReal.ofReal (2*Real.pi*C^2 / (-Real.log (ε n)))
  have hlog : Tendsto (fun n => -Real.log (ε n)) atTop atTop := by
    have hh : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall hε⟩
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh)
  have hq : Tendsto q atTop (𝓝 0) := by
    have hleft : Tendsto (fun n => Real.pi * (ε n)^2) atTop (𝓝 0) := by
      simpa using (hlim.pow 2).const_mul Real.pi
    have hright : Tendsto (fun n => 2*Real.pi*C^2 / (-Real.log (ε n))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hlog).const_mul (2*Real.pi*C^2)
    have he : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    simpa [q,Function.comp_def] using ((he.comp hleft).add (he.comp hright))
  have hupper : Tendsto (fun n => dimConst * q n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hq (Or.inr hcTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le) ?_
  intro n
  have hpair := lintegral_logPairGradient_le θ (hε n) (hε' n) hR hA ha₁ ha₂
  have hcone := (lintegral_logClose_sq_le (hε n) (hε' n))
  have hctwo := (lintegral_logClose_gradient_sq_le (hε n) (hε' n) hC)
  have hh := (weighted_mask_gradient_le θ (hε n) (hε' n) hR hM).trans
    (mul_le_mul_right (mul_le_mul_right (hpair.trans
      (mul_le_mul_right (add_le_add hcone hctwo) _)) _) _)
  simpa only [D,dimConst,q,mul_assoc] using hh

/-- The marked test can use any smaller counting window, including the
window containing the support of the marked test. -/
theorem weighted_mask_gradient_tendsto_of_subset (θ : UnmarkedDense.Test) {R : ℝ}
    (hR : tsupport θ.1 ⊆ Metric.ball 0 R) {D : Set ℂ} (hD : D ⊆ Metric.ball 0 R)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : ∀ n, ε n < 1)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ξ : Conf, ξ.toMeasure D * ∫⁻ z,
        ENNReal.ofReal (‖particleGrad (closePairMask θ (ε n)) (ξ,z)‖^2) ∂ξ.toMeasure ∂mu)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (weighted_mask_gradient_tendsto θ hR hε hε' hlim) (fun _ => bot_le) ?_
  exact fun _ => lintegral_mono fun _ => mul_le_mul_left (measure_mono hD) _

/-- Finite raw-core energy of the actual separation mask. -/
theorem closePairMask_mem_D0 (θ : UnmarkedDense.Test) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    closePairMask θ ε ∈ D0 mu := by
  obtain ⟨R,hR⟩ := θ.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  let D := Metric.ball (0 : ℂ) R
  let ψ := closePairMask θ ε
  have hcore := closePairMask_mem_Csector θ hε hε'
  have hgrad := UnmarkedCore.particleGrad_measurable hcore
  refine ⟨hcore,(memLp_const (1 : ℝ)).mono hcore.1.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_),?_⟩
  · have h := closePairMask_mem_Icc θ ε ξ
    simpa [Real.norm_of_nonneg h.1] using h.2
  rw [memLp_two_iff_integrable_sq_norm hgrad.aestronglyMeasurable,Integrable,
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ⟨(hgrad.norm.pow_const 2).aestronglyMeasurable,?_⟩
  change (∫⁻ p, ENNReal.ofReal (‖particleGrad ψ p‖^2) ∂mu ⊗ₘ confKernel) < ⊤
  rw [Measure.lintegral_compProd ((hgrad.norm.pow_const 2).ennreal_ofReal)]
  refine (lintegral_mono (fun ξ => ?_)).trans_lt (weighted_mask_gradient_lt_top θ hR hε hε')
  change (∫⁻ z, ENNReal.ofReal (‖particleGrad ψ (ξ,z)‖^2) ∂ξ.toMeasure) ≤
    ξ.toMeasure D * ∫⁻ z, ENNReal.ofReal (‖particleGrad ψ (ξ,z)‖^2) ∂ξ.toMeasure
  by_cases hn : 1 ≤ ξ.toMeasure D
  · exact le_mul_of_one_le_left bot_le hn
  · obtain ⟨n,hnat⟩ := ξ.count_nat D Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    have hzD : ξ.toMeasure D = 0 := by
      have hn' : ¬1 ≤ n := by rw [hnat] at hn; exact_mod_cast hn
      rw [hnat, Nat.eq_zero_of_not_pos hn', Nat.cast_zero]
    have hp : ∀ᵐ z ∂ξ.toMeasure, z ∉ D := ae_iff.mpr (by simpa using hzD)
    have hpos : ∀ᵐ z ∂ξ.toMeasure, z ∈ ξ.toMeasure.support := ae_iff.2 Measure.support_mem_ae
    have hg : ∀ᵐ z ∂ξ.toMeasure, particleGrad ψ (ξ,z) = 0 := by
      filter_upwards [hp,hpos] with z hz ha
      obtain ⟨n,x,hx⟩ := Ginibre.Core.exists_tuple_restrict (eraseAt ξ z) 0 R
      have hz1 := CompactCaps.one_le_singleton_of_mem_support ξ ha
      change particleGrad (closePairMask θ ε) (ξ,z) = 0
      rw [particleGrad_closePairMask θ hε hε' hR hz1 x hx]
      have hzero (i : Fin n) : gradient (fun a : ℂ => logPairKernel θ ε (z+a,x i)) 0 = 0 :=
        logPairGradient_eq_zero hε hε' (Or.inl (fun h => hz (hR h)))
      simp [hzero]
    have hzero : (∫⁻ z, ENNReal.ofReal (‖particleGrad ψ (ξ,z)‖^2) ∂ξ.toMeasure) = 0 := by
      rw [← lintegral_zero (μ := ξ.toMeasure)]
      apply lintegral_congr_ae
      filter_upwards [hg] with z hz
      simp [hz]
    rw [hzero]
    exact bot_le

private theorem norm_stat_le_of_count_le_one {ξ : Conf} {A : Set ℂ}
    (hA : ξ.toMeasure A ≤ 1) (b : C_c(ℂ,ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖b z‖ ≤ M) (hbzero : ∀ z ∉ A, b z = 0) : ‖ξ.stat b‖ ≤ M := by
  have hmass : (ξ.toMeasure.restrict A) univ ≤ 1 := by
    rwa [Measure.restrict_apply_univ]
  let : IsFiniteMeasure (ξ.toMeasure.restrict A) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  change ‖∫ z : ℂ, b z ∂ξ.toMeasure‖ ≤ M
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hbzero]
  have he := norm_integral_le_of_norm_le_const (μ := ξ.toMeasure.restrict A)
    (Eventually.of_forall hb)
  have hreal : (ξ.toMeasure.restrict A).real univ ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hmass
  exact he.trans (by nlinarith)

/-- A masked statistic on a one-occurrence window belongs to the raw core.
The scalar truncation agrees with the statistic on the positive-mask set. -/
theorem closePairMask_stat_mem_D0 (θ b : UnmarkedDense.Test) (hθ : ∀ z, 0 ≤ θ.1 z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hplateau : ∀ z ∈ B, θ.1 z = 1) (hdiam : ∀ z ∈ B, ∀ w ∈ B, ‖z-w‖ ≤ ε^2)
    (hBsupport : tsupport (b.1 : ℂ → ℝ) ⊆ B) :
    (fun ξ => closePairMask θ ε ξ * ξ.stat b.1) ∈ D0 mu := by
  let ψ := closePairMask θ ε
  obtain ⟨A,hA'⟩ := b.1.hasCompactSupport.exists_bound_of_continuous b.2.continuous
  let M := max A 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb (z : ℂ) : ‖b.1 z‖ ≤ M := (hA' z).trans (le_max_left _ _)
  have hbzero (z : ℂ) (hz : z ∉ B) : b.1 z = 0 :=
    Function.notMem_support.mp fun h => hz (hBsupport (subset_tsupport _ h))
  have hc (ξ : Conf) (hψ : 0 < ψ ξ) : ‖ξ.stat b.1‖ ≤ M := by
    have hs := closePairMask_count_le_one θ hθ hε hε' ξ hB hBb hplateau hdiam hψ
    exact norm_stat_le_of_count_le_one hs b.1 hM hb hbzero
  let d := 2*M + 1
  have hd : 0 < d := by dsimp [d]; linarith
  let clip (s : ℝ) := s * bumpScalar (s/d)
  have hclip : ContDiff ℝ ∞ clip := contDiff_id.mul
    (bumpScalar_smooth.comp (contDiff_id.div_const d))
  have hcs : HasCompactSupport clip := by
    apply (isCompact_closedBall (0 : ℝ) d).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro s hs
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hh
    apply hs
    have he : 1 ≤ ‖s/d‖ := by
      rw [norm_div,Real.norm_of_nonneg hd.le]
      exact (le_div_iff₀ hd).2 (by simpa using hh.le)
    simp [clip,bumpScalar_eq_zero he]
  have hclip_id (s : ℝ) (hs : ‖s‖ ≤ M) : clip s = s := by
    have he : ‖s/d‖ ≤ 1 / 2 := by
      rw [norm_div,Real.norm_of_nonneg hd.le]
      exact (div_le_iff₀ hd).2 (hs.trans (by dsimp [d]; linarith))
    simp [clip,bumpScalar_plateau he]
  have htest := UnmarkedDense.scalarCylinder_mem_D0 b hclip hcs
  obtain ⟨C,hC⟩ := hcs.exists_bound_of_continuous hclip.continuous
  have hp : (ψ * fun ξ => clip (ξ.stat b.1)) ∈ D0 mu :=
    ConfQuasiRegular.mul_mem_D0_of_bounded (closePairMask_mem_D0 θ hε hε') htest
      (M := 1) (N := C) (fun ξ => by
        have h := closePairMask_mem_Icc θ ε ξ
        simpa [ψ,Real.norm_of_nonneg h.1] using h.2) (fun ξ => hC _)
  have he : (fun ξ => ψ ξ * ξ.stat b.1) = ψ * fun ξ => clip (ξ.stat b.1) := by
    funext ξ
    change ψ ξ * ξ.stat b.1 = ψ ξ * clip (ξ.stat b.1)
    by_cases hψ : 0 < ψ ξ
    · rw [hclip_id _ (hc ξ hψ)]
    · have hzero : ψ ξ = 0 := le_antisymm (le_of_not_gt hψ) (closePairMask_mem_Icc θ ε ξ).1
      simp [hzero]
  rw [he]
  exact hp

end FactorialBound

section ConcreteCell

private def plateauClip (s : ℝ) : ℝ := bumpScalar (2 * (s-1))

private theorem plateauClip_smooth : ContDiff ℝ ∞ plateauClip :=
  bumpScalar_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem plateauClip_compact : HasCompactSupport plateauClip := by
  apply (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra! hh
  have he : 1 ≤ ‖2*(s-1)‖ := by
    rcases lt_or_ge s 1 with hl | hu
    · rw [Real.norm_of_nonpos (by linarith)]
      have : s < -2 := lt_of_not_ge fun h => hh ⟨h,by linarith⟩
      linarith
    · rw [Real.norm_of_nonneg (by linarith)]
      have : 2 < s := lt_of_not_ge fun h => hh ⟨by linarith,h⟩
      linarith
  exact hs (bumpScalar_eq_zero he)

private theorem plateauClip_bounds (s : ℝ) : plateauClip s ∈ Icc (0 : ℝ) 1 :=
  ⟨ConfFormNest.nestCutoff.nonneg,ConfFormNest.nestCutoff.le_one⟩

private theorem plateauClip_one : plateauClip 1 = 1 := bumpScalar_plateau (by norm_num)

private theorem plateauClip_zero {s : ℝ} (hs : s < 1/2) : plateauClip s = 0 := by
  apply bumpScalar_eq_zero
  rw [Real.norm_of_nonpos (by linarith)]
  linarith

theorem occupationPlateau_mem_D0 (i o : UnmarkedDense.Test) : occupationPlateau i o ∈ D0 mu :=
  ConfQuasiRegular.mul_mem_D0_of_bounded
    (UnmarkedDense.scalarCylinder_mem_D0 i plateauClip_smooth plateauClip_compact)
    (UnmarkedDense.scalarCylinder_mem_D0 o plateauClip_smooth plateauClip_compact)
    (M := 1) (N := 1)
    (fun ξ => by
      change ‖plateauClip (ξ.stat i.1)‖ ≤ 1
      have h := plateauClip_bounds (ξ.stat i.1)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
    (fun ξ => by
      change ‖plateauClip (ξ.stat o.1)‖ ≤ 1
      have h := plateauClip_bounds (ξ.stat o.1)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)

/-- A genuine cell for the fixed separation mask and a supported partition
piece, including the finite-energy and exit-plateau fields. -/
theorem exists_concrete_cell (θ b bi : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hθ : ∀ z, 0 ≤ θ.1 z)
    (hbuffer : ∀ z x, x ∈ tsupport (b.1 : ℂ → ℝ) → ‖z-x‖ ≤ ε → θ.1 z = 1)
    {c : ℂ} (hc : c ∈ tsupport (b.1 : ℂ → ℝ)) (hbi : ∀ z, 0 ≤ bi.1 z)
    (hbis : tsupport (bi.1 : ℂ → ℝ) ⊆ Metric.ball c (ε^2/16)) :
    ∃ C : Cell, C.ψ = closePairMask θ ε ∧ C.bi = bi.1 ∧ C.b = b.1 ∧
      IsOpen C.inner ∧ tsupport (C.bi : ℂ → ℝ) ⊆ C.inner ∧
        tsupport (C.probe : ℂ → ℝ) ⊆ C.outer := by
  let r := ε^2 / 16
  obtain ⟨i,o,β,hr,hdiam,hwidth,hbounds,hip,his,hop,hos,hβp,hβs⟩ := exists_cell_bumps c hε hε'
  change 0 < r at hr
  change 2 * (5*r) < ε^2 at hdiam
  change 5*r < ε at hwidth
  let W := Metric.ball c r
  let U := Metric.ball c (2*r)
  let V := Metric.ball c (4*r)
  let Z := Metric.ball c (5*r)
  have hWU : W ⊆ U := Metric.ball_subset_ball (by linarith)
  have hUV : U ⊆ V := Metric.ball_subset_ball (by linarith)
  have hVZ : V ⊆ Z := Metric.ball_subset_ball (by linarith)
  have hZ (z : ℂ) (hz : z ∈ Z) : θ.1 z = 1 := by
    have hz' : dist z c < 5*r := Metric.mem_ball.1 hz
    rw [dist_eq_norm] at hz'
    exact hbuffer z c hc (hz'.trans hwidth).le
  have hdist (z : ℂ) (hz : z ∈ Z) (w : ℂ) (hw : w ∈ Z) : ‖z-w‖ ≤ ε^2 := by
    rw [← dist_eq_norm]
    have hzw : dist z w < 5*r + 5*r := (dist_triangle_right z w c).trans_lt (add_lt_add
      (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hw))
    exact hzw.le.trans (by linarith)
  have hUcompact : IsCompact (closure U) :=
    (isCompact_closedBall c (2*r)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hUnest : closure U ⊆ V :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  let probe : UnmarkedDense.Test := ⟨β.1 * b.1,β.2.mul b.2⟩
  have hprobes : tsupport (probe.1 : ℂ → ℝ) ⊆ V := tsupport_mul_subset_left.trans hβs
  have hprobez (z : ℂ) (hz : z ∉ V) : probe.1 z = 0 :=
    Function.notMem_support.mp fun h => hz (hprobes (subset_tsupport _ h))
  have hbiz (z : ℂ) (hz : z ∉ W) : bi.1 z = 0 :=
    Function.notMem_support.mp fun h => hz (hbis (subset_tsupport _ h))
  have hiz (z : ℂ) (hz : z ∉ U) : i.1 z = 0 :=
    Function.notMem_support.mp fun h => hz (his (subset_tsupport _ h))
  have hoz (z : ℂ) (hz : z ∉ Z) : o.1 z = 0 :=
    Function.notMem_support.mp fun h => hz (hos (subset_tsupport _ h))
  let ψ := closePairMask θ ε
  have hψZ (ξ : Conf) (hξ : 0 < ψ ξ) : ξ.toMeasure Z ≤ 1 :=
    closePairMask_count_le_one θ hθ hε hε' ξ Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball hZ hdist hξ
  have hmem (q : UnmarkedDense.Test) (hq : tsupport (q.1 : ℂ → ℝ) ⊆ Z) :
      (fun ξ => ψ ξ * ξ.stat q.1) ∈ D0 mu :=
    closePairMask_stat_mem_D0 θ q hθ hε hε' Metric.isOpen_ball.measurableSet Metric.isBounded_ball
      hZ hdist hq
  obtain ⟨M',hM'⟩ := b.1.hasCompactSupport.exists_bound_of_continuous b.2.continuous
  let M := max M' 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbM (z : ℂ) : ‖b.1 z‖ ≤ M := (hM' z).trans (le_max_left _ _)
  let u := occupationPlateau i o
  let uf : D0Subtype mu := ⟨u,occupationPlateau_mem_D0 i o⟩
  obtain ⟨L,hL⟩ := plateauClip_compact.deriv.exists_bound_of_continuous
    (plateauClip_smooth.continuous_deriv (by simp))
  have hbL (s : ℝ) : ‖deriv plateauClip s‖ ≤ (Real.toNNReal L : ℝ) :=
    (hL s).trans (Real.le_coe_toNNReal L)
  obtain ⟨κ,hκ,_⟩ :=
    FormCalculus.smooth_chain_rule (coreEmbed uf) plateauClip_smooth hbL
  have hκ' : (⇑(ginForm.incl κ)) =ᵐ[mu] fun ξ => plateauClip (u ξ) := by
    change (⇑(ginForm.incl κ)) =ᵐ[mu] (plateauClip ∘ u)
    exact hκ.trans ((incl_core_ae uf).mono fun ξ h => congrArg plateauClip h)
  let C : Cell :=
    { ψ := ψ, ψ_measurable := (closePairMask_mem_Csector θ hε hε').1
      ψ_nonneg := fun ξ => (closePairMask_mem_Icc θ ε ξ).1
      bi := bi.1, bi_nonneg := hbi, b := b.1, b_measurable := b.2.continuous.measurable
      probe := probe.1, inner := U, outer := V, compact_inner := hUcompact, nested := hUnest
      outer_measurable := Metric.isOpen_ball.measurableSet
      bi_zero := fun z hz => hbiz z (fun hw => hz (hWU hw)), probe_zero := hprobez
      probe_flat := fun z hz => by
        change β.1 z * b.1 z = b.1 z
        rw [hβp z (Metric.ball_subset_closedBall hz),one_mul]
      F_mem := hmem bi (hbis.trans (hWU.trans (hUV.trans hVZ)))
      G_mem := hmem probe (hprobes.trans hVZ)
      M := M, M_nonneg := hM
      terminal_le := fun q => by
        have h := closePairMask_mem_Icc θ ε q.1
        rw [norm_mul,Real.norm_of_nonneg h.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (hbM _)
      probe_le := fun ξ => by
        by_cases hξ : 0 < ψ ξ
        · have hp := norm_stat_le_of_count_le_one ((measure_mono hVZ).trans (hψZ ξ hξ))
            probe.1 hM (fun z => by
              change ‖β.1 z * b.1 z‖ ≤ M
              rw [norm_mul,Real.norm_of_nonneg (hbounds z).2.2.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hbounds z).2.2.2).trans (hbM z))
            hprobez
          rw [norm_mul,Real.norm_of_nonneg (closePairMask_mem_Icc θ ε ξ).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (closePairMask_mem_Icc θ ε ξ).2).trans hp
        · have hz : ψ ξ = 0 := le_antisymm (le_of_not_gt hξ) (closePairMask_mem_Icc θ ε ξ).1
          rw [hz,zero_mul,norm_zero]; exact hM
      u := u
      u_cont := ConfQuasiRegular.continuous_of_mem_Csector (occupationPlateau_mem_D0 i o).1
      plateau := fun ξ hn => by
        have hψ : 0 < ψ ξ := lt_of_le_of_ne (closePairMask_mem_Icc θ ε ξ).1
          (Ne.symm fun hz => hn (by rw [hz,zero_mul]))
        have hw : 0 < ξ.toMeasure W := by
          apply pos_iff_ne_zero.2
          intro hz
          apply hn
          have hbz : ξ.stat bi.1 = 0 := by
            change (∫ z, bi.1 z ∂ξ.toMeasure) = 0
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hbiz,
              Measure.restrict_eq_zero.2 hz,integral_zero_measure]
          rw [hbz,mul_zero]
        obtain ⟨z,hz,hz1⟩ := positive_singleton_of_mem_open (hWU.trans (hUV.trans hVZ)) hw (hψZ ξ hψ)
        have hzZ := hWU.trans (hUV.trans hVZ) hz
        apply occupationPlateau_eq_one i o
        · rw [stat_chart Metric.isOpen_ball.measurableSet hzZ hz1 (hψZ ξ hψ) i.1
            (fun w hw => hiz w fun h => hw ((hUV.trans hVZ) h))]
          exact hip z (Metric.ball_subset_closedBall hz)
        · rw [stat_chart Metric.isOpen_ball.measurableSet hzZ hz1 (hψZ ξ hψ) o.1 hoz]
          exact hop z (Metric.ball_subset_closedBall (hUV (hWU hz)))
      counts := fun ξ => occupationPlateau_counts i o Metric.isBounded_ball
        Metric.isOpen_ball.measurableSet Metric.isBounded_ball Metric.isOpen_ball.measurableSet
        (fun z => (hbounds z).1) hiz (fun z => (hbounds z).2.1.1)
        (fun z hz => hop z (Metric.ball_subset_closedBall hz)) (ξ := ξ)
      κ := κ
      κ_bounds := hκ'.mono fun ξ h => by rw [h]; exact plateauClip_bounds (u ξ)
      κ_one := hκ'.mono fun ξ h hu => by
        rw [h]
        change plateauClip (u ξ) = 1
        rw [hu,plateauClip_one]
      κ_zero := hκ'.mono fun ξ h hu => h.trans (plateauClip_zero hu) }
  exact ⟨C,rfl,rfl,rfl,Metric.isOpen_ball,hbis.trans hWU,hprobes⟩

/-- Spatial cell records for a finite partition of the nonnegative marked test. -/
theorem exists_concrete_cell_partition (θ b : UnmarkedDense.Test) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hb : ∀ z, 0 ≤ b.1 z) (hθ : ∀ z, 0 ≤ θ.1 z)
    (hbuffer : ∀ z x, x ∈ tsupport (b.1 : ℂ → ℝ) → ‖z-x‖ ≤ ε → θ.1 z = 1) :
    ∃ (s : Finset (tsupport (b.1 : ℂ → ℝ))) (C : (tsupport (b.1 : ℂ → ℝ)) → Cell),
      (∀ j, (C j).ψ = closePairMask θ ε ∧ (C j).b = b.1 ∧
        IsOpen (C j).inner ∧ tsupport ((C j).bi : ℂ → ℝ) ⊆ (C j).inner ∧
        tsupport ((C j).probe : ℂ → ℝ) ⊆ (C j).outer) ∧
      ∀ z, ∑ j ∈ s, (C j).bi z = b.1 z := by
  obtain ⟨s,bi,hnonneg,hsupp,hsum⟩ := exists_test_partition b hb
    (r := ε^2/16) (by positivity)
  choose C hC using fun j => exists_concrete_cell θ b (bi j) hε hε' hθ hbuffer
    j.2 (hnonneg j) (hsupp j)
  exact ⟨s,C,fun j => ⟨(hC j).1,(hC j).2.2⟩,fun z => by
    simp_rw [fun j => (hC j).2.1]
    exact hsum z⟩

end ConcreteCell

end Ginibre.Dyn.ChartEnergy
