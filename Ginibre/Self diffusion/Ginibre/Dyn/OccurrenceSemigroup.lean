import Ginibre.Dyn.NonCollisionCap
import Ginibre.Dyn.AtomBranches

/-! The killed transition of an occurrence of the unmarked Ginibre path. -/
noncomputable section
namespace Ginibre.Dyn.OccurrenceSemigroup
open MeasureTheory ProbabilityTheory Set Filter Ginibre.ConfSpace
open Ginibre.Dirichlet Ginibre.Dyn.AtomBranches Ginibre.Dyn.UnmarkedCore
open Ginibre.Dyn.GinConfKernel (P)
open scoped ENNReal NNReal

abbrev State := Conf × ℂ
abbrev equilibrium := mu.bind P
abbrev m := particleMeasure mu

/-- Success gives the entire terminal configuration together with the continued point. -/
def branchRow (p : EndpointInput) : Measure State :=
  match «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 with
  | some y => Measure.dirac (p.1 p.2.2.1, y)
  | none => 0

theorem measurable_branchRow : Measurable branchRow := by
  classical
  let out (p : EndpointInput) := Sum.elim id (fun _ : Unit => (0:ℂ)) (endpoint p)
  have ho : Measurable out := (measurable_id.sumElim measurable_const).comp measurable_endpoint
  have he : Measurable (fun p : EndpointInput => (p.1 p.2.2.1, out p)) :=
    (by fun_prop : Measurable fun p : EndpointInput => p.1 p.2.2.1).prodMk ho
  have hid : branchRow = fun p : EndpointInput =>
      if «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 = none then 0 else Measure.dirac (p.1 p.2.2.1, out p) := by
    funext p
    cases h : «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [branchRow,endpoint,out,h]
  rw [hid]
  exact measurable_const.ite measurableSet_continue_none (Measure.measurable_dirac.comp he)

private def args (a : ℝ≥0 × State) (w : Path) : EndpointInput := (w,0,a.1,a.2.2)
private theorem measurable_args : Measurable (Function.uncurry args) := by
  unfold args Function.uncurry
  fun_prop

/-- One joint kernel in the lag, starting configuration and point. Failure has zero mass. -/
def jointKernel : Kernel (ℝ≥0 × State) State where
  toFun a := (P a.2.1).bind (fun w => branchRow (args a w))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have h := (Measure.measurable_coe hB).comp (measurable_branchRow.comp measurable_args)
    have hw (a) := (measurable_branchRow.comp measurable_args).comp (measurable_prodMk_left (x:=a))
    change Measurable fun a => ((P a.2.1).bind fun w => branchRow (args a w)) B
    have he (a : ℝ≥0 × State) : ((P a.2.1).bind fun w => branchRow (args a w)) B =
        ∫⁻ w, branchRow (args a w) B ∂P a.2.1 := Measure.bind_apply hB (hw a).aemeasurable
    simp_rw [he]
    exact h.lintegral_kernel_prod_right' (κ:=P.comap (fun a : ℝ≥0 × State => a.2.1) (by fun_prop))

def T (t : ℝ≥0) : Kernel State State := jointKernel.comap (fun a => (t,a)) measurable_prodMk_left

def act (t : ℝ≥0) (f : State → ℝ≥0∞) (a : State) := ∫⁻ b, f b ∂T t a

theorem measurable_act {f : State → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun a : ℝ≥0 × State => act a.1 f a.2) :=
  (Measure.measurable_lintegral hf).comp jointKernel.measurable

def value (f : State → ℝ≥0∞) (p : EndpointInput) := ∫⁻ b, f b ∂branchRow p

theorem value_eq (f : State → ℝ≥0∞) (p : EndpointInput) :
    value f p = («continue?» p.1 p.2.1 p.2.2.1 p.2.2.2).elim 0 (fun y => f (p.1 p.2.2.1, y)) := by
  cases h : «continue?» p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [value, branchRow,h]

theorem measurable_value {f : State → ℝ≥0∞} (hf : Measurable f) : Measurable (value f) :=
  (Measure.measurable_lintegral hf).comp measurable_branchRow

theorem act_eq {f : State → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) (a : State) :
    act t f a = ∫⁻ w, value f (w,0,t,a.2) ∂P a.1 := by
  exact Measure.lintegral_bind ((measurable_branchRow.comp measurable_args).comp
    (measurable_prodMk_left (x := (t,a)))).aemeasurable hf.aemeasurable

theorem mass_le_one (t : ℝ≥0) (a : State) : T t a univ ≤ 1 := by
  rw [← show act t (fun _ => 1) a = T t a univ by simp [act], act_eq (f:=fun _ => 1) measurable_const]
  apply (lintegral_mono (g := fun _ => 1) _).trans (by simp)
  intro w
  change value _ (w,0,t,a.2) ≤ 1
  rw [value_eq]
  cases «continue?» w 0 t a.2 <;> simp

instance finiteT (t : ℝ≥0) : IsFiniteKernel (T t) :=
  ⟨⟨1, by simp, mass_le_one t⟩⟩

abbrev past (s : ℝ≥0) := DiffusionUniqueness.past (X:=Conf) s
abbrev shift (s : ℝ≥0) := DiffusionUniqueness.shift (X:=Conf) s
private theorem past_le (t : ℝ≥0) : past t ≤ (inferInstance : MeasurableSpace Path) :=
  iSup_le fun s => (ContinuousMap.measurable_eval s.val).comap_le
private theorem measurable_shift (t : ℝ≥0) : Measurable (shift t) :=
  ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (t+q)

/-- The deterministic-time Markov identity with a past-measurable parameter and arbitrary
jointly measurable nonnegative future test. Rectangle uniqueness gives the extension. -/
theorem markov_parameter {A : Type*} [MeasurableSpace A] (x : Conf) (s : ℝ≥0)
    {Z : Path → A} (hZ : @Measurable _ _ (past s) _ Z) {F : A × Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F (Z w,shift s w) ∂P x) = ∫⁻ w, ∫⁻ v, F (Z w,v) ∂P (w s) ∂P x := by
  let k := P.comap (fun w : Path => w s) (ContinuousMap.measurable_eval s)
  have hz := hZ.mono (past_le s) le_rfl
  have h₁ := hz.prodMk (measurable_shift s)
  have h₂ : Measurable (fun p : Path × Path => (Z p.1,p.2)) := (hz.comp (measurable_fst (β:=Path))).prodMk measurable_snd
  have he : (P x).map (fun w => (Z w,shift s w)) =
      ((P x) ⊗ₘ k).map (fun p : Path × Path => (Z p.1,p.2)) := by
    apply Measure.ext_prod
    intro B C hB hC
    rw [Measure.map_apply h₁ (hB.prod hC),Measure.map_apply h₂ (hB.prod hC)]
    change P x ((Z ⁻¹' B) ∩ shift s ⁻¹' C) = ((P x) ⊗ₘ k) ((Z ⁻¹' B) ×ˢ C)
    rw [Measure.compProd_apply_prod (hz hB) hC]
    exact GinConfKernel.P_markov x s (hZ hB) hC
  rw [← lintegral_map hF h₁, he, lintegral_map hF h₂]
  exact Measure.lintegral_compProd (μ:=P x) (κ:=k) (hF.comp h₂)

private def stop (s : ℝ≥0) (w : Path) : Path :=
  ⟨fun q => w (min q s), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem past_stop (s : ℝ≥0) : @Measurable _ _ (past s) _ (stop s) := by
  apply (@ContinuousMap.measurable_iff_eval ℝ≥0 Conf _ _ _ _ _ _ _ _ Path (past s) (stop s)).mpr
  intro q
  exact measurable_iff_comap_le.mpr (le_iSup (fun u : Iic s =>
    MeasurableSpace.comap (DiffusionUniqueness.ev (X:=Conf) u.val) _) ⟨min q s,show min q s ≤ s from min_le_right _ _⟩)

theorem past_endpoint (s : ℝ≥0) (z : ℂ) :
    @Measurable Path _ (past s) _ (fun w => endpoint (w,0,s,z)) := by
  have h : (fun w : Path => endpoint (stop s w,0,s,z)) = fun w => endpoint (w,0,s,z) := by
    funext w
    have he := continue_congrOn (s:=0) (t:=s) (w:=stop s w) (v:=w)
      (fun q hq => congrArg w (min_eq_left (by rw [uIcc_of_le (a := (0:ℝ≥0)) (b := s) (by positivity)] at hq; exact hq.2))) z
    simp only [endpoint,he]
  rw [←h]
  exact measurable_endpoint.comp ((past_stop s).prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))

theorem continue_shift (w : Path) (s t : ℝ≥0) (z : ℂ) :
    «continue?» (shift s w) 0 t z = «continue?» w s (s+t) z := by
  have iffSome (y : ℂ) : «continue?» (shift s w) 0 t z = some y ↔ «continue?» w s (s+t) z = some y := by
    constructor <;> intro h
    · obtain ⟨a,ha,hy⟩ := continue_eq_some_iff.mp h
      let b : AtomPath := ⟨fun q => a (q-s), a.continuous.comp (continuous_id.sub continuous_const)⟩
      exact continue_eq_some_iff.mpr (exists_isTrace b (by simpa [b] using ha.1)
        (fun q hq => by
          rw [uIcc_of_le (le_add_of_nonneg_right (bot_le : 0 ≤ t))] at hq
          have hh := ha.2.2 (q-s) (by rw [uIcc_of_le (a := (0:ℝ≥0)) (b := t) (by positivity)]; exact ⟨bot_le,tsub_le_iff_right.mpr (by simpa [add_comm] using hq.2)⟩)
          simpa [b,shift,DiffusionUniqueness.shift,add_tsub_cancel_of_le hq.1] using hh)
        |>.imp fun a' ha' => ⟨ha'.1,ha'.2.trans (by simpa [b] using hy)⟩)
    · obtain ⟨a,ha,hy⟩ := continue_eq_some_iff.mp h
      let b : AtomPath := ⟨fun q => a (s+q), a.continuous.comp (continuous_const.add continuous_id)⟩
      exact continue_eq_some_iff.mpr (exists_isTrace b (by simpa [b] using ha.1)
        (fun q hq => ha.2.2 (s+q) (by
          rw [uIcc_of_le (a := (0:ℝ≥0)) (b := t) (by positivity)] at hq
          rw [uIcc_of_le (le_add_of_nonneg_right (bot_le : 0 ≤ t))]
          exact ⟨le_add_of_nonneg_right bot_le,add_le_add_right hq.2 s⟩))
        |>.imp fun a' ha' => ⟨ha'.1,ha'.2.trans hy⟩)
  exact Option.ext iffSome

private def after (f : State → ℝ≥0∞) (t : ℝ≥0) (a : (ℂ ⊕ Unit) × Path) : ℝ≥0∞ :=
  Sum.elim (fun z => value f (a.2,0,t,z)) (fun _ => 0) a.1

private theorem measurable_after {f : State → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (after f t) := by
  classical
  let z : (ℂ ⊕ Unit) → ℂ := Sum.elim id (fun _ => 0)
  have hz : Measurable z := measurable_id.sumElim measurable_const
  have he : after f t = fun a : (ℂ ⊕ Unit) × Path =>
      if a.1 ∈ range (Sum.inl : ℂ → ℂ ⊕ Unit) then value f (a.2,0,t,z a.1) else 0 := by
    funext ⟨e,w⟩
    cases e <;> simp [after,z]
  rw [he]
  exact ((measurable_value hf).comp (measurable_snd.prodMk
    (measurable_const.prodMk (measurable_const.prodMk (hz.comp measurable_fst))))).ite
    (measurable_fst measurableSet_range_inl) measurable_const

theorem act_add {f : State → ℝ≥0∞} (hf : Measurable f) (s t : ℝ≥0) (a : State) :
    act (s+t) f a = act s (act t f) a := by
  have ht : Measurable (act t f) := (Measure.measurable_lintegral hf).comp (T t).measurable
  rw [act_eq hf,act_eq ht]
  have hm := markov_parameter a.1 s (past_endpoint s a.2) (measurable_after hf t)
  apply Eq.trans _ (hm.trans _)
  · apply lintegral_congr
    intro w
    rw [value_eq, ← continue_bind (s:=0) (t:=s) (u:=s+t) bot_le (by simp)]
    cases h : «continue?» w 0 s a.2 <;> simp [after,endpoint,h,value_eq,continue_shift]; rfl
  · apply lintegral_congr
    intro w
    rw [value_eq]
    cases h : «continue?» w 0 s a.2 <;> simp [after,endpoint,h,act_eq hf]

theorem T_add (s t : ℝ≥0) : T (s+t) = T t ∘ₖ T s := by
  ext a B hB
  let f := B.indicator (fun _ : State => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hB
  have h (u : ℝ≥0) (a : State) : act u f a = T u a B := by simp [act,f,lintegral_indicator hB]
  rw [Kernel.comp_apply' _ _ _ hB, ← h (s+t) a, act_add hf]
  exact lintegral_congr fun b => h t b

theorem act_subdivide {f : State → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) (n : ℕ) :
    act ((n+1) • t) f = (act t)^[n+1] f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Function.iterate_succ_apply', ← ih]
      funext a
      rw [add_comm,act_add hf]

def startCount (G : Path × ℂ → ℝ≥0∞) (w : Path) := ∫⁻ z, G (w,z) ∂(w 0).toMeasure

private theorem measurable_startCount {G : Path × ℂ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (startCount G) :=
  hG.lintegral_kernel_prod_right' (κ:=Campbell.confKernel.comap (fun w : Path => w 0) (ContinuousMap.measurable_eval 0))

/-- Count each initial occurrence exactly once before integrating out the unmarked path. -/
theorem integrate_starts {G : Path × ℂ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ a : State, ∫⁻ w, G (w,a.2) ∂P a.1 ∂m) = ∫⁻ w, startCount G w ∂equilibrium := by
  have hm : Measurable (fun a : State => ∫⁻ w, G (w,a.2) ∂P a.1) :=
    (hG.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
      (κ:=P.comap Prod.fst measurable_fst)
  rw [m,particleMeasure,Measure.lintegral_compProd hm,Measure.lintegral_bind P.aemeasurable (measurable_startCount hG).aemeasurable]
  apply lintegral_congr
  intro ξ
  change (∫⁻ z, ∫⁻ w, G (w,z) ∂P ξ ∂ξ.toMeasure) = _
  refine (lintegral_lintegral_swap (μ:=ξ.toMeasure) (ν:=P ξ) (f:=fun z w => G (w,z)) (hG.comp measurable_swap).aemeasurable).trans ?_
  apply lintegral_congr_ae
  filter_upwards [GinConfKernel.P_normal ξ] with w hw
  change (∫⁻ z, G (w,z) ∂ξ.toMeasure) = ∫⁻ z, G (w,z) ∂(w 0).toMeasure
  change w 0 = ξ at hw
  rw [hw]

private def pairCount (f g : State → ℝ≥0∞) (w : Path) (s t : ℝ≥0) :=
  ∫⁻ z, f (w s,z) * value g (w,s,t,z) ∂(w s).toMeasure

private theorem measurable_pairTest {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (s t : ℝ≥0) :
    Measurable (fun a : Path × ℂ => f (a.1 s,a.2) * value g (a.1,s,t,a.2)) :=
  (hf.comp (((ContinuousMap.measurable_eval s).comp measurable_fst).prodMk measurable_snd)).mul
    ((measurable_value hg).comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))

private theorem pairing_path {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (t : ℝ≥0) :
    (∫⁻ a, f a * act t g a ∂m) = ∫⁻ w, pairCount f g w 0 t ∂equilibrium := by
  refine Eq.trans ?_ (integrate_starts (measurable_pairTest hf hg 0 t))
  apply lintegral_congr
  intro a
  rw [act_eq hg, ← lintegral_const_mul _ (show Measurable (fun w : Path => value g (w,0,t,a.2)) from (measurable_value hg).comp (measurable_id.prodMk measurable_const))]
  exact lintegral_congr_ae ((GinConfKernel.P_normal a.1).mono fun w hw => by change w 0 = a.1 at hw; simp [hw])

private theorem branch_atom {w : Path} {s t : ℝ≥0} {z y : ℂ}
    (h : «continue?» w s t z = some y) : (w t).toMeasure {y} = 1 := by
  obtain ⟨a,ha,hy⟩ := continue_eq_some_iff.mp h
  exact hy ▸ ha.2.2 t right_mem_uIcc

private def graphWeight (f g : State → ℝ≥0∞) (w : Path) (s t : ℝ≥0) (p : ℂ × ℂ) : ℝ≥0∞ :=
  if «continue?» w s t p.1 = some p.2 then f (w s,p.1)*g (w t,p.2) else 0

private theorem measurable_graphWeight {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (w : Path) (s t : ℝ≥0) : Measurable (graphWeight f g w s t) := by
  have he : MeasurableSet {p : ℂ × ℂ | «continue?» w s t p.1 = some p.2} := by
    let e (p : ℂ × ℂ) := endpoint (w,s,t,p.1)
    have hm : Measurable e := measurable_endpoint.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst)))
    let pick : ℂ ⊕ Unit → ℂ := Sum.elim id (fun _ => 0)
    have hp : Measurable pick := measurable_id.sumElim measurable_const
    have h₁ := measurableSet_range_inl.preimage hm
    have h₂ := measurableSet_eq_fun (hp.comp hm) (measurable_snd (α:=ℂ) (β:=ℂ))
    convert h₁.inter h₂ using 1
    ext p
    cases h : «continue?» w s t p.1 <;> simp [e,pick,endpoint,h]
  exact ((hf.comp (measurable_const.prodMk measurable_fst)).mul
    (hg.comp (measurable_const.prodMk measurable_snd))).ite he measurable_const

private theorem graph_row (f g : State → ℝ≥0∞) (w : Path) (s t : ℝ≥0) (z : ℂ) :
    (∫⁻ y, graphWeight f g w s t (z,y) ∂(w t).toMeasure) =
      f (w s,z) * value g (w,s,t,z) := by
  classical
  rw [value_eq]
  cases h : «continue?» w s t z with
  | none => simp [graphWeight,h]
  | some a =>
    have he (y : ℂ) : graphWeight f g w s t (z,y) =
        ({a}:Set ℂ).indicator (fun _ => f (w s,z)*g (w t,a)) y := by
      by_cases hy : a = y
      · subst y; simp [graphWeight,h]
      · simp [graphWeight,h,hy, Ne.symm hy]
    simp_rw [he]
    rw [lintegral_indicator_const (measurableSet_singleton _),branch_atom h,mul_one]
    rfl

private theorem pairCount_swap {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (w : Path) (s t : ℝ≥0) : pairCount f g w s t = pairCount g f w t s := by
  unfold pairCount
  simp_rw [← graph_row]
  rw [lintegral_lintegral_swap (f:=fun z y => graphWeight f g w s t (z,y)) (measurable_graphWeight hf hg w s t).aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro z
  simp only [graphWeight,continue_swap (s:=s) (t:=t) (z:=z) (y:=y),mul_comm]

private def extendSeg (t : ℝ≥0) (u : C(Icc (0:ℝ≥0) t,Conf)) : Path :=
  u.comp ⟨fun r => ⟨min r t,bot_le,min_le_right _ _⟩, (continuous_id.min continuous_const).subtype_mk _⟩

private theorem measurable_extendSeg (t : ℝ≥0) : Measurable (extendSeg t) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem reversal_stopped (t : ℝ≥0) :
    equilibrium.map (revPath t) = equilibrium.map (stop t) := by
  have hh := congrArg (Measure.map (extendSeg t)) (GinConfAssociation.P_segment_reversal t)
  rw [Measure.map_map (measurable_extendSeg t) (DiffusionReversal.measurable_revSeg t),
    Measure.map_map (measurable_extendSeg t) (DiffusionReversal.measurable_seg t)] at hh
  have hr : extendSeg t ∘ DiffusionReversal.revSeg t = revPath t := by
    funext w; ext q : 1
    change w (t-min q t) = w (t-q)
    congr 1
    rcases le_total q t with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h,tsub_self,tsub_eq_zero_of_le h]
  rwa [hr] at hh

/-- Detailed balance on the (generally infinite) one-occurrence measure, including killing. -/
theorem symmetric {f g : State → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (t : ℝ≥0) :
    (∫⁻ a, f a * act t g a ∂m) = ∫⁻ a, g a * act t f a ∂m := by
  rw [pairing_path hf hg,pairing_path hg hf]
  let H (w : Path) := pairCount f g w 0 t
  have hH : Measurable H := measurable_startCount (measurable_pairTest hf hg 0 t)
  have he := congrArg (fun ν : Measure Path => ∫⁻ w, H w ∂ν) (reversal_stopped t)
  have hrev : Measurable (revPath t) := ContinuousMap.measurable_iff_eval.mpr fun q =>
    ContinuousMap.measurable_eval (t-q)
  rw [lintegral_map hH hrev, lintegral_map hH ((past_stop t).mono (past_le t) le_rfl)] at he
  have hs (w : Path) : H (stop t w) = pairCount f g w 0 t := by
    have heq (q : ℝ≥0) (hq : q ≤ t) : stop t w q = w q := by change w (min q t) = _; rw [min_eq_left hq]
    have hc := continue_congrOn (s:=0) (t:=t) (w:=stop t w) (v:=w)
      (fun q hq => heq q (by rw [uIcc_of_le (a:=(0:ℝ≥0)) (b:=t) bot_le] at hq; exact hq.2))
    simp only [H,pairCount,value_eq,hc,heq 0 bot_le,heq t le_rfl]
  have hr (w : Path) : H (revPath t w) = pairCount g f w 0 t := by
    apply Eq.trans _ (pairCount_swap hf hg w t 0)
    have hc (z) := continue_rev (w:=w) (T:=t) (s:=t) (t:=0) le_rfl bot_le z
    simp only [tsub_self,tsub_zero] at hc
    have h₀ : revPath t w 0 = w t := by simp [revPath]
    have ht : revPath t w t = w 0 := by simp [revPath]
    simp only [H,pairCount,value_eq,hc,h₀,ht]
  simpa only [hs,hr] using he.symm

theorem subinvariant (t : ℝ≥0) : m.bind (T t) ≤ m := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (T t).aemeasurable]
  let f := B.indicator (fun _ : State => (1 : ℝ≥0∞))
  have h (a) : act t f a = T t a B := by simp [act,f,lintegral_indicator hB]
  have hs := symmetric (f:=fun _ => 1) measurable_const (g:=f) (measurable_const.indicator hB) t
  simp only [one_mul,h] at hs
  rw [hs, ← lintegral_indicator_one hB]
  apply lintegral_mono
  intro a
  exact (mul_le_mul_of_nonneg_left (show act t (fun _ => 1) a ≤ 1 by simpa [act] using mass_le_one t a) (zero_le : 0 ≤ f a)).trans_eq (mul_one _)

private theorem stationary_eval (s : ℝ≥0) : equilibrium.map (fun w : Path => w s) = mu := by
  have hrev : Measurable (revPath s) := ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (s-q)
  have h := congrArg (Measure.map (fun w : Path => w 0)) (reversal_stopped s)
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) hrev,Measure.map_map (ContinuousMap.measurable_eval 0)
    ((past_stop s).mono (past_le s) le_rfl)] at h
  have h0 : equilibrium.map (fun w : Path => w 0) = mu := by
    ext B hB
    rw [Measure.map_apply (ContinuousMap.measurable_eval 0) hB,Measure.bind_apply ((ContinuousMap.measurable_eval 0) hB) P.aemeasurable]
    rw [← lintegral_indicator_one hB]
    apply lintegral_congr
    intro ξ
    have hh : (P ξ).map (fun w : Path => w 0) = (P ξ).map (fun _ => ξ) := Measure.map_congr (GinConfKernel.P_normal ξ)
    rw [Measure.map_const, measure_univ,one_smul] at hh
    rw [← Measure.map_apply (ContinuousMap.measurable_eval 0) hB]
    exact (congrArg (fun ν : Measure Conf => ν B) hh).trans (Measure.dirac_apply' _ hB)
  have h1 : equilibrium.map (fun w : Path => w s) = equilibrium.map (fun w : Path => w 0) := by simpa [Function.comp_def,revPath,stop] using h
  exact h1.trans h0

theorem stationary_shift (q : ℝ≥0) : equilibrium.map (shift q) = equilibrium := by
  ext B hB
  rw [Measure.map_apply (measurable_shift q) hB,Measure.bind_apply ((measurable_shift q) hB) P.aemeasurable,
    Measure.bind_apply hB P.aemeasurable]
  have h := GinConfAssociation.P_shiftLaw q B hB
  refine (lintegral_congr_ae h).trans ?_
  have hm : Measurable (fun w : Path => P (w q) B) := (P.measurable_coe hB).comp (ContinuousMap.measurable_eval q)
  rw [← Measure.lintegral_bind P.aemeasurable hm.aemeasurable]
  exact (lintegral_map (P.measurable_coe hB) (ContinuousMap.measurable_eval q)).symm.trans
    (congrArg (fun ν : Measure Conf => ∫⁻ x, P x B ∂ν) (stationary_eval q))

/-- Lost local mass counts failures from each atom of the window. The anchor q may be
any nonnegative real time, and in particular any nonnegative rational time. -/
theorem lost_local_mass (q t : ℝ≥0) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫⁻ a : State, B.indicator (fun _ => 1 - T t a univ) a.2 ∂m) =
    ∫⁻ w : Path, (w q).toMeasure {z | z ∈ B ∧ «continue?» w q (q+t) z = none} ∂equilibrium := by
  classical
  let G (p : Path × ℂ) : ℝ≥0∞ := if p.2 ∈ B ∧ «continue?» p.1 0 t p.2 = none then 1 else 0
  have hset : MeasurableSet {p : Path × ℂ | p.2 ∈ B ∧ «continue?» p.1 0 t p.2 = none} :=
    (measurable_snd hB).inter (measurableSet_continue_none.preimage
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
  have hG : Measurable G := measurable_const.ite hset measurable_const
  have hmass (a : State) : 1 - T t a univ = ∫⁻ w, (if «continue?» w 0 t a.2 = none then 1 else 0 : ℝ≥0∞) ∂P a.1 := by
    have hf := measurableSet_continue_none.preimage (show Measurable (fun w : Path => ((w,0,t,a.2) : EndpointInput)) from by fun_prop)
    let F := {w : Path | «continue?» w 0 t a.2 = none}
    have hv (w : Path) : value (fun _ => 1) (w,0,t,a.2) = Fᶜ.indicator (fun _ => 1) w := by
      cases h : «continue?» w 0 t a.2 <;> simp [value_eq,F,h]
    have hm := act_eq (f:=fun _ => 1) measurable_const t a
    change MeasurableSet F at hf
    simp only [hv] at hm
    change act t (fun _ => 1) a = ∫⁻ w, Fᶜ.indicator 1 w ∂P a.1 at hm
    rw [lintegral_indicator_one hf.compl] at hm
    have hrow : T t a univ = P a.1 Fᶜ := by simpa [act] using hm
    rw [hrow,measure_compl hf (measure_ne_top _ _),measure_univ,ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    simpa [F, Set.indicator] using (lintegral_indicator_one (μ:=P a.1) hf).symm
  calc
    _ = ∫⁻ a : State, ∫⁻ w, G (w,a.2) ∂P a.1 ∂m := by
      apply lintegral_congr
      intro a
      by_cases ha : a.2 ∈ B <;> simp [G,ha,hmass]
    _ = ∫⁻ w, startCount G w ∂equilibrium := integrate_starts hG
    _ = ∫⁻ w, startCount G (shift q w) ∂equilibrium := by
      rw [← lintegral_map (measurable_startCount hG) (measurable_shift q),stationary_shift]
    _ = _ := by
      apply lintegral_congr
      intro w
      have he : MeasurableSet {z | z ∈ B ∧ «continue?» (shift q w) 0 t z = none} :=
        hset.preimage (measurable_prodMk_left (x:=shift q w))
      change (∫⁻ z, G (shift q w,z) ∂(shift q w 0).toMeasure) = _
      rw [show shift q w 0 = w q by simp [shift, DiffusionUniqueness.shift]]
      simpa [continue_shift,G,Set.indicator] using lintegral_indicator_one (μ:=(w q).toMeasure) he

/-- A single co-polar invariant configuration set suffices for every lag. Its occurrence
cylinder has full particle measure, even though that measure has infinite total mass. -/
theorem invariant_carrier : ∃ Y : Set Conf, Y ⊆ Ssi ∧
    DiffusionUniqueness.good GinForm.ginForm P Y ∧
    (∀ᵐ a : State ∂m, a.1 ∈ Y) ∧ ∀ a : State, a.1 ∈ Y → ∀ t : ℝ≥0,
      T t a (Prod.fst ⁻¹' Yᶜ) = 0 := by
  obtain ⟨Y,hYS,hY⟩ := GinConfKernel.P_canRefineGood Ssi isGδ_Ssi.measurableSet NonCollisionCap.cap_compl_Ssi
  have hfull : ∀ᵐ ξ ∂mu, ξ ∈ Y := mem_ae_iff.mpr (DiffusionUniqueness.measure_zero_of_polar _ hY.2.1)
  refine ⟨Y,hYS,hY,Measure.ae_compProd_of_ae_fst Campbell.confKernel hY.1 hfull,?_⟩
  intro a ha t
  let B : Set State := Prod.fst ⁻¹' Yᶜ
  have hB : MeasurableSet B := measurable_fst hY.1.compl
  have h := act_eq (f:=B.indicator (fun _ => 1)) (measurable_const.indicator hB) t a
  change (∫⁻ b, B.indicator 1 b ∂_) = _ at h
  rw [lintegral_indicator_one hB] at h
  refine h.trans (lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [hY.2.2 a.1 ha] with w hw
  have hi : w t ∈ Y := hw.2 t
  rw [value_eq]
  cases «continue?» w 0 t a.2 <;> simp [B,hi]

theorem T_zero_of_atom {a : State} (ha : a.1.toMeasure {a.2} = 1) : T 0 a = Measure.dirac a := by
  ext B hB
  have h := act_eq (f:=B.indicator (fun _ => 1)) (measurable_const.indicator hB) 0 a
  change (∫⁻ b, B.indicator 1 b ∂_) = _ at h
  rw [lintegral_indicator_one hB] at h
  rw [h,Measure.dirac_apply' _ hB]
  refine (lintegral_congr_ae (g:=fun _ => B.indicator 1 a) ?_).trans (by simp)
  filter_upwards [GinConfKernel.P_normal a.1] with w hw
  change w 0 = a.1 at hw
  have hco := continue_self_eq_some_iff.mpr (And.intro (hw ▸ ha) (rfl : a.2 = a.2))
  simp [value_eq,hco,hw]; rfl

/-- The carrier of ordinary single occurrences, expressed inside the ambient product. -/
def incidence : Set State := {a | a.1.toMeasure {a.2} = 1}

theorem measurableSet_incidence : MeasurableSet incidence := by
  let e (a : State) : EndpointInput := (ContinuousMap.const _ a.1,0,0,a.2)
  have he : Measurable e := by unfold e; fun_prop
  convert measurableSet_continue_none.compl.preimage he using 1
  ext a
  simp only [mem_ofPred_eq,mem_preimage,mem_compl_iff,e]
  cases hh : «continue?» (ContinuousMap.const ℝ≥0 a.1) 0 0 a.2 with
  | none => simp; intro h
            have he : «continue?» (ContinuousMap.const ℝ≥0 a.1) 0 0 a.2 = some a.2 := continue_self_eq_some_iff.mpr ⟨h,rfl⟩
            rw [hh] at he
            contradiction
  | some y => simp; exact (continue_self_eq_some_iff.mp hh).1

theorem ae_incidence : ∀ᵐ a ∂m, a ∈ incidence := by
  apply Measure.ae_compProd_of_ae_ae measurableSet_incidence
  filter_upwards [GinibreLimit.Simple.ginibre_simple] with ξ hξ
  filter_upwards [show ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} from mem_ae_iff.mpr (Campbell.measure_compl_atoms ξ)] with z hz
  rw [← Campbell.mult_cast] at hz ⊢
  have : 0 < Campbell.mult ξ z := by exact_mod_cast hz
  have := hξ z
  exact_mod_cast (by omega : Campbell.mult ξ z = 1)

theorem T_concentrated (t : ℝ≥0) (a : State) : T t a incidenceᶜ = 0 := by
  let B := incidenceᶜ
  have hB := measurableSet_incidence.compl
  have h := act_eq (f:=B.indicator (fun _ => 1)) (measurable_const.indicator hB) t a
  change (∫⁻ b, B.indicator 1 b ∂_) = _ at h
  rw [lintegral_indicator_one hB] at h
  refine h.trans (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => ?_))
  change value (B.indicator (fun _ => 1)) (w,0,t,a.2) = 0
  rw [value_eq]
  cases he : «continue?» w 0 t a.2 with
  | none => rfl
  | some y => simp [B,incidence,branch_atom he]

theorem ae_T_zero : ∀ᵐ a ∂m, T 0 a = Measure.dirac a := ae_incidence.mono fun _ h => T_zero_of_atom h

abbrev L2 := Lp ℝ 2 m

/-- Cauchy--Schwarz within a subprobability row. -/
theorem act_sq_le {f : State → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) (a : State) :
    (act t f a)^2 ≤ act t (fun b => f b ^ 2) a := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (T t a)
    (Real.holderConjugate_iff.mpr (by norm_num : (1:ℝ) < 2 ∧ 2⁻¹ + 2⁻¹ = (1:ℝ)))
    hf.aemeasurable (g:=fun _ => 1) measurable_const.aemeasurable
  have hm : (T t a univ) ^ (1 / (2:ℝ)) ≤ 1 :=
    (ENNReal.rpow_le_rpow (mass_le_one t a) (by norm_num : 0 ≤ 1 / (2:ℝ))).trans_eq (by simp)
  have hb : act t f a ≤ (act t (fun b => f b^2) a) ^ (1 / (2:ℝ)) := by
    refine le_trans ?_ (mul_le_of_le_one_right (zero_le : 0 ≤ (act t (fun b => f b^2) a) ^ (1 / (2:ℝ))) hm)
    simpa [act,ENNReal.rpow_two] using hh
  refine (pow_le_pow_left' hb 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem square_contraction {f : State → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    (∫⁻ a, (act t f a)^2 ∂m) ≤ ∫⁻ b, f b ^ 2 ∂m := by
  refine (lintegral_mono (act_sq_le hf t)).trans ?_
  rw [show (∫⁻ a, act t (fun b => f b^2) a ∂m) = ∫⁻ b, f b^2 ∂m.bind (T t) from
    (Measure.lintegral_bind (T t).aemeasurable (hf.pow_const 2).aemeasurable).symm]
  exact lintegral_mono' (subinvariant t) le_rfl

private theorem row_integrable (t : ℝ≥0) (f : L2) : ∀ᵐ a ∂m, Integrable f (T t a) := by
  have hf := Lp.memLp f
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hr := Measure.ae_integrable_of_integrable_comp (κ:=T t) (μ:=m) (hi.mono_measure (subinvariant t))
  exact hr.mono fun a ha => ((memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable f).aestronglyMeasurable (μ:=T t a))).mpr ha).integrable (by norm_num)

private def rowReal (t : ℝ≥0) (f : L2) (a : State) : ℝ := ∫ b, f b ∂T t a

private theorem row_norm (t : ℝ≥0) (f : L2) : eLpNorm (rowReal t f) 2 m ≤ eLpNorm f 2 m := by
  have hm : Measurable (rowReal t f) := ClosedForm.measurable_act _ (Lp.stronglyMeasurable f).measurable
  have hh : (∫⁻ a, ‖rowReal t f a‖ₑ^2 ∂m) ≤ ∫⁻ b, ‖f b‖ₑ^2 ∂m := by
    apply le_trans _ (square_contraction (Lp.stronglyMeasurable f).measurable.enorm t)
    exact lintegral_mono fun a => pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.stronglyMeasurable f).aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simpa [ENNReal.rpow_two] using hh

private theorem row_mem (t : ℝ≥0) (f : L2) : MemLp (rowReal t f) 2 m :=
  (row_norm t f).trans_lt (Lp.memLp f)

private theorem row_ae {f g : State → ℝ} (h : f =ᵐ[m] g) (t : ℝ≥0) :
    ∀ᵐ a ∂m, f =ᵐ[T t a] g := Measure.ae_ae_of_ae_comp (κ:=T t) (μ:=m) (ae_mono (subinvariant t) h)

private def linearT (t : ℝ≥0) : L2 →ₗ[ℝ] L2 where
  toFun f := (row_mem t f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(row_mem t (f+g)).coeFn_toLp,Lp.coeFn_add ((row_mem t f).toLp _) ((row_mem t g).toLp _),
      (row_mem t f).coeFn_toLp,(row_mem t g).coeFn_toLp,row_ae (Lp.coeFn_add f g) t,
      row_integrable t f,row_integrable t g] with a h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁,h₂,Pi.add_apply,h₃,h₄,rowReal]
    exact (integral_congr_ae h₅).trans (integral_add h₆ h₇)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(row_mem t (c • f)).coeFn_toLp,Lp.coeFn_smul c ((row_mem t f).toLp _),
      (row_mem t f).coeFn_toLp,row_ae (Lp.coeFn_smul c f) t] with a h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,rowReal]
    exact (integral_congr_ae h₄).trans (integral_smul c _)

private theorem linearT_norm (t : ℝ≥0) (f : L2) : ‖linearT t f‖ ≤ ‖f‖ := by
  change ‖(row_mem t f).toLp _‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (row_norm t f)

/-- The real Hilbert-space transition on the particle intensity measure. -/
def operator (t : ℝ≥0) : L2 →L[ℝ] L2 :=
  (linearT t).mkContinuous 1 fun f => by simpa using linearT_norm t f

theorem operator_apply (t : ℝ≥0) (f : L2) :
    ⇑(operator t f) =ᵐ[m] fun a => ∫ b, f b ∂T t a := (row_mem t f).coeFn_toLp

theorem operator_norm_le (t : ℝ≥0) : ‖operator t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by rw [one_mul]; exact linearT_norm t f)

theorem operator_zero : operator 0 = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [operator_apply 0 f,ae_T_zero] with a ha hb
  simp [ha,hb]

theorem operator_add (s t : ℝ≥0) : operator (s+t) = (operator s).comp (operator t) := by
  ext1 f
  apply Lp.ext
  filter_upwards [operator_apply (s+t) f,operator_apply s (operator t f),
    row_ae (operator_apply t f) s,row_integrable (s+t) f] with a ha hb hc hd
  change operator (s+t) f a = operator s (operator t f) a
  rw [ha,hb,integral_congr_ae hc]
  rw [T_add] at hd ⊢
  exact Kernel.integral_comp hd

open scoped RealInnerProductSpace

private theorem row_nonnegative {f : L2} (hf : 0 ≤ᵐ[m] (⇑f)) (t : ℝ≥0) :
    ∀ᵐ a ∂m, 0 ≤ᵐ[T t a] (⇑f) :=
  Measure.ae_ae_of_ae_comp (κ:=T t) (μ:=m) (ae_mono (subinvariant t) hf)

theorem operator_nonnegative {f : L2} (hf : 0 ≤ᵐ[m] (⇑f)) (t : ℝ≥0) :
    0 ≤ᵐ[m] ⇑(operator t f) := by
  filter_upwards [row_nonnegative hf t,operator_apply t f] with a ha he
  exact he ▸ integral_nonneg_of_ae ha

theorem operator_submarkov (t : ℝ≥0) {f : L2} (hf : 0 ≤ᵐ[m] ⇑f) (hf₁ : ⇑f ≤ᵐ[m] 1) :
    0 ≤ᵐ[m] ⇑(operator t f) ∧ ⇑(operator t f) ≤ᵐ[m] 1 := by
  refine ⟨operator_nonnegative hf t,?_⟩
  have hrows := Measure.ae_ae_of_ae_comp (κ:=T t) (μ:=m) (ae_mono (subinvariant t) hf₁)
  filter_upwards [operator_apply t f,row_integrable t f,hrows] with a ha hi hle
  change operator t f a ≤ 1
  rw [ha]
  refine (integral_mono_ae hi (integrable_const (1:ℝ)) hle).trans ?_
  simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (mass_le_one t a)

theorem operator_subdivide (t : ℝ≥0) (n : ℕ) : operator (n • t) = operator t ^ n := by
  induction n with
  | zero => simp [operator_zero]
  | succ n ih => rw [succ_nsmul,operator_add,ih,pow_succ]; rfl

private theorem inner_positive_pair {f g : L2} (hf : 0 ≤ᵐ[m] (⇑f)) (hg : 0 ≤ᵐ[m] (⇑g)) (t : ℝ≥0) :
    ⟪f,operator t g⟫ = (∫⁻ a, ENNReal.ofReal (f a) * act t (fun b => ENNReal.ofReal (g b)) a ∂m).toReal := by
  rw [MeasureTheory.L2.inner_def]
  have hi : (fun a => (f a) * (operator t g a)) =ᵐ[m] (fun a => ⟪f a,operator t g a⟫) :=
    .of_forall fun a => by simp [mul_comm]
  rw [← integral_congr_ae hi]
  have hn : 0 ≤ᵐ[m] (fun a => f a * operator t g a) := by
    filter_upwards [hf,operator_nonnegative hg t] with a h₁ h₂ using mul_nonneg h₁ h₂
  rw [integral_eq_lintegral_of_nonneg_ae hn ((Lp.stronglyMeasurable f).mul
    (Lp.stronglyMeasurable (operator t g))).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hf,operator_apply t g,row_integrable t g,row_nonnegative hg t] with a h₁ h₂ h₃ h₄
  rw [ENNReal.ofReal_mul h₁,h₂,ofReal_integral_eq_lintegral_ofReal h₃ h₄]
  rfl

private theorem positive_sym {f g : L2} (hf : 0 ≤ᵐ[m] (⇑f)) (hg : 0 ≤ᵐ[m] (⇑g)) (t : ℝ≥0) :
    ⟪operator t f,g⟫ = ⟪f,operator t g⟫ := by
  rw [real_inner_comm (y:=operator t f),inner_positive_pair hg hf,inner_positive_pair hf hg]
  exact congrArg ENNReal.toReal (symmetric (ENNReal.measurable_ofReal.comp (Lp.stronglyMeasurable g).measurable)
    (ENNReal.measurable_ofReal.comp (Lp.stronglyMeasurable f).measurable) t)

private theorem split_signed (f : L2) : Lp.posPart f - Lp.negPart f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.negPart f),Lp.coeFn_posPart f,
    Lp.coeFn_negPart_eq_max f] with a h₁ h₂ h₃
  simp only [h₁,Pi.sub_apply,h₂,h₃]
  rcases le_total 0 (f a) with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

theorem operator_symmetric (t : ℝ≥0) : (operator t).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪operator t f,g⟫ = ⟪f,operator t g⟫
  have hp (u : L2) : 0 ≤ᵐ[m] ⇑(Lp.posPart u) :=
    (Lp.coeFn_posPart u).mono fun a h => h ▸ le_max_right _ _
  have hn (u : L2) : 0 ≤ᵐ[m] ⇑(Lp.negPart u) :=
    (Lp.coeFn_negPart_eq_max u).mono fun a h => h ▸ le_max_right _ _
  conv_lhs => rw [← split_signed f, ← split_signed g]
  conv_rhs => rw [← split_signed f, ← split_signed g]
  simp only [map_sub, inner_sub_left, inner_sub_right, positive_sym (hp f) (hp g) t,
    positive_sym (hp f) (hn g) t,positive_sym (hn f) (hp g) t,positive_sym (hn f) (hn g) t]

theorem operator_positive (t : ℝ≥0) (f : L2) : 0 ≤ ⟪f,operator t f⟫ := by
  have ht := operator_add (t/2) (t/2)
  rw [add_halves] at ht
  rw [ht,ContinuousLinearMap.comp_apply]
  have h : ⟪operator (t/2) f,operator (t/2) f⟫ = ⟪f,operator (t/2) (operator (t/2) f)⟫ :=
    operator_symmetric (t/2) f (operator (t/2) f)
  rw [←h]
  exact real_inner_self_nonneg

end Ginibre.Dyn.OccurrenceSemigroup
