import Ginibre.Dyn.AtomBranches
import Ginibre.Dyn.UnmarkedDiffusion
import Ginibre.Dyn.IncidenceBranches

/-! The deterministic lift of simple infinite configuration paths with complete atom tracks. -/

noncomputable section

namespace Ginibre.Dyn.PathLift

open MeasureTheory ProbabilityTheory Set Ginibre.ConfSpace
open Ginibre.Dyn.AtomBranches
open scoped NNReal ENNReal

abbrev W := ↥WNE
abbrev Labels := C(ℝ≥0, ℕ → ℂ)
abbrev Init := ↥Ssi → ℕ → ℂ
def initial (w : W) : ↥Ssi := ⟨w.val 0, w.property.1 0⟩

/-- Initial enumeration and exact recovery at every time. -/
def Lawful (l : Init) (F : W → Labels) : Prop :=
  (∀ w, F w 0 = l (initial w)) ∧
  ∀ w t, Measure.sum (fun i : ℕ => Measure.dirac (F w t i)) = (w.val t).toMeasure

/-- The coordinate follows the unique continuation of its initial occurrence. -/
def Carried (l : Init) (F : W → Labels) : Prop :=
  ∀ w i t, «continue?» w.val 0 t (l (initial w) i) = some (F w t i)

/-- The frozen deterministic dB6 contract. -/
def node : Prop :=
  ∀ (l : Init), Labeling.IsInitialLabel l → ∃! F : W → Labels, Measurable F ∧ Lawful l F

def pack : (ℕ → AtomPath) ≃ Labels := ContinuousMap.piEquiv ℝ≥0 (fun _ : ℕ => ℂ)
theorem measurable_pack : Measurable pack := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
theorem measurable_unpack : Measurable pack.symm := by
  apply measurable_pi_iff.mpr
  intro i
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)

theorem measurable_of_carried {l : Init} {F : W → Labels}
    (hl : Measurable l) (hc : Carried l F) : Measurable F := by
  have h0 : Measurable initial :=
    ((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe).subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro i
  let inp (w : W) : EndpointInput := (w.val,0,t,l (initial w) i)
  have hi : Measurable inp := measurable_subtype_coe.prodMk (measurable_const.prodMk
    (measurable_const.prodMk ((measurable_pi_apply i).comp (hl.comp h0))))
  let read : ℂ ⊕ Unit → ℂ := Sum.elim id (fun _ => 0)
  have hr : Measurable read := measurable_id.sumElim measurable_const
  have he : (fun w : W => F w t i) = fun w => read (endpoint (inp w)) := by
    funext w
    simp [inp,endpoint,hc w i t,read]
  rw [he]
  exact hr.comp (measurable_endpoint.comp hi)

theorem carried_of_lawful {l : Init} {F : W → Labels} (h : Lawful l F) : Carried l F := by
  intro w i t
  let a : AtomPath := pack.symm (F w) i
  have hmass (q : ℝ≥0) : (w.val q).toMeasure {a q} = 1 := by
    have hd : Measure.dirac (a q) ≤ (w.val q).toMeasure := by
      rw [← h.2 w q]
      exact Measure.le_sum (fun j : ℕ => Measure.dirac (F w q j)) i
    have hlo : 1 ≤ (w.val q).toMeasure {a q} := by simpa using hd ({a q} : Set ℂ)
    have hup := (w.property.1 q).1 (a q)
    exact le_antisymm (by rw [← Campbell.mult_cast]; exact_mod_cast hup) hlo
  have hi : a 0 = l (initial w) i := congrFun (h.1 w) i
  exact continue_eq_some_iff.mpr (exists_isTrace a hi (w:=w.val) (s:=0) (t:=t)
    (fun q _ => hmass q))

theorem unique_of_lawful {l : Init} {F G : W → Labels}
    (hf : Lawful l F) (hg : Lawful l G) : F = G := by
  funext w
  ext t i
  exact Option.some.inj ((carried_of_lawful hf w i t).symm.trans (carried_of_lawful hg w i t))

open Ginibre.Dyn.IncidenceBranches

/-- The WNE carrier is exactly the all-time simple-infinite paths on which
every maximal atom branch has the entire time domain ([Van] (1.11), [OT] (2.9)). -/
theorem mem_WNE_iff_allComplete (w : Path) : w ∈ WNE ↔ AllComplete w := by
  refine ⟨allComplete_of_WNE w, fun h => mem_WNE_iff_survival.mpr ?_⟩
  have live (s t : ℝ≥0) (z : ℂ) (hz : 0 < (w s).toMeasure {z}) :
      «continue?» w s t z ≠ none := by
    have hm : 1 ≤ (w s).toMeasure {z} := by
      rw [← Campbell.mult_cast] at hz ⊢
      exact_mod_cast (show 0 < Campbell.mult (w s) z by exact_mod_cast hz)
    let hs : AllSimple w := fun r => (h.1 r).1
    have hI := h.2 _ (maximalBranch_maximal w hs s z hm)
    exact (show t ∈ (maximalBranch w hs s z hm).I from hI ▸ mem_univ t)
  exact ⟨h.1, fun z hz n => live 0 n z hz, fun t z hz => live t 0 z hz⟩

theorem maximal_agreement {l : Init} {F : W → Labels} (hF : Lawful l F) (w : W) (i : ℕ)
    (hz : 1 ≤ (w.val 0).toMeasure {l (initial w) i}) :
    let b := maximalBranch w.val (fun t => (w.property.1 t).1) 0 (l (initial w) i) hz
    b.I = univ ∧ ∀ t : b.I, F w t.val i = b.pos t := by
  dsimp only
  constructor
  · exact (allComplete_of_WNE w.val w.property).2 _ (maximalBranch_maximal w.val _ 0 _ hz)
  · intro t
    exact Option.some.inj ((carried_of_lawful hF w i t.val).symm.trans
      (maximalBranch_continue_eq _ _ _ _ hz t))

theorem label_present {l : Init} (hl : Labeling.IsInitialLabel l) (w : W) (i : ℕ) :
    1 ≤ (w.val 0).toMeasure {l (initial w) i} := by
  let ξ := initial w
  have h : Measure.dirac (l ξ i) ≤ ξ.val.toMeasure :=
    (Measure.le_sum (fun j : ℕ => Measure.dirac (l ξ j)) i).trans_eq (hl.2 ξ).2
  simpa [ξ,initial] using h ({l ξ i} : Set ℂ)

/-- Positions of the prescribed labels enumerate exactly the atoms. -/
theorem range_initialLabel {l : Init} (hl : Labeling.IsInitialLabel l) (ξ : ↥Ssi) :
    range (l ξ) = {z | 0 < ξ.val.toMeasure {z}} := by
  classical
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have hd := (Measure.le_sum (fun j : ℕ => Measure.dirac (l ξ j)) i).trans_eq (hl.2 ξ).2
    exact zero_lt_one.trans_le (by simpa using hd ({l ξ i} : Set ℂ))
  · intro hz
    by_contra h
    have hn (i : ℕ) : l ξ i ∉ ({z} : Set ℂ) := fun hi => h ⟨i, hi⟩
    change 0 < ξ.val.toMeasure {z} at hz
    rw [← (hl.2 ξ).2, Measure.sum_apply _ (measurableSet_singleton z)] at hz
    simp [Measure.dirac_apply' _ (measurableSet_singleton z), indicator_of_notMem, hn] at hz

/-- Reindex the occurrence measure by an injective enumeration of its atoms. -/
theorem sum_dirac_of_enumeration {ξ : Conf} (hξ : ξ ∈ Ssi) {e : ℕ → ℂ}
    (hinj : Function.Injective e) (hrange : range e = {z | 0 < ξ.toMeasure {z}}) :
    Measure.sum (fun i => Measure.dirac (e i)) = ξ.toMeasure := by
  classical
  let occ (i : ℕ) : Campbell.Occ ξ :=
    ⟨e i, ⟨0, by
      have h : e i ∈ range e := ⟨i, rfl⟩
      rw [hrange] at h
      change 0 < ξ.toMeasure {e i} at h
      rw [← Campbell.mult_cast] at h
      exact_mod_cast h⟩⟩
  have bij : Function.Bijective occ := by
    refine ⟨fun i j h => hinj (congrArg Sigma.fst h), ?_⟩
    rintro ⟨z, k⟩
    have hmass : 0 < ξ.toMeasure {z} := by
      rw [← Campbell.mult_cast]
      exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
    obtain ⟨i, rfl⟩ := hrange.symm ▸ (show z ∈ {u | 0 < ξ.toMeasure {u}} from hmass)
    have hk : k.val = 0 := by have := hξ.1 (e i); have := k.isLt; omega
    exact ⟨i, Sigma.ext rfl (heq_of_eq (Fin.ext hk.symm))⟩
  rw [Campbell.toMeasure_eq_sum]
  refine Measure.ext fun B hB => ?_
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  exact (Equiv.ofBijective occ bij).tsum_eq (fun o : Campbell.Occ ξ => Measure.dirac o.1 B)

/-- A branch seeded at time zero is defined at every time on WNE. -/
theorem branch_domain (w : W) (x : ℂ) (hx : 1 ≤ (w.val 0).toMeasure {x}) :
    (maximalBranch w.val (fun t => (w.property.1 t).1) 0 x hx).I = univ :=
  (allComplete_of_WNE w.val w.property).2 _ (maximalBranch_maximal w.val _ 0 x hx)

/-- Continuous track of the single initial occurrence, read from its maximal branch. -/
def track (w : W) (x : ℂ) (hx : 1 ≤ (w.val 0).toMeasure {x}) : AtomPath :=
  let b := maximalBranch w.val (fun t => (w.property.1 t).1) 0 x hx
  let live (t : ℝ≥0) : t ∈ b.I := branch_domain w x hx ▸ mem_univ t
  ⟨fun t => b.pos ⟨t, live t⟩, b.continuous_pos.comp (continuous_id.subtype_mk live)⟩

theorem track_continue (w : W) (x : ℂ) (hx : 1 ≤ (w.val 0).toMeasure {x}) (t : ℝ≥0) :
    «continue?» w.val 0 t x = some (track w x hx t) :=
  maximalBranch_continue_eq w.val _ 0 x hx ⟨t, branch_domain w x hx ▸ mem_univ t⟩

theorem track_initial (w : W) (x : ℂ) (hx : 1 ≤ (w.val 0).toMeasure {x}) :
    track w x hx 0 = x := (continue_self_eq_some_iff.mp (track_continue w x hx 0)).2.symm

theorem track_maximal (w : W) (x : ℂ) (hx : 1 ≤ (w.val 0).toMeasure {x}) :
    let b := maximalBranch w.val (fun t => (w.property.1 t).1) 0 x hx
    ∀ t : b.I, track w x hx t.val = b.pos t := fun _ => rfl

/-- Lift for any prescribed measurable initial enumeration. -/
def lift (l : Init) (hl : Labeling.IsInitialLabel l) (w : W) : Labels :=
  pack (fun i => track w (l (initial w) i) (label_present hl w i))

theorem lift_carried (l : Init) (hl : Labeling.IsInitialLabel l) : Carried l (lift l hl) :=
  fun w i t => track_continue w (l (initial w) i) _ t

theorem lift_lawful (l : Init) (hl : Labeling.IsInitialLabel l) : Lawful l (lift l hl) := by
  refine ⟨fun w => funext fun i => track_initial w _ _, ?_⟩
  intro w t
  have carried := lift_carried l hl w
  apply sum_dirac_of_enumeration (w.property.1 t)
  · intro i j hij
    have hi := continue_swap.mp (carried i t)
    have hj := continue_swap.mp (carried j t)
    rw [hij] at hi
    exact (hl.2 (initial w)).1 (Option.some.inj (hi.symm.trans hj))
  · ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨a, ha, he⟩ := continue_eq_some_iff.mp (carried i t)
      change 0 < (w.val t).toMeasure {(lift l hl w) t i}
      rw [← he, ha.2.2 t right_mem_uIcc]
      exact zero_lt_one
    · intro hz
      have live := (mem_WNE_iff_survival.mp w.property).2.2 t z hz
      obtain ⟨x, hback⟩ := Option.ne_none_iff_exists'.mp live
      obtain ⟨a, ha, he⟩ := continue_eq_some_iff.mp hback
      have hmass : 0 < (w.val 0).toMeasure {x} := by
        rw [← he, ha.2.2 0 right_mem_uIcc]
        exact zero_lt_one
      have hx : x ∈ range (l (initial w)) := range_initialLabel hl (initial w) ▸ hmass
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, Option.some.inj ((carried i t).symm.trans (continue_swap.mp hback))⟩

theorem measurable_lift (l : Init) (hl : Labeling.IsInitialLabel l) : Measurable (lift l hl) :=
  measurable_of_carried hl.1 (lift_carried l hl)

theorem ginInf_pathLift : node := fun l hl =>
  ⟨lift l hl, ⟨measurable_lift l hl, lift_lawful l hl⟩,
    fun _ h => unique_of_lawful h.2 (lift_lawful l hl)⟩

theorem isInitialLabel_labelAt :
    Labeling.IsInitialLabel (fun ξ n => Labeling.labelAt n ξ.val) :=
  ⟨measurable_pi_iff.2 fun n => (Labeling.measurable_labelAt n).comp measurable_subtype_coe,
    fun ξ => ⟨Labeling.labelAt_injective ξ.property, Labeling.sum_labelAt_dirac_eq ξ.property⟩⟩

/-- The shared lift uses dC4's concrete radial enumeration. -/
def lpath : W → Labels := lift _ isInitialLabel_labelAt

theorem measurable_lpath : Measurable lpath := measurable_lift _ isInitialLabel_labelAt

theorem lpath_initial (w : W) : lpath w 0 = fun i => Labeling.labelAt i (w.val 0) :=
  (lift_lawful _ isInitialLabel_labelAt).1 w

theorem lpath_unlabel (w : W) (t : ℝ≥0) :
    Measure.sum (fun i : ℕ => Measure.dirac (lpath w t i)) = (w.val t).toMeasure :=
  (lift_lawful _ isInitialLabel_labelAt).2 w t

theorem lpath_carried (w : W) (i : ℕ) (t : ℝ≥0) :
    «continue?» w.val 0 t (Labeling.labelAt i (w.val 0)) = some (lpath w t i) :=
  lift_carried _ isInitialLabel_labelAt w i t

theorem lpath_maximal (w : W) (i : ℕ) :
    let b := maximalBranch w.val (fun t => (w.property.1 t).1) 0
      (Labeling.labelAt i (w.val 0)) (label_present isInitialLabel_labelAt w i)
    b.I = univ ∧ ∀ t : b.I, lpath w t.val i = b.pos t :=
  maximal_agreement (lift_lawful _ isInitialLabel_labelAt) w i (label_present isInitialLabel_labelAt w i)

/-- Extend a lift by the zero path outside the Borel carrier. -/
def extend (F : W → Labels) (w : Path) : Labels := by
  classical
  exact if hw : w ∈ WNE then F ⟨w, hw⟩ else ContinuousMap.const _ (fun _ => 0)

theorem measurable_extend {F : W → Labels} (hF : Measurable F) : Measurable (extend F) := by
  classical
  exact hF.dite (g := fun _ => ContinuousMap.const _ (fun _ => 0)) measurable_const measurableSet_WNE

@[simp] theorem extend_coe (F : W → Labels) (w : W) : extend F w.val = F w := by
  simp [extend, w.property]

/-- Pushforward of the pinned configuration diffusion to whole labeled paths. -/
def labeledKernel : Kernel Conf Labels := GinConfKernel.P.map (extend lpath)

instance labeledKernel_isMarkovKernel : IsMarkovKernel labeledKernel :=
  Kernel.IsMarkovKernel.map _ (measurable_extend measurable_lpath)

theorem labeledKernel_row_eq (ξ : Conf) (hξ : GinConfKernel.P ξ WNE = 1)
    {g : Path → Labels} (hg : Measurable g) (hres : ∀ w : W, g w.val = lpath w) :
    labeledKernel ξ = GinConfKernel.P.map g ξ := by
  rw [labeledKernel, Kernel.map_apply _ (measurable_extend measurable_lpath), Kernel.map_apply _ hg]
  apply Measure.map_congr
  filter_upwards [(measure_WNE_eq_one_iff_ae _).mp hξ] with w hw
  exact (extend_coe lpath ⟨w, hw⟩).trans (hres ⟨w, hw⟩).symm

/-- Conditional use of dB4: a common conull set of starts works for every Borel extension. -/
theorem ae_labeledKernel_row_eq_of_frozen_B4
    (hB4 : GinForm.ginForm.cap Ssiᶜ = 0 ∧ (UnmarkedCore.mu.bind GinConfKernel.P) WNE = 1) :
    ∀ᵐ ξ ∂UnmarkedCore.mu, GinConfKernel.P ξ WNE = 1 ∧
      ∀ g : Path → Labels, Measurable g → (∀ w : W, g w.val = lpath w) →
        labeledKernel ξ = GinConfKernel.P.map g ξ := by
  have h := Measure.ae_ae_of_ae_bind GinConfKernel.P.measurable.aemeasurable
    ((measure_WNE_eq_one_iff_ae _).mp hB4.2)
  filter_upwards [h] with ξ hξ
  have hm := (measure_WNE_eq_one_iff_ae _).mpr hξ
  exact ⟨hm, fun _ hg he => labeledKernel_row_eq ξ hm hg he⟩

end Ginibre.Dyn.PathLift
