import Ginibre.Dirichlet.FormSemigroup
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The one-capacity of a closed form

All infima use extended nonnegative reals. The constraint for an open window
uses equivalence classes of functions and the cost uses the form-space norm.
-/

noncomputable section
namespace Ginibre.Dirichlet.ClosedForm
open Filter MeasureTheory Set
open scoped Topology ENNReal RealInnerProductSpace

variable {X D : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (Lp ℝ 2 μ) D)

/-- The majorization constraint, expressed without choosing an everywhere-defined version. -/
def admissible (s : Set X) : Set D := {u | ∀ᵐ x ∂μ, x ∈ s → 1 ≤ F.incl u x}

/-- Variational cost of a window, used on open windows in the outer capacity. -/
def capOpen (s : Set X) : ℝ≥0∞ := ⨅ u : F.admissible s, ENNReal.ofReal (‖(u:D)‖ ^ 2)

theorem admissible_anti {s t : Set X} (hst : s ⊆ t) : F.admissible t ⊆ F.admissible s :=
  by
    intro u hu
    change ∀ᵐ x ∂μ, x ∈ t → _ at hu
    exact hu.mono fun _ hx hs => hx (hst hs)

theorem capOpen_le {s : Set X} {u : D} (hu : u ∈ F.admissible s) :
    F.capOpen s ≤ ENNReal.ofReal (‖u‖ ^ 2) := iInf_le (fun w : F.admissible s => ENNReal.ofReal (‖(w:D)‖^2)) ⟨u,hu⟩

theorem capOpen_mono : Monotone F.capOpen := fun _ _ h => le_iInf fun u =>
  F.capOpen_le (F.admissible_anti h u.property)

theorem capOpen_congr {s t : Set X} (h : s =ᵐ[μ] t) : F.capOpen s = F.capOpen t := by
  have he : F.admissible s = F.admissible t := by
    ext u
    change (∀ᵐ x ∂μ, x ∈ s → _) ↔ (∀ᵐ x ∂μ, x ∈ t → _)
    apply eventually_congr
    filter_upwards [h] with x hx
    rw [show (x ∈ s) = (x ∈ t) from hx]
  exact congrArg (fun A : Set D => ⨅ u : A, ENNReal.ofReal (‖(u:D)‖^2)) he

@[simp] theorem capOpen_empty : F.capOpen ∅ = 0 := by
  apply le_antisymm _ bot_le
  simpa using F.capOpen_le (u := 0) (s := ∅) (by simp [admissible])

theorem isClosed_admissible (s : Set X) : IsClosed (F.admissible s) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ((F.incl.continuous.tendsto v).comp hv)).exists_seq_tendsto_ae
  have hm : ∀ᵐ x ∂μ, ∀ n, x ∈ s → 1 ≤ F.incl (u n) x := ae_all_iff.mpr hu
  filter_upwards [hm,hk] with x hx hlim hs
  exact ge_of_tendsto' hlim fun n => hx (k n) hs

theorem convex_admissible (s : Set X) : Convex ℝ (F.admissible s) := by
  intro u hu v hv a b ha hb hab
  simp only [admissible,Set.mem_ofPred_eq,map_add,map_smul]
  filter_upwards [hu,hv,Lp.coeFn_add (a • F.incl u) (b • F.incl v),
    Lp.coeFn_smul a (F.incl u), Lp.coeFn_smul b (F.incl v)] with x hx hy h h₁ h₂ hs
  simp only [h,Pi.add_apply,h₁,h₂,Pi.smul_apply,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hx hs) ha,mul_le_mul_of_nonneg_left (hy hs) hb]

theorem capOpen_attained {s : Set X} (hs : F.capOpen s ≠ ⊤) :
    ∃ u ∈ F.admissible s, F.capOpen s = ENNReal.ofReal (‖u‖^2) := by
  have ne : (F.admissible s).Nonempty := by
    by_contra! h
    simp [capOpen,h] at hs
  obtain ⟨u,hu,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne
    (F.isClosed_admissible s).isComplete (F.convex_admissible s) 0
  simp only [zero_sub,norm_neg] at hmin
  refine ⟨u,hu, le_antisymm (F.capOpen_le hu) (le_iInf fun v => ?_)⟩
  apply ENNReal.ofReal_le_ofReal
  have hv := ciInf_le (f := fun w : F.admissible s => ‖(w:D)‖)
    ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ v
  rw [← hmin] at hv
  gcongr

variable [TopologicalSpace X]

/-- Outer one-capacity on all subsets. -/
def cap (s : Set X) : ℝ≥0∞ := ⨅ O : {O : Set X // IsOpen O ∧ s ⊆ O}, F.capOpen O

theorem cap_le_capOpen {s O : Set X} (hO : IsOpen O) (hs : s ⊆ O) :
    F.cap s ≤ F.capOpen O := iInf_le (fun U : {U : Set X // IsOpen U ∧ s ⊆ U} => F.capOpen U) ⟨O,hO,hs⟩

theorem cap_mono : Monotone F.cap := fun _ _ h => le_iInf fun O =>
  F.cap_le_capOpen O.property.1 (h.trans O.property.2)

theorem cap_eq_capOpen {O : Set X} (hO : IsOpen O) : F.cap O = F.capOpen O :=
  le_antisymm (F.cap_le_capOpen hO Subset.rfl) (le_iInf fun U => F.capOpen_mono U.property.2)

@[simp] theorem cap_empty : F.cap ∅ = 0 := (F.cap_eq_capOpen isOpen_empty).trans F.capOpen_empty

/-- Restricted-measure presentation of the capacity, with the value and energy
terms written separately. This is suitable for comparison with concrete forms. -/
theorem cap_eq_restricted_iInf [OpensMeasurableSpace X] (s : Set X) :
    F.cap s = ⨅ (O : Set X) (_ : IsOpen O) (_ : s ⊆ O) (u : D)
      (_ : ∀ᵐ x ∂μ.restrict O, 1 ≤ F.incl u x),
      ENNReal.ofReal (‖F.incl u‖^2 + F.energy u u) := by
  apply le_antisymm
  · refine le_iInf fun O => le_iInf fun ho => le_iInf fun hs => le_iInf fun u => le_iInf fun hu => ?_
    rw [← F.graph_norm_sq]
    exact (F.cap_le_capOpen ho hs).trans (F.capOpen_le ((ae_restrict_iff' ho.measurableSet).mp hu))
  · refine le_iInf fun O => le_iInf fun u => ?_
    rw [F.graph_norm_sq]
    exact iInf_le_of_le O.val (iInf_le_of_le O.property.1 (iInf_le_of_le O.property.2
      (iInf_le_of_le u.val (iInf_le_of_le ((ae_restrict_iff' O.property.1.measurableSet).mpr u.property) le_rfl))))

/-- Members of the domain supported in K in the measure-theoretic sense. -/
def supported (K : Set X) : Set D := {u | ∀ᵐ x ∂μ, x ∉ K → F.incl u x = 0}

/-- Increasing closed sets whose supported subspaces are dense in the graph norm. -/
def IsENest (K : ℕ → Set X) : Prop :=
  Monotone K ∧ (∀ n, IsClosed (K n)) ∧ Dense (⋃ n, F.supported (K n))

/-- Increasing closed sets with vanishing capacity of the complements. -/
def IsCapNest (K : ℕ → Set X) : Prop :=
  Monotone K ∧ (∀ n, IsClosed (K n)) ∧ Tendsto (fun n => F.cap (K n)ᶜ) atTop (𝓝 0)

def QuasiContinuous (f : X → ℝ) : Prop :=
  ∃ K, F.IsCapNest K ∧ ∀ n, ContinuousOn f (K n)

theorem cap_compl_iUnion_eq_zero {K : ℕ → Set X} (h : F.IsCapNest K) :
    F.cap (⋃ n, K n)ᶜ = 0 := by
  apply le_antisymm _ bot_le
  exact ge_of_tendsto' h.2.2 fun n => F.cap_mono (compl_subset_compl.mpr (subset_iUnion K n))

omit [TopologicalSpace X] in
private theorem clip_norm (h : F.IsDirichlet) (u : D) : ∃ v : D,
    (∀ᵐ x ∂μ, F.incl v x = max 0 (min 1 (F.incl u x))) ∧ ‖v‖^2 ≤ ‖u‖^2 := by
  obtain ⟨v,hv,he⟩ := h u
  have hb : ‖F.incl v‖ ≤ ‖F.incl u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with x hx
    simp only [hx,Real.norm_eq_abs]
    grind [abs_le,le_abs_self,neg_le_abs]
  exact ⟨v,hv,by rw [F.graph_norm_sq,F.graph_norm_sq]; gcongr⟩

omit [TopologicalSpace X] in
private theorem clipped_majorant (h : F.IsDirichlet) {s : Set X} (hs : F.capOpen s ≠ ⊤) :
    ∃ u ∈ F.admissible s, F.incl u ∈ unitBox μ ∧ ENNReal.ofReal (‖u‖^2) ≤ F.capOpen s := by
  obtain ⟨u,hu,he⟩ := F.capOpen_attained hs
  obtain ⟨v,hv,hl⟩ := F.clip_norm h u
  refine ⟨v,?_,?_, he ▸ ENNReal.ofReal_le_ofReal hl⟩
  · change ∀ᵐ x ∂μ, x ∈ s → _
    filter_upwards [hv,hu] with x hx hy hs
    rw [hx,min_eq_left (hy hs)]
    exact le_max_right ..
  · filter_upwards [hv] with x hx
    rw [hx]
    exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

omit [TopologicalSpace X] in
/-- For two unit-box vectors the pointwise maximum is a form vector and costs at
most the sum of their squared graph norms. Only the unit-clip property is used. -/
private theorem max_majorant (h : F.IsDirichlet) {u v : D}
    (hu : F.incl u ∈ unitBox μ) (hv : F.incl v ∈ unitBox μ) :
    ∃ w : D, (∀ᵐ x ∂μ, F.incl w x = max (F.incl u x) (F.incl v x)) ∧
      ‖w‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  obtain ⟨p,hp,-⟩ := F.clip_norm h (v-u)
  let q := p - (v-u)
  have hpq : ∀ᵐ x ∂μ, F.incl p x = max 0 (F.incl v x - F.incl u x) ∧
      F.incl q x = max 0 (F.incl u x - F.incl v x) := by
    simp only [map_sub] at hp
    filter_upwards [hp,hu,hv,Lp.coeFn_sub (F.incl v) (F.incl u),
      Lp.coeFn_sub (F.incl p) (F.incl v - F.incl u)] with x hx hux hvx hs ht
    simp only [q,map_sub,ht,hs,Pi.sub_apply] at *
    grind
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖p‖^2 ≤ ‖p-t • q‖^2 := by
    obtain ⟨r,hr,hle⟩ := F.clip_norm h (p-t • q)
    have heq : r = p := by
      apply F.injective
      apply Lp.ext
      simp only [map_sub,map_smul] at hr
      filter_upwards [hpq,hr,hu,hv,Lp.coeFn_sub (F.incl p) (t • F.incl q),Lp.coeFn_smul t (F.incl q)]
        with x hx hrx hux hvx hs htq
      simp only [hs,Pi.sub_apply,htq,Pi.smul_apply,smul_eq_mul,hx.1,hx.2] at hrx
      rw [hrx,hx.1]
      by_cases hc : F.incl u x ≤ F.incl v x
      · simp [max_eq_right (sub_nonneg.mpr hc),max_eq_left (sub_nonpos.mpr hc),
          min_eq_right (by linarith [hux.1,hvx.2] : F.incl v x - F.incl u x ≤ 1)]
      · have hn := mul_nonneg ht (le_max_left 0 (F.incl u x - F.incl v x))
        grind
    rwa [heq] at hle
  have hi : ⟪p,q⟫ ≤ 0 := by
    by_contra! hi
    let t := ⟪p,q⟫ / (‖q‖^2 + 1)
    have ht : 0 < t := div_pos hi (by positivity)
    have htq : t * (‖q‖^2 + 1) = ⟪p,q⟫ := div_mul_cancel₀ _ (by positivity)
    have he := hnorm t ht.le
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at he
    nlinarith [mul_pos ht hi,congrArg (t * ·) htq]
  refine ⟨u+p,?_,?_⟩
  · rw [map_add]
    filter_upwards [hpq,Lp.coeFn_add (F.incl u) (F.incl p)] with x hx hs
    simp only [hs,Pi.add_apply,hx.1]
    grind
  · dsimp [q] at hi
    rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at hi
    have he := norm_sub_sq_real v p
    rw [norm_add_sq_real,real_inner_comm p u]
    nlinarith [sq_nonneg ‖v-p‖,real_inner_comm p v]

omit [TopologicalSpace X] in
theorem capOpen_union_le (h : F.IsDirichlet) (s t : Set X) :
    F.capOpen (s ∪ t) ≤ F.capOpen s + F.capOpen t := by
  by_cases hs : F.capOpen s = ⊤
  · simp [hs]
  by_cases ht : F.capOpen t = ⊤
  · simp [ht]
  obtain ⟨u,hu,hbu,he⟩ := F.clipped_majorant h hs
  obtain ⟨v,hv,hbv,hf⟩ := F.clipped_majorant h ht
  obtain ⟨w,hw,hb⟩ := F.max_majorant h hbu hbv
  have had : w ∈ F.admissible (s ∪ t) := by
    change ∀ᵐ x ∂μ, x ∈ s ∪ t → _
    filter_upwards [hu,hv,hw] with x hx hy hz hst
    rw [hz]
    exact hst.elim (fun hs => (hx hs).trans (le_max_left ..)) (fun ht => (hy ht).trans (le_max_right ..))
  exact (F.capOpen_le had).trans ((ENNReal.ofReal_le_ofReal hb).trans
    ((ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)) ▸ add_le_add he hf))

omit [TopologicalSpace X] in
/-- Continuity from below of the raw variational costs. -/
theorem capOpen_iUnion_mono {s : ℕ → Set X} (hs : Monotone s) :
    F.capOpen (⋃ n, s n) = ⨆ n, F.capOpen (s n) := by
  refine le_antisymm ?_ (iSup_le fun n => F.capOpen_mono (subset_iUnion s n))
  let B := ⨆ n, F.capOpen (s n)
  by_cases hB : B = ⊤
  · change _ ≤ B
    rw [hB]
    exact le_top
  have hfin n : F.capOpen (s n) ≠ ⊤ := ne_top_of_le_ne_top hB (le_iSup (fun n => F.capOpen (s n)) n)
  choose u hu he using fun n => F.capOpen_attained (hfin n)
  let b := fun n => ‖u n‖^2
  have hreal n : (F.capOpen (s n)).toReal = b n := by simp [he,b]
  have hb : Tendsto b atTop (𝓝 B.toReal) := by
    simpa only [Function.comp_def,hreal] using (ENNReal.tendsto_toReal hB).comp
      (tendsto_atTop_iSup (F.capOpen_mono.comp hs))
  have hmin n (w : D) (hw : w ∈ F.admissible (s n)) : b n ≤ ‖w‖^2 := by
    have hh := F.capOpen_le hw
    rw [he] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hb (ε^2/8) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    have hdist k (hk : N ≤ k) := abs_lt.mp (show |b k - B.toReal| < ε^2/8 from hN k hk)
    have ha := (F.convex_admissible (s N)) (F.admissible_anti (hs hn) (hu n))
      (F.admissible_anti (hs hm) (hu m)) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [← smul_add] at ha
    have hh := hmin N _ ha
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hh
    have hl := parallelogram_law_with_norm ℝ (u n) (u m)
    rw [dist_eq_norm]
    have h₁ := hdist n hn
    have h₂ := hdist m hm
    have h₃ := hdist N le_rfl
    dsimp [b] at *
    nlinarith [norm_nonneg (u n-u m)]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have had n := (F.isClosed_admissible (s n)).mem_of_tendsto hw
    ((eventually_ge_atTop n).mono fun m hm => F.admissible_anti (hs hm) (hu m))
  have hall : w ∈ F.admissible (⋃ n, s n) := by
    change ∀ᵐ x ∂μ, x ∈ ⋃ n, s n → _
    filter_upwards [ae_all_iff.mpr (show ∀ n, ∀ᵐ x ∂μ, x ∈ s n → 1 ≤ F.incl w x from had)] with x hx hsx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hsx
    exact hx n hn
  have heq : ‖w‖^2 = B.toReal := tendsto_nhds_unique (hw.norm.pow 2) hb
  simpa [heq, ENNReal.ofReal_toReal hB] using F.capOpen_le hall

omit [TopologicalSpace X] in
theorem capOpen_iUnion_le (h : F.IsDirichlet) (s : ℕ → Set X) :
    F.capOpen (⋃ n, s n) ≤ ∑' n, F.capOpen (s n) := by
  let U := fun n : ℕ => ⋃ j ∈ Finset.range n, s j
  have monoU : Monotone U := fun _ _ hnm => iUnion₂_mono' fun j hj =>
    ⟨j,Finset.range_mono hnm hj,Subset.rfl⟩
  have he : (⋃ n, U n) = ⋃ n, s n := by
    ext x
    simp only [U,mem_iUnion,exists_prop]
    exact ⟨fun ⟨_,j,_,hj⟩ => ⟨j,hj⟩,fun ⟨j,hj⟩ => ⟨j+1,j,Finset.mem_range.mpr (Nat.lt_succ_self j),hj⟩⟩
  have hle n : F.capOpen (U n) ≤ ∑ j ∈ Finset.range n, F.capOpen (s j) := by
    induction n with
    | zero => simp [U]
    | succ n ih =>
      have he : U (n+1) = s n ∪ U n := by
        simp only [U,Finset.range_add_one,Finset.set_biUnion_insert]
      rw [he,Finset.sum_range_succ,add_comm]
      exact (F.capOpen_union_le h (s n) (U n)).trans (add_le_add le_rfl ih)
  rw [← he,F.capOpen_iUnion_mono monoU]
  exact iSup_le fun n => (hle n).trans (ENNReal.sum_le_tsum _)

theorem cap_iUnion_le (h : F.IsDirichlet) (s : ℕ → Set X) :
    F.cap (⋃ n, s n) ≤ ∑' n, F.cap (s n) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  have chooseOpen n : ∃ O : {O : Set X // IsOpen O ∧ s n ⊆ O}, F.capOpen O < F.cap (s n) + δ n := by
    apply iInf_lt_iff.mp
    exact ENNReal.lt_add_right ((ENNReal.le_tsum n).trans_lt hfin).ne (hδ n).ne'
  choose O ho using chooseOpen
  calc
    F.cap (⋃ n, s n) ≤ F.capOpen (⋃ n, (O n).val) :=
      F.cap_le_capOpen (isOpen_iUnion fun n => (O n).property.1) (iUnion_mono fun n => (O n).property.2)
    _ ≤ ∑' n, F.capOpen (O n) := F.capOpen_iUnion_le h _
    _ ≤ ∑' n, (F.cap (s n) + δ n) := ENNReal.tsum_le_tsum fun n => (ho n).le
    _ ≤ _ := by rw [ENNReal.tsum_add]; exact add_le_add le_rfl hsum.le

/-- The variational capacity is a genuine outer measure. -/
def capacityOuterMeasure (h : F.IsDirichlet) : OuterMeasure X where
  measureOf := F.cap
  empty := F.cap_empty
  mono := fun hst => F.cap_mono hst
  iUnion_nat := fun s _ => F.cap_iUnion_le h s

theorem capacityOuterMeasure_apply (h : F.IsDirichlet) (s : Set X) :
    F.capacityOuterMeasure h s = F.cap s := rfl

theorem cap_union_le (h : F.IsDirichlet) (s t : Set X) :
    F.cap (s ∪ t) ≤ F.cap s + F.cap t := by
  simp only [← F.capacityOuterMeasure_apply h]
  exact measure_union_le ..

theorem capNest_inter (h : F.IsDirichlet) {K L : ℕ → Set X}
    (hK : F.IsCapNest K) (hL : F.IsCapNest L) : F.IsCapNest (fun n => K n ∩ L n) := by
  refine ⟨fun n m hnm => inter_subset_inter (hK.1 hnm) (hL.1 hnm),
    fun n => (hK.2.1 n).inter (hL.2.1 n),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ≥0∞))
    (h := fun n => F.cap (K n)ᶜ + F.cap (L n)ᶜ) tendsto_const_nhds
    (by simpa using hK.2.2.add hL.2.2) (fun _ => bot_le)
  exact fun n => by rw [compl_inter]; exact F.cap_union_le h _ _

/-- Two quasi-continuous versions of the same measurable function agree q.e. -/
theorem quasiContinuous_unique (h : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) (hae : f =ᵐ[μ] g) :
    F.cap {x | f x ≠ g x} = 0 := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  let H := fun n => K n ∩ L n
  have hH : F.IsCapNest H := F.capNest_inter h hK hL
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' hH.2.2
  intro n
  have hc₁ := ((hf n).mono (inter_subset_left (s := K n) (t := L n))).domRestrict
  have hc₂ := ((hg n).mono (inter_subset_right (s := K n) (t := L n))).domRestrict
  have ho : IsOpen {x : H n | f x ≠ g x} := isOpen_ne_fun hc₁ hc₂
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp ho
  have he' (x : X) (hx : x ∈ H n) : x ∈ O ↔ f x ≠ g x :=
    Set.ext_iff.mp he ⟨x,hx⟩
  have hnull : O ∪ (H n)ᶜ =ᵐ[μ] (H n)ᶜ := by
    filter_upwards [hae] with x hx
    apply propext
    by_cases hm : x ∈ H n
    · simp [hm,he' x hm,hx]
    · simp [hm]
  rw [F.cap_eq_capOpen (hH.2.1 n).isOpen_compl,← F.capOpen_congr hnull]
  apply F.cap_le_capOpen (hO.union (hH.2.1 n).isOpen_compl)
  intro x hx
  by_cases hm : x ∈ H n
  · exact Or.inl ((he' x hm).mpr hx)
  · exact Or.inr hm

theorem measure_le_cap [OpensMeasurableSpace X] (s : Set X) : μ s ≤ F.cap s := by
  refine le_iInf fun O => (measure_mono O.property.2).trans (le_iInf fun u => ?_)
  let f := F.incl (u:D)
  have hL : (∫⁻ x, ‖f x‖ₑ^2 ∂μ) = ‖f‖ₑ^2 := by
    rw [Lp.enorm_def,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hmono : (∫⁻ x in O.val, (1:ℝ≥0∞) ∂μ) ≤ ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
    rw [← lintegral_indicator O.property.1.measurableSet]
    apply lintegral_mono_ae
    filter_upwards [u.property] with x hx
    by_cases hO : x ∈ O.val
    · rw [indicator_of_mem hO]
      have hh : (1:ℝ≥0∞) ≤ ‖f x‖ₑ := by
        rw [← ofReal_norm,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((hx hO).trans (le_abs_self _))
      simpa using pow_le_pow_left' hh 2
    · simp [hO]
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at hmono
  rw [hL,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] at hmono
  exact hmono.trans (ENNReal.ofReal_le_ofReal (by rw [F.graph_norm_sq]; linarith [F.nonneg (u:D)]))

/-- A form nest also controls the complements in one-capacity if one is a domain vector. -/
theorem capNest_of_eNest_of_one {K : ℕ → Set X} (h : F.IsENest K) (one : D)
    (hone : ∀ᵐ x ∂μ, F.incl one x = 1) : F.IsCapNest K := by
  refine ⟨h.1,h.2.1,?_⟩
  apply (tendsto_order.2 ⟨fun a ha => False.elim (not_lt_bot ha),?_⟩)
  intro ε hε
  obtain ⟨r,-,hr,hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hpos : 0 < r := ENNReal.ofReal_pos.mp hr
  obtain ⟨w,hd,hw⟩ := Metric.dense_iff.mp h.2.2 one (Real.sqrt r) (Real.sqrt_pos.mpr hpos)
  obtain ⟨m,hm⟩ := mem_iUnion.mp hw
  filter_upwards [eventually_ge_atTop m] with n hn
  have had : one-w ∈ F.admissible (K n)ᶜ := by
    change ∀ᵐ x ∂μ, x ∉ K n → 1 ≤ F.incl (one-w) x
    rw [map_sub]
    filter_upwards [hone,hm,Lp.coeFn_sub (F.incl one) (F.incl w)] with x hx hy hz hnot
    rw [hz,Pi.sub_apply,hx,hy (fun hm => hnot (h.1 hn hm))]
    simp
  rw [F.cap_eq_capOpen (h.2.1 n).isOpen_compl]
  apply (F.capOpen_le had).trans_lt
  apply lt_trans _ hrε
  apply (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
  change dist w one < _ at hd
  rw [dist_comm,dist_eq_norm] at hd
  nlinarith [Real.sq_sqrt hpos.le,norm_nonneg (one-w),Real.sqrt_nonneg r]

theorem exceptional_of_capNest {K : ℕ → Set X} (h : F.IsCapNest K) {A : Set X}
    (hA : Disjoint A (⋃ n, K n)) : F.cap A = 0 :=
  le_antisymm ((F.cap_mono (Set.disjoint_left.mp hA)).trans (F.cap_compl_iUnion_eq_zero h).le) bot_le

theorem exists_capNest_of_null {A : Set X} (ha : F.cap A = 0) :
    ∃ K, F.IsCapNest K ∧ Disjoint A (⋃ n, K n) := by
  let r := fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ)+1))
  have hp n : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
  have hO n : ∃ O : {O : Set X // IsOpen O ∧ A ⊆ O}, F.capOpen O < r n := by
    apply iInf_lt_iff.mp
    change F.cap A < r n
    rw [ha]
    exact hp n
  choose O ho using hO
  let K := fun n : ℕ => ⋃ j ∈ Finset.range (n+1), (O j).valᶜ
  refine ⟨K,⟨fun n m hnm => iUnion₂_mono' fun j hj =>
    ⟨j, Finset.range_mono (Nat.succ_le_succ hnm) hj,Subset.rfl⟩,
    fun n => (Finset.range (n+1)).finite_toSet.isClosed_biUnion (fun j _ => (O j).property.1.isClosed_compl),?_⟩,?_⟩
  · have hr : Tendsto r atTop (𝓝 0) := by
      simpa [r, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le) (fun n => ?_)
    apply (F.cap_le_capOpen (O n).property.1 ?_).trans (ho n).le
    exact fun x hx => by
      by_contra h
      exact hx (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),h⟩)
  · apply Set.disjoint_left.mpr
    intro x hx hK
    obtain ⟨n,hn⟩ := mem_iUnion.mp hK
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hn
    exact hj ((O j).property.2 hx)

/-- Supported form vectors constitute a submodule, with no choice of representatives. -/
def supportedSpace (K : Set X) : Submodule ℝ D where
  carrier := F.supported K
  zero_mem' := by
    change ∀ᵐ x ∂μ, x ∉ K → F.incl 0 x = 0
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx _ => hx
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂μ, x ∉ K → F.incl (u+v) x = 0
    rw [map_add]
    filter_upwards [hu,hv,Lp.coeFn_add (F.incl u) (F.incl v)] with x hx hy hz hnot
    rw [hz,Pi.add_apply,hx hnot,hy hnot,zero_add]
  smul_mem' := by
    intro r u hu
    change ∀ᵐ x ∂μ, x ∉ K → F.incl (r • u) x = 0
    rw [map_smul]
    filter_upwards [hu,Lp.coeFn_smul r (F.incl u)] with x hx hz hnot
    rw [hz,Pi.smul_apply,hx hnot,smul_zero]

omit [TopologicalSpace X] in
/-- Bounded form approximants converging in value put the limit in the graph-norm
closure of their linear subspace. Test against the dense range of the value adjoint. -/
private theorem mem_graphClosure (W : Submodule ℝ D) {w : ℕ → D} {u : D} {B : ℝ}
    (hw : ∀ n, w n ∈ W) (hb : ∀ n, ‖w n‖ ≤ B)
    (ht : Tendsto (fun n => F.incl (w n)) atTop (𝓝 (F.incl u))) :
    u ∈ W.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro y hy
  have hd : Dense (Set.range F.incl.adjoint) := by
    rw [dense_iff_closure_eq]
    change (F.incl.adjoint.range.topologicalClosure : Set D) = _
    rw [← F.incl.orthogonal_ker,LinearMap.ker_eq_bot.mpr F.injective]
    simp
  let A := {v : D | |⟪y,u⟫| ≤ ‖y-v‖ * (‖u‖+B)}
  have hA : IsClosed A := isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.mul continuous_const)
  have ha : range F.incl.adjoint ⊆ A := by
    rintro _ ⟨z,rfl⟩
    let a := F.incl.adjoint z
    have hlim : Tendsto (fun n => |⟪y,u⟫ - ⟪z,F.incl u - F.incl (w n)⟫|) atTop (𝓝 |⟪y,u⟫|) := by
      simpa using (tendsto_const_nhds (x := ⟪y,u⟫)).sub
        ((tendsto_const_nhds (x := z)).inner ((tendsto_const_nhds (x := F.incl u)).sub ht)) |>.abs
    apply le_of_tendsto' hlim
    intro n
    have hh : ⟪y,w n⟫ = 0 := ((W.mem_orthogonal' y).mp hy) _ (hw n)
    have he : ⟪y,u⟫ - ⟪z,F.incl u - F.incl (w n)⟫ = ⟪y-a,u-w n⟫ := by
      simp only [a,inner_sub_left,inner_sub_right,F.incl.adjoint_inner_left,hh]
      ring
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add_right (hb n) _)) (norm_nonneg _))
  have := hA.closure_subset_iff.mpr ha (hd y)
  change |⟪y,u⟫| ≤ ‖y-y‖ * _ at this
  simpa using this

/-- Vanishing one-capacity of the complements implies graph density of supported
vectors whenever graph-dense bounded representatives are available. -/
theorem eNest_of_capNest_of_bounded (h : F.IsDirichlet) {K : ℕ → Set X} (ht : F.IsCapNest K)
    (one : D) (hone : ∀ᵐ x ∂μ, F.incl one x = 1)
    (hd : Dense {u : D | ∃ B : ℝ, ∀ᵐ x ∂μ, |F.incl u x| ≤ B}) : F.IsENest K := by
  let S := fun n => F.supportedSpace (K n)
  let W := ⨆ n, S n
  have hmono : Monotone S := by
    intro n m hnm u hu
    change ∀ᵐ x ∂μ, x ∉ K n → F.incl u x = 0 at hu
    exact hu.mono fun x hx ho => hx fun hn => ho (ht.1 hnm hn)
  have hval : (W : Set D) = ⋃ n, F.supported (K n) :=
    Submodule.coe_iSup_of_directed S hmono.directed_le
  have hbox (u : D) (hu : F.incl u ∈ unitBox μ) : u ∈ W.topologicalClosure := by
    let r := fun n : ℕ => 1/((n:ℝ)+1)
    have hr n : 0 < r n := by dsimp [r]; positivity
    have hh (k : ℕ) : ∃ n : ℕ, ∃ p : D, p ∈ F.admissible (K n)ᶜ ∧
        F.incl p ∈ unitBox μ ∧ ‖p‖ ≤ r k := by
      obtain ⟨n,hn⟩ := (ht.2.2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr k))))).exists
      change F.cap (K n)ᶜ < ENNReal.ofReal ((r k)^2) at hn
      rw [F.cap_eq_capOpen (ht.2.1 n).isOpen_compl] at hn
      obtain ⟨p,hp,hbox,hle⟩ := F.clipped_majorant h (hn.trans ENNReal.ofReal_lt_top).ne
      have hs := ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg ‖p‖) |>.mp (hle.trans_lt hn)
      exact ⟨n,p,hp,hbox,by nlinarith [norm_nonneg p,hr k]⟩
    choose n p hp hpbox hpNorm using hh
    choose w hw hwNorm using fun k => F.clip_norm h (u-p k)
    have hv (k : ℕ) : ∀ᵐ x ∂μ, F.incl (w k) x = max 0 (F.incl u x - F.incl (p k) x) := by
      have he := hw k
      rw [map_sub] at he
      filter_upwards [he,hu,hpbox k,Lp.coeFn_sub (F.incl u) (F.incl (p k))] with x hx ha hb hz
      rw [hx,hz,Pi.sub_apply,min_eq_right (by linarith [ha.2,hb.1])]
    apply F.mem_graphClosure W (w := w) (B := ‖u‖+1)
    · intro k
      apply (le_iSup S (n k))
      change ∀ᵐ x ∂μ, x ∉ K (n k) → F.incl (w k) x = 0
      filter_upwards [hv k,hu,hp k] with x hx ha hb ho
      rw [hx,max_eq_left (by linarith [ha.2,hb ho])]
    · intro k
      have hb : r k ≤ 1 := by dsimp [r]; apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      have hs := hwNorm k
      have hn : ‖w k‖ ≤ ‖u-p k‖ := by nlinarith [norm_nonneg (w k),norm_nonneg (u-p k)]
      linarith [hn,norm_sub_le u (p k),hpNorm k]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      intro k
      have hl : ‖F.incl (w k) - F.incl u‖ ≤ ‖F.incl (p k)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hv k,hu,hpbox k,Lp.coeFn_sub (F.incl (w k)) (F.incl u)] with x hw hu hp hz
        simp only [hz,Pi.sub_apply,hw,Real.norm_eq_abs]
        grind [abs_le]
      have hb : ‖F.incl (p k)‖ ≤ ‖p k‖ := by
        nlinarith [F.graph_norm_sq (p k),F.nonneg (p k),norm_nonneg (p k),norm_nonneg (F.incl (p k))]
      exact hl.trans (hb.trans (hpNorm k))
  have h1 := hbox one (hone.mono fun x hx => by simp [hx])
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [← hval]
  apply fun u => W.isClosed_topologicalClosure.closure_subset_iff.mpr ?_ (hd u)
  rintro u ⟨B,hB⟩
  let b := |B| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let v := (2*b)⁻¹ • (u + b • one)
  have hv : F.incl v ∈ unitBox μ := by
    simp only [v,map_add,map_smul]
    filter_upwards [hB,hone,Lp.coeFn_smul (2*b)⁻¹ (F.incl u + b • F.incl one),
      Lp.coeFn_add (F.incl u) (b • F.incl one),Lp.coeFn_smul b (F.incl one)] with x hB hx h₁ h₂ h₃
    simp only [h₁,h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul,hx,mul_one,Set.mem_Icc]
    rw [← div_eq_inv_mul]
    constructor
    · apply div_nonneg _ (by positivity)
      linarith [abs_le.mp hB, le_abs_self B,(show b = |B|+1 from rfl)]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith [abs_le.mp hB,le_abs_self B,(show b = |B|+1 from rfl)]
  have he : (2*b) • v - b • one = u := by
    rw [show (2*b) • v = u+b • one by
      unfold v
      rw [smul_smul,mul_inv_cancel₀ (by positivity : 2*b ≠ 0),one_smul]]
    exact add_sub_cancel_right ..
  exact he ▸ W.topologicalClosure.sub_mem (W.topologicalClosure.smul_mem _ (hbox v hv))
    (W.topologicalClosure.smul_mem _ h1)

/-- Capacity estimate for the level set of a continuous representative. -/
theorem cap_abs_gt_le (h : F.IsDirichlet) (v : D) (g : C(X,ℝ)) (hg : F.incl v =ᵐ[μ] g)
    {a : ℝ} (ha : 0 < a) :
    F.cap {x | a < |g x|} ≤ ENNReal.ofReal (2*(‖v‖/a)^2) := by
  have aux (u : D) (f : C(X,ℝ)) (hf : F.incl u =ᵐ[μ] f) :
      F.cap {x | a < f x} ≤ ENNReal.ofReal ((‖u‖/a)^2) := by
    rw [F.cap_eq_capOpen (isOpen_lt continuous_const f.continuous)]
    have had : a⁻¹ • u ∈ F.admissible {x | a < f x} := by
      change ∀ᵐ x ∂μ, a < f x → 1 ≤ F.incl (a⁻¹ • u) x
      rw [map_smul]
      filter_upwards [hf,Lp.coeFn_smul a⁻¹ (F.incl u)] with x hx hs hh
      rw [hs,Pi.smul_apply,smul_eq_mul,hx,← div_eq_inv_mul]
      exact (one_le_div ha).mpr hh.le
    simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_inv_mul] using F.capOpen_le had
  have hn : F.incl (-v) =ᵐ[μ] (-g) := by
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (hg.mono fun x hx => congrArg Neg.neg hx)
  have he : {x | a < |g x|} ⊆ {x | a < g x} ∪ {x | a < (-g) x} := by
    intro x hx
    change a < |g x| at hx
    change a < g x ∨ a < -g x
    rw [lt_abs] at hx
    grind
  have hh := (F.cap_mono he).trans ((F.cap_union_le h _ _).trans (add_le_add (aux v g hg) (aux (-v) (-g) hn)))
  rw [norm_neg,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← two_mul] at hh
  exact hh

/-- A graph-dense continuous core gives a quasi-continuous version of each
domain vector, constructed by a rapidly converging series off small open tails. -/
theorem exists_quasiContinuous_version [OpensMeasurableSpace X] (h : F.IsDirichlet)
    (hd : Dense {v : D | ∃ f : C(X,ℝ), F.incl v =ᵐ[μ] f}) (u : D) :
    ∃ f : X → ℝ, F.QuasiContinuous f ∧ F.incl u =ᵐ[μ] f := by
  let r := fun n : ℕ => (1/2:ℝ)^n
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hr1 n : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hw n := Metric.dense_iff.mp hd u ((r n)^2) (sq_pos_of_pos (hr n))
  choose w hw hwr using hw
  choose f hf using hwr
  have hw' n : ‖w n - u‖ ≤ (r n)^2 := (by simpa only [Metric.mem_ball,dist_eq_norm] using hw n : ‖w n-u‖ < _).le
  have hwlim : Tendsto w atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hw'
    simpa using hrs.tendsto_atTop_zero.pow 2
  let g := fun n => f (n+1) - f n
  let O := fun n => {x : X | r n < |g n x|}
  have ho n : IsOpen (O n) := isOpen_lt continuous_const (g n).continuous.abs
  have step n : F.cap (O n) ≤ ENNReal.ofReal (8*r n) := by
    have he : F.incl (w (n+1) - w n) =ᵐ[μ] g n := by
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hf (n+1)).sub (hf n))
    refine (F.cap_abs_gt_le h _ _ he (hr n)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : r (n+1) = r n / 2 := by simp [r,pow_succ,div_eq_mul_inv,mul_comm]
    have hb := norm_sub_le (w (n+1)-u) (w n-u)
    rw [sub_sub_sub_cancel_right] at hb
    have hdiv : ‖w (n+1)-w n‖ / r n ≤ 2*r n := by
      apply (div_le_iff₀ (hr n)).mpr
      have hnext := hw' (n+1)
      rw [hn] at hnext
      nlinarith [hb,hw' n,sq_nonneg (r n)]
    have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hr n).le) hdiv 2
    nlinarith [hsq,mul_nonneg (hr n).le (sub_nonneg.mpr (hr1 n))]
  let K := fun m : ℕ => (⋃ n : ℕ, O (n+m))ᶜ
  have hK : F.IsCapNest K := by
    refine ⟨fun m n hmn => compl_subset_compl.mpr (iUnion_mono' fun j => ⟨j+n-m,by
      rw [Nat.sub_add_cancel (by omega)]⟩),fun m => (isOpen_iUnion fun _ => ho _).isClosed_compl,?_⟩
    have hl : (∑' n, ENNReal.ofReal (8*r n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity [hr n]) (hrs.mul_left 8)]
      exact ENNReal.ofReal_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ hl) (fun _ => bot_le) (fun m => ?_)
    change F.cap (⋃ n : ℕ, O (n+m))ᶜᶜ ≤ _
    rw [compl_compl]
    exact (F.cap_iUnion_le h _).trans (ENNReal.tsum_le_tsum fun n => step (n+m))
  let out := fun x => f 0 x + ∑' n, g n x
  have hb m n {x} (hx : x ∈ K m) : ‖g (n+m) x‖ ≤ r (n+m) := by
    rw [Real.norm_eq_abs]
    exact le_of_not_gt fun hn => hx (mem_iUnion.mpr ⟨n,hn⟩)
  have hsum m {x} (hx : x ∈ K m) : Summable (fun n => g n x) :=
    (summable_nat_add_iff m).mp <| Summable.of_norm_bounded
      ((summable_nat_add_iff m).mpr hrs) (fun n => hb m n hx)
  have htel x n : (∑ j ∈ Finset.range n, g j x) = f n x - f 0 x :=
    Finset.sum_range_sub (fun n => f n x) n
  refine ⟨out,⟨K,hK,fun m => ?_⟩,?_⟩
  · have hc := continuousOn_tsum (fun j => (g (j+m)).continuous.continuousOn)
      ((summable_nat_add_iff m).mpr hrs) (fun j _ hx => hb m j hx)
    apply ((f m).continuous.continuousOn.add hc).congr
    intro x hx
    change f 0 x + _ = _
    rw [← (hsum m hx).sum_add_tsum_nat_add m,htel]
    dsimp only [Pi.add_apply]
    ring
  · have hu := (tendstoInMeasure_of_tendsto_Lp ((F.incl.continuous.tendsto u).comp hwlim)).exists_seq_tendsto_ae
    obtain ⟨k,hk,hkl⟩ := hu
    have hnull : μ (⋃ n, K n)ᶜ = 0 := le_antisymm ((F.measure_le_cap _).trans (F.cap_compl_iUnion_eq_zero hK).le) bot_le
    filter_upwards [ae_iff.mpr hnull,hkl,ae_all_iff.mpr hf] with x hx hlim hag
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    have hlim' : Tendsto (fun n => f n x) atTop (𝓝 (out x)) := by
      have hh := (hsum m hm).hasSum.tendsto_sum_nat
      simpa [out,htel] using (tendsto_const_nhds (x := f 0 x)).add hh
    exact tendsto_nhds_unique (hlim.congr (fun n => hag (k n))) (hlim'.comp hk.tendsto_atTop)

/-- The epsilon definition of tight capacity gives an increasing compact capacity nest. -/
theorem exists_compact_capNest [T2Space X]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ F.cap Kᶜ < ENNReal.ofReal ε) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ F.IsCapNest K := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  choose H hH he using fun n => ht (r n) (by dsimp [r]; positivity)
  let K := fun n : ℕ => ⋃ j ∈ Finset.range (n+1), H j
  have hk n : IsCompact (K n) :=
    (Finset.range (n+1)).finite_toSet.isCompact_biUnion fun j _ => hH j
  refine ⟨K,hk,fun n m hnm => iUnion₂_mono' fun j hj =>
    ⟨j, Finset.range_mono (Nat.succ_le_succ hnm) hj,Subset.rfl⟩,fun n => (hk n).isClosed,?_⟩
  have hr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa [r,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le) fun n =>
    (F.cap_mono (compl_subset_compl.mpr ?_)).trans (he n).le
  exact subset_iUnion₂_of_subset n (Finset.mem_range.mpr (Nat.lt_succ_self n)) Subset.rfl

end Ginibre.Dirichlet.ClosedForm
