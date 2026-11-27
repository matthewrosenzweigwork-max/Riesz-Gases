import Ginibre.Dirichlet.ShiftMarkov
import Ginibre.Dyn.GinMarkovProcess

/-! Deterministic whole-future Markov at the raw past of an exported realization.
The time translation is `ShiftMarkov.shift`. The finite-cylinder proof from
`ShiftMarkov` is specialized here to the single-coordinate field of the given
realization, so the restarted row always comes from the very same path kernel. -/

noncomputable section

namespace Ginibre.Dirichlet.RealizationShift

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
open ClosedForm
open CadlagExtension (Paths)
open OrdinaryMarkov (eval past)
open ShiftMarkov (shift eval_shift shift_add measurable_shift past_mono)
open Ginibre.Dyn.GinMarkovProcess (Realization)
open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

private theorem eval_measurable_past (t : ℝ≥0) :
    @Measurable _ _ (past (Z := Z) t) _ (eval t) :=
  Measurable.of_comap_le (le_iSup
    (fun u : {u : ℝ≥0 // u ≤ t} => MeasurableSpace.comap (eval (Z := Z) u.val) inferInstance)
    ⟨t, le_rfl⟩)

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels} {N : Set Z}
  {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S)

attribute [local instance] Realization.prob

private theorem coordinate_map (x : Z) (t s : ℝ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A) :
    ((R.law x).restrict A).map (eval (t+s)) =
      ((R.transition s).comap (eval t) (OrdinaryMarkov.measurable_eval t)) ∘ₘ
        ((R.law x).restrict A) := by
  let K := (R.transition s).comap (eval t) (OrdinaryMarkov.measurable_eval t)
  ext U hU
  rw [Measure.map_apply (OrdinaryMarkov.measurable_eval _) hU,
    Measure.restrict_apply (OrdinaryMarkov.measurable_eval _ hU)]
  change R.law x (eval (t+s) ⁻¹' U ∩ A) =
    ((R.law x).restrict A).bind K U
  rw [inter_comm, Measure.bind_apply hU K.aemeasurable]
  simpa only [K, Kernel.comap_apply, R.transition_apply] using R.markov x t s A hA U hU

private theorem coordinate_lintegral (x : Z) (t s : ℝ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A)
    {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in A, g (eval (t+s) w) ∂ R.law x =
      ∫⁻ w in A, ∫⁻ z, g z ∂ R.transition s (eval t w) ∂ R.law x := by
  rw [← lintegral_map hg (OrdinaryMarkov.measurable_eval (t+s)), coordinate_map R x t s hA]
  exact Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable

private theorem setLIntegral_eval (x : Z) (d : ℝ≥0) {B : Set Z} (hB : MeasurableSet B)
    {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in eval d ⁻¹' B, g (eval d w) ∂ R.law x =
      ∫⁻ z in B, g z ∂ R.transition d x := by
  rw [R.transition_apply, setLIntegral_map hB hg (OrdinaryMarkov.measurable_eval d)]

private theorem measurableSet_past_next {t d : ℝ≥0} {A : Set (Paths Z)}
    (hA : MeasurableSet[past t] A) {B : Set Z} (hB : MeasurableSet B) :
    MeasurableSet[past (t+d)] (A ∩ eval (t+d) ⁻¹' B) :=
  (past_mono (le_add_right le_rfl) _ hA).inter (eval_measurable_past _ hB)

/-- One induction step: apply Markov at the first observation of the cylinder and
apply the induction hypothesis to the translated tail. -/
private theorem shift_insert (d : ℝ≥0) {B : Set Z} (hB : MeasurableSet B)
    {C : Set (Paths Z)} (hC : MeasurableSet C)
    (ih : ∀ y u (A : Set (Paths Z)), MeasurableSet[past u] A →
      R.law y (A ∩ shift u ⁻¹' C) =
        ∫⁻ w in A, R.law (eval u w) C ∂ R.law y)
    (x : Z) (t : ℝ≥0) (A : Set (Paths Z)) (hA : MeasurableSet[past t] A) :
    R.law x (A ∩ shift t ⁻¹' (eval d ⁻¹' B ∩ shift d ⁻¹' C)) =
      ∫⁻ w in A, R.law (eval t w) (eval d ⁻¹' B ∩ shift d ⁻¹' C) ∂ R.law x := by
  let g : Z → ℝ≥0∞ := fun z => R.law z C
  have hg : Measurable g := R.law.measurable_coe hC
  have hBd : MeasurableSet (eval d ⁻¹' B : Set (Paths Z)) :=
    OrdinaryMarkov.measurable_eval d hB
  have hrow (y : Z) : R.law y (eval d ⁻¹' B ∩ shift d ⁻¹' C) =
      ∫⁻ z in B, g z ∂ R.transition d y :=
    (ih y d _ (eval_measurable_past d hB)).trans (setLIntegral_eval R y d hB hg)
  have hpre : A ∩ shift t ⁻¹' (eval d ⁻¹' B ∩ shift d ⁻¹' C) =
      (A ∩ eval (t+d) ⁻¹' B) ∩ shift (t+d) ⁻¹' C := by
    ext w
    simp only [mem_inter_iff, mem_preimage, eval_shift, shift_add, add_comm d t, and_assoc]
  have hgpre : (fun w : Paths Z => B.indicator g (eval (t+d) w)) =
      (eval (t+d) ⁻¹' B).indicator (fun w => g (eval (t+d) w)) := by
    ext w
    by_cases hw : eval (t+d) w ∈ B <;> simp [hw]
  rw [hpre, ih x (t+d) _ (measurableSet_past_next hA hB)]
  simp_rw [hrow]
  calc
    _ = ∫⁻ w in A, B.indicator g (eval (t+d) w) ∂ R.law x := by
      rw [hgpre, lintegral_indicator (OrdinaryMarkov.measurable_eval _ hB),
        Measure.restrict_restrict (OrdinaryMarkov.measurable_eval _ hB), inter_comm]
    _ = ∫⁻ w in A, ∫⁻ z, B.indicator g z ∂ R.transition d (eval t w) ∂ R.law x :=
      coordinate_lintegral R x t d hA (hg.indicator hB)
    _ = _ := by simp_rw [lintegral_indicator hB]

private def cylinder (base : ℝ≥0) (I : Finset ℝ≥0) (B : ℝ≥0 → Set Z) : Set (Paths Z) :=
  {w | ∀ r ∈ I, eval (r - base) w ∈ B r}

private theorem measurableSet_cylinder (base : ℝ≥0) (I : Finset ℝ≥0) {B : ℝ≥0 → Set Z}
    (hB : ∀ r, MeasurableSet (B r)) :
    MeasurableSet (cylinder base I B) := by
  let C (r : I) : Set (Paths Z) := eval (r.val - base) ⁻¹' B r.val
  have he : cylinder base I B = ⋂ r : I, C r := by
    ext w
    simp [cylinder, C]
  rw [he]
  exact MeasurableSet.iInter (fun r => OrdinaryMarkov.measurable_eval _ (hB r.val))

omit [MeasurableSpace Z] in
private theorem cylinder_split {I : Finset ℝ≥0} {d base : ℝ≥0} (hd : d ∈ I)
    (hmin : ∀ r ∈ I, d ≤ r) (hbase : base ≤ d) (B : ℝ≥0 → Set Z) :
    cylinder base I B =
      eval (d-base) ⁻¹' B d ∩ shift (d-base) ⁻¹' cylinder d (I.erase d) B := by
  ext w
  have he (r : ℝ≥0) (hr : r ∈ I) :
      eval (r - d) (shift (d - base) w) = eval (r - base) w := by
    rw [eval_shift, add_comm, tsub_add_tsub_cancel (hmin r hr) hbase]
  constructor
  · intro hw
    refine ⟨hw d hd, fun r hr => ?_⟩
    have hr' := (Finset.mem_erase.mp hr).2
    rw [he r hr']
    exact hw r hr'
  · rintro ⟨hfirst, hrest⟩ r hr
    by_cases h : r = d
    · subst r
      exact hfirst
    · rw [← he r hr]
      exact hrest r (Finset.mem_erase.mpr ⟨h, hr⟩)

private theorem markov_cylinder (I : Finset ℝ≥0) (B : ℝ≥0 → Set Z)
    (hB : ∀ r, MeasurableSet (B r)) (base : ℝ≥0) (hbase : ∀ r ∈ I, base ≤ r)
    (x : Z) (t : ℝ≥0) (A : Set (Paths Z)) (hA : MeasurableSet[past t] A) :
    R.law x (A ∩ shift t ⁻¹' cylinder base I B) =
      ∫⁻ w in A, R.law (eval t w) (cylinder base I B) ∂ R.law x := by
  classical
  revert base x t A
  refine Finset.strongInductionOn I ?_
  intro I ih base hbase x t A hA
  rcases I.eq_empty_or_nonempty with rfl | hn
  · have he : cylinder base ∅ B = univ := by ext w; simp [cylinder]
    simp [he]
  · let d := I.min' hn
    have hd : d ∈ I := I.min'_mem hn
    have hmin (r : ℝ≥0) (hr : r ∈ I) : d ≤ r := I.min'_le r hr
    rw [cylinder_split hd hmin (hbase d hd)]
    exact shift_insert R (d-base) (hB d) (measurableSet_cylinder d _ hB)
      (fun y u A' hA' => ih (I.erase d) (Finset.erase_ssubset hd) d
        (fun r hr => hmin r (Finset.mem_of_mem_erase hr)) y u A' hA') x t A hA

/-- The law of the whole shifted future, restricted by an event in the natural past,
equals the restricted initial law followed by the path kernel at the current state. -/
theorem map_restrict_shift (x : Z) (t : ℝ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A) :
    ((R.law x).restrict A).map (shift t) =
      (R.law.comap (eval t) (OrdinaryMarkov.measurable_eval t)) ∘ₘ ((R.law x).restrict A) := by
  let M := (R.law x).restrict A
  let K := R.law.comap (eval t) (OrdinaryMarkov.measurable_eval t)
  let μ := M.map (shift t)
  let ν := K ∘ₘ M
  let family : Set (Set (ℝ≥0 → Z)) :=
    squareCylinders (fun _ : ℝ≥0 => {B : Set Z | MeasurableSet B})
  let pre (C : Set (ℝ≥0 → Z)) : Set (Paths Z) := Subtype.val ⁻¹' C
  have hgen : (inferInstance : MeasurableSpace (Paths Z)) =
      MeasurableSpace.generateFrom (pre '' family) := by
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
    rw [← generateFrom_squareCylinders (α := fun _ : ℝ≥0 => Z),
      MeasurableSpace.comap_generateFrom]
  have hpi' : IsPiSystem family :=
    isPiSystem_squareCylinders (fun _ _ hP _ hQ _ => hP.inter hQ)
      (fun _ => MeasurableSet.univ)
  have hpi : IsPiSystem (pre '' family) := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ h
    exact ⟨P ∩ Q, hpi' P hP Q hQ ((h.image Subtype.val).mono (by
      rintro _ ⟨w, hw, rfl⟩
      exact hw)), rfl⟩
  change μ = ν
  refine ext_of_generate_finite _ hgen hpi ?_ ?_
  · rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
    have hB' (r : ℝ≥0) : MeasurableSet (B r) := hB r (mem_univ r)
    have hc : pre ((I : Set ℝ≥0).pi B) = cylinder 0 I B := by
      ext w
      simp [pre, cylinder, eval, Set.mem_pi]
    rw [hc]
    have hmC := measurableSet_cylinder 0 I hB'
    rw [show μ = M.map (shift t) from rfl, Measure.map_apply (measurable_shift t) hmC,
      show ν = M.bind K from rfl, Measure.bind_apply hmC K.aemeasurable]
    change (R.law x).restrict A (shift t ⁻¹' cylinder 0 I B) = _
    rw [Measure.restrict_apply (measurable_shift t hmC), inter_comm]
    exact markov_cylinder R I B hB' 0 (fun _ _ => zero_le) x t A hA
  · rw [show μ = M.map (shift t) from rfl, Measure.map_apply (measurable_shift t) MeasurableSet.univ,
      preimage_univ, show ν = M.bind K from rfl, Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    let _ : IsMarkovKernel K := inferInstance
    simp [measure_univ]

/-- The shifted whole future satisfies the ordinary Markov identity for every
event in the path evaluation σ-field. -/
theorem markov_future_set (x : Z) (t : ℝ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A)
    {B : Set (Paths Z)} (hB : MeasurableSet B) :
    R.law x (A ∩ shift t ⁻¹' B) = ∫⁻ w in A, R.law (eval t w) B ∂ R.law x := by
  have h := congrArg (fun M : Measure (Paths Z) => M B) (map_restrict_shift R x t hA)
  rw [Measure.map_apply (measurable_shift t) hB, Measure.restrict_apply (measurable_shift t hB),
    inter_comm, Measure.bind_apply hB (Kernel.aemeasurable _)] at h
  exact h

/-- Whole-future ordinary Markov at a deterministic time, tested against any bounded
measurable real function on the path space. -/
theorem markov_future (x : Z) (t : ℝ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A) {F : Paths Z → ℝ}
    (hF : Measurable F) (hbd : ∃ C : ℝ, ∀ w, ‖F w‖ ≤ C) :
    ∫ w in A, F (shift t w) ∂ R.law x =
      ∫ w in A, (∫ v, F v ∂ R.law (eval t w)) ∂ R.law x := by
  obtain ⟨C, hC⟩ := hbd
  let M := (R.law x).restrict A
  let K := R.law.comap (eval t) (OrdinaryMarkov.measurable_eval t)
  have hK : IsMarkovKernel K := inferInstance
  have hfin : IsFiniteMeasure (K ∘ₘ M) := inferInstance
  have hI : Integrable F (K ∘ₘ M) :=
    Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hC)
  change (∫ w, F (shift t w) ∂M) = _
  rw [← integral_map (measurable_shift t).aemeasurable hF.aestronglyMeasurable,
    map_restrict_shift R x t hA]
  rw [Measure.comp_eq_comp_const_apply] at hI ⊢
  rw [Kernel.integral_comp hI]
  simp only [Kernel.comap_apply, Kernel.const_apply, K, M]

/-- Raw whole-future Markov, expressed using every measurable path event. -/
def RawWholeAt : Prop :=
  ∀ (x : Z) (t : ℝ≥0) (A : Set (Paths Z)), MeasurableSet[past t] A →
    ∀ B : Set (Paths Z), MeasurableSet B →
      R.law x (A ∩ shift t ⁻¹' B) = ∫⁻ w in A, R.law (eval t w) B ∂ R.law x

theorem rawWholeAt : RawWholeAt R :=
  fun x t _ hA _ hB => markov_future_set R x t hA hB

/-- Plain association of the derived rows on bounded measurable tests. -/
theorem semigroup_ae_bounded (t : ℝ≥0) {b : Z → ℝ}
    (hb : Measurable b) (hbd : ∃ C : ℝ, ∀ z, ‖b z‖ ≤ C) (hbLp : MemLp b 2 m) :
    (⇑(G.semigroup t (hbLp.toLp b))) =ᵐ[m] act (R.transition t) b := by
  by_cases ht : t = 0
  · subst t
    rw [G.semigroup_zero, one_apply_eq_self, R.transition_zero]
    refine hbLp.coeFn_toLp.trans (.of_forall fun x => ?_)
    rw [act, Kernel.id_apply, integral_dirac' _ _ hb.stronglyMeasurable]
  refine ((J.p_rep t (pos_of_ne_zero ht) b hb (by simpa only [Real.norm_eq_abs] using hbd)
    hbLp).2.2).trans ?_
  filter_upwards [R.fixed_real t] with x hx
  rw [act, act, R.transition_apply, hx]

/-- Whole-future Markov on the same nonvacuous Ginibre witness, retaining
all of its original good-set, strict-kernel and full-event conclusions. -/
theorem ginSpec_rawWholeAt :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N, ∃ S : RationalSkeleton.Skeleton G J reg,
          ∃ R : Realization G J reg S, R.Y.Nonempty ∧ R.event.Nonempty ∧
            (∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1) ∧
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) ∧ RawWholeAt R := by
  obtain ⟨c, K, hrep, J, N, hseed, hstrict, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths⟩ := Ginibre.Dyn.GinMarkovProcess.ginSpec_nonvacuous
  exact ⟨c, K, hrep, J, N, hseed, hstrict, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths, rawWholeAt R⟩

end Ginibre.Dirichlet.RealizationShift
