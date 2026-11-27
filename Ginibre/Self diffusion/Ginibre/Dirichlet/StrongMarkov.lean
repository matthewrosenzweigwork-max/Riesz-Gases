import Ginibre.Dirichlet.AugmentedFiltration
import Ginibre.Dirichlet.RealizedContinuity
import Ginibre.Dirichlet.RealizationShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Stopped Markov identities for the existing compact realization. -/

noncomputable section

namespace Ginibre.Dirichlet.StrongMarkov

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal Function
open ClosedForm AugmentedFiltration
open OrdinaryMarkov (eval past measurable_eval)
open CadlagExtension (Paths)
open ShiftMarkov (shift shift_add eval_shift measurable_shift)
open Ginibre.Dyn.GinMarkovProcess (Realization)

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

def StrongAt (P : Measure (Paths Z)) (T : ℝ≥0 → Kernel Z Z)
    (F : Filtration ℝ≥0 (fixedAmbient P)) : Prop :=
  ∀ (τ : Paths Z → WithTop ℝ≥0), IsStoppingTime F τ →
    ∀ A, StoppedEvent (fixedAmbient P) F τ A → ∀ (s : ℝ≥0) B, MeasurableSet B →
      P.completion ((A ∩ {w | τ w < ⊤}) ∩ ((atStop τ s) ⁻¹' B)) =
        ∫⁻ w in A ∩ {w | τ w < ⊤}, T s (atStop τ 0 w) B ∂P.completion

def WholeAt (P : Measure (Paths Z)) (L : Kernel Z (Paths Z))
    (θ : ℝ≥0 → Paths Z → Paths Z) (F : Filtration ℝ≥0 (fixedAmbient P)) : Prop :=
  ∀ (τ : Paths Z → WithTop ℝ≥0), IsStoppingTime F τ →
    ∀ A, StoppedEvent (fixedAmbient P) F τ A → ∀ C : Set (Paths Z), MeasurableSet C →
      P.completion ((A ∩ {w | τ w < ⊤}) ∩ {w | θ ((τ w).untopD 0) w ∈ C}) =
        ∫⁻ w in A ∩ {w | τ w < ⊤}, L (atStop τ 0 w) C ∂P.completion

private theorem integral_mix {L : Kernel Z (Paths Z)} [IsMarkovKernel L]
    (v : ProbabilityMeasure Z) {f : Paths Z → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ w, ‖f w‖ ≤ C) :
    ∫ w, f w ∂Mix L v = ∫ x, (∫ w, f w ∂L x) ∂(v : Measure Z) := by
  let K := Kernel.const Unit (v : Measure Z)
  have he : Mix L v = (L ∘ₖ K) () := rfl
  rw [he, Kernel.integral_comp (Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hb))]
  rfl

private theorem setIntegral_complete (P : Measure (Paths Z)) {A : Set (Paths Z)}
    (hA : MeasurableSet A) {f : Paths Z → ℝ} (hf : Measurable f) :
    ∫ w in A, f w ∂completedLaw P = ∫ w in A, f w ∂P := by
  have hi : @Measurable (Paths Z) (Paths Z) (fixedAmbient P) Subtype.instMeasurableSpace id :=
    measurable_id'' (raw_le_fixedAmbient P)
  have he : @Measure.map (Paths Z) (Paths Z) (fixedAmbient P) Subtype.instMeasurableSpace
      id (completedLaw P) = P := by
    ext B hB
    exact (Measure.map_apply hi hB).trans (completedLaw_apply P B)
  have h := setIntegral_map (μ := completedLaw P) hA hf.aestronglyMeasurable hi.aemeasurable
  rw [he] at h
  exact h.symm

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S) (v : ProbabilityMeasure Z)

attribute [local instance] Realization.prob

private abbrev law := completedLaw (Mix R.law v)

variable [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]

omit [BorelSpace Z] [MetrizableSpace Z] in
private theorem norm_act (K : Kernel Z Z) [IsMarkovKernel K] (b : C(Z, ℝ)) (z : Z) :
    ‖act K b z‖ ≤ ‖b‖ := by
  unfold act
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := K z) (.of_forall b.norm_coe_le_norm))

omit [MetrizableSpace Z] in
/-- Deterministic Markov under the completed mixture, including completed past events. -/
theorem markov_mix_continuous (t s : ℝ≥0) {A : Set (Paths Z)}
    (hA : MeasurableSet[mixFiltration R.law v t] A) (b : C(Z, ℝ)) :
    ∫ w in A, b (eval (t+s) w) ∂law R v =
      ∫ w in A, act (R.transition s) b (eval t w) ∂law R v := by
  obtain ⟨B, hB, hAB⟩ := (measurableSet_completedAt_iff _ t _).mp hA
  have hmB := OrdinaryMarkov.past_le t _ hB
  have he : A =ᵐ[law R v] B := hAB
  have h₁ := b.continuous.measurable.comp (measurable_eval (t+s))
  have h₂ := (measurable_act (R.transition s) b.continuous.measurable).comp (measurable_eval t)
  change ∫ w in A, ((⇑b) ∘ eval (t+s)) w ∂law R v =
    ∫ w in A, (act (R.transition s) b ∘ eval t) w ∂law R v
  rw [setIntegral_congr_set he, setIntegral_congr_set he,
    setIntegral_complete _ hmB h₁, setIntegral_complete _ hmB h₂,
    ← integral_indicator hmB, ← integral_indicator hmB]
  rw [integral_mix v (h₁.indicator hmB) (C := ‖b‖) (fun w => by
      by_cases hw : w ∈ B
      · rw [indicator_of_mem hw]
        exact b.norm_coe_le_norm _
      · simp [hw]),
    integral_mix v (h₂.indicator hmB) (C := ‖b‖) (fun w => by
      by_cases hw : w ∈ B
      · rw [indicator_of_mem hw]
        exact norm_act _ b _
      · simp [hw])]
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [integral_indicator hmB, integral_indicator hmB]
    have h := RealizationShift.markov_future R x t hB
      (b.continuous.measurable.comp (measurable_eval s)) ⟨‖b‖, fun _ => b.norm_coe_le_norm _⟩
    simpa only [Function.comp_apply, ShiftMarkov.eval_shift, act, R.transition_apply,
      integral_map (measurable_eval s).aemeasurable b.continuous.measurable.aestronglyMeasurable]
      using h

private theorem exists_right_seq (t : ℝ≥0) :
    ∃ r : ℕ → ℚ≥0, Tendsto (fun n => (r n : ℝ≥0)) atTop (𝓝[>] t) := by
  let _ := RationalUpcrossings.right_neBot t
  have : (RationalUpcrossings.right t).IsCountablyGenerated := by unfold RationalUpcrossings.right; infer_instance
  obtain ⟨r, hr⟩ := Filter.exists_seq_tendsto (RationalUpcrossings.right t)
  exact ⟨r, tendsto_comap.comp hr⟩

private theorem add_right_limit {r : ℕ → ℝ≥0} {t : ℝ≥0}
    (hr : Tendsto r atTop (𝓝[>] t)) (s : ℝ≥0) :
    Tendsto (fun n => r n+s) atTop (𝓝[>] (t+s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(hr.mono_right nhdsWithin_le_nhds).add_const s, ?_⟩
  exact (hr.eventually (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)).mono fun _ h => add_lt_add_left h s

private theorem bounded_eq_of_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {g h : Ω → Z} (hg : Measurable g) (hh : Measurable h)
    (K : Kernel Z Z) [IsMarkovKernel K]
    (he : ∀ b : C(Z, ℝ), (∫ w, b (g w) ∂μ) = ∫ w, act K b (h w) ∂μ) :
    μ.map g = K ∘ₘ μ.map h := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro b
  change (∫ z, b.toContinuousMap z ∂μ.map g) = ∫ z, b.toContinuousMap z ∂(K ∘ₘ μ.map h)
  have hb := b.toContinuousMap.continuous.measurable
  have hi : Integrable b.toContinuousMap (K ∘ₘ μ.map h) :=
    Integrable.of_bound hb.aestronglyMeasurable ‖b.toContinuousMap‖ (.of_forall b.toContinuousMap.norm_coe_le_norm)
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [integral_map hg.aemeasurable hb.aestronglyMeasurable, Kernel.integral_comp hi]
  change (∫ w, b.toContinuousMap (g w) ∂μ) = ∫ z, act K b.toContinuousMap z ∂μ.map h
  rw [integral_map hh.aemeasurable (measurable_act K hb).aestronglyMeasurable]
  exact he _

private theorem measure_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A : Set Ω} (_hA : MeasurableSet A) {g h : Ω → Z}
    (hg : Measurable g) (hh : Measurable h) (K : Kernel Z Z) [IsMarkovKernel K]
    (he : ∀ b : C(Z, ℝ), (∫ w in A, b (g w) ∂μ) = ∫ w in A, act K b (h w) ∂μ)
    {B : Set Z} (hB : MeasurableSet B) :
    μ (A ∩ g ⁻¹' B) = ∫⁻ w in A, K (h w) B ∂μ := by
  have e := congrArg (fun M : Measure Z => M B) (bounded_eq_of_continuous (μ.restrict A) hg hh K he)
  change ((μ.restrict A).map g) B = ((μ.restrict A).map h).bind K B at e
  rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB), inter_comm, Measure.bind_apply hB K.aemeasurable,
    lintegral_map (K.measurable_coe hB) hh] at e
  exact e

omit [CompactSpace Z] in
private theorem measurable_time_eval {u : Paths Z → ℝ≥0}
    (hu : Measurable[fixedAmbient (Mix R.law v)] u) :
    Measurable[fixedAmbient (Mix R.law v)] (fun w => eval (u w) w) := by
  let _ := fixedAmbient (Mix R.law v)
  exact (measurable_uncurry_of_progressive (progressive_eval_mix R.law v)).comp
    (hu.prodMk measurable_id)

private theorem limit_times (A : Set (Paths Z)) {u : ℕ → Paths Z → ℝ≥0} {t : Paths Z → ℝ≥0}
    (hu : ∀ n, Measurable[fixedAmbient (Mix R.law v)] (u n))
    (_ht : Measurable[fixedAmbient (Mix R.law v)] t)
    (hlim : ∀ᵐ w ∂(law R v).restrict A, Tendsto (fun n => u n w) atTop (𝓝[>] t w))
    (q : ℚ≥0) (b : C(Z, ℝ))
    (heq : ∀ᶠ n in atTop,
      (∫ w in A, b (eval (u n w+(q : ℝ≥0)) w) ∂law R v) =
        ∫ w in A, act (R.transition (q : ℝ≥0)) b (eval (u n w) w) ∂law R v) :
    ∫ w in A, b (eval (t w+(q : ℝ≥0)) w) ∂law R v =
      ∫ w in A, act (R.transition (q : ℝ≥0)) b (eval (t w) w) ∂law R v := by
  let _ := fixedAmbient (Mix R.law v)
  have h₁ : Tendsto (fun n => ∫ w in A, b (eval (u n w+(q : ℝ≥0)) w) ∂law R v)
      atTop (𝓝 (∫ w in A, b (eval (t w+(q : ℝ≥0)) w) ∂law R v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖)
    · exact .of_forall fun n => (b.continuous.measurable.comp
        (measurable_time_eval R v ((hu n).add_const _))).aestronglyMeasurable
    · exact .of_forall fun _ => .of_forall fun _ => b.norm_coe_le_norm _
    · exact integrable_const _
    · filter_upwards [hlim] with w hw
      exact (b.continuous.tendsto _).comp
        ((w.property.1 _).tendsto.comp (add_right_limit hw _))
  have h₂ : Tendsto (fun n => ∫ w in A, act (R.transition (q : ℝ≥0)) b (eval (u n w) w) ∂law R v)
      atTop (𝓝 (∫ w in A, act (R.transition (q : ℝ≥0)) b (eval (t w) w) ∂law R v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖)
    · exact .of_forall fun n => ((measurable_act _ b.continuous.measurable).comp
        (measurable_time_eval R v (hu n))).aestronglyMeasurable
    · exact .of_forall fun _ => .of_forall fun _ => norm_act _ b _
    · exact integrable_const _
    · have hgood : ∀ᵐ w ∂law R v, w ∈ RealizedContinuity.continuityEvent R :=
        RealizedContinuity.ae_mem_continuityEvent_bind R (v : Measure Z)
      filter_upwards [hlim, ae_restrict_of_ae hgood] with w hw hg
      exact (RealizedContinuity.transition_act_right R hg (t w) q b).comp hw
  exact tendsto_nhds_unique (h₁.congr' heq) h₂

private theorem all_lags (A : Set (Paths Z)) {t : Paths Z → ℝ≥0}
    (ht : Measurable[fixedAmbient (Mix R.law v)] t) (s : ℝ≥0) (b : C(Z, ℝ))
    (heq : ∀ q : ℚ≥0,
      (∫ w in A, b (eval (t w+(q : ℝ≥0)) w) ∂law R v) =
        ∫ w in A, act (R.transition (q : ℝ≥0)) b (eval (t w) w) ∂law R v) :
    ∫ w in A, b (eval (t w+s) w) ∂law R v =
      ∫ w in A, act (R.transition s) b (eval (t w) w) ∂law R v := by
  let _ := fixedAmbient (Mix R.law v)
  obtain ⟨q, hq⟩ := exists_right_seq s
  have h₁ : Tendsto (fun n => ∫ w in A, b (eval (t w+(q n : ℝ≥0)) w) ∂law R v)
      atTop (𝓝 (∫ w in A, b (eval (t w+s) w) ∂law R v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖)
    · exact .of_forall fun n => (b.continuous.measurable.comp
        (measurable_time_eval R v (ht.add_const _))).aestronglyMeasurable
    · exact .of_forall fun _ => .of_forall fun _ => b.norm_coe_le_norm _
    · exact integrable_const _
    · exact .of_forall fun w => (b.continuous.tendsto _).comp
        ((w.property.1 _).tendsto.comp (by
          simpa only [add_comm] using add_right_limit hq (t w)))
  have h₂ : Tendsto (fun n => ∫ w in A, act (R.transition (q n : ℝ≥0)) b (eval (t w) w) ∂law R v)
      atTop (𝓝 (∫ w in A, act (R.transition s) b (eval (t w) w) ∂law R v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖)
    · exact .of_forall fun n => ((measurable_act _ b.continuous.measurable).comp
        (measurable_time_eval R v ht)).aestronglyMeasurable
    · exact .of_forall fun _ => .of_forall fun _ => norm_act _ b _
    · exact integrable_const _
    · exact .of_forall fun w =>
        (RealizedContinuity.transition_act_lag_right R (eval (t w) w) s b).comp hq
  exact tendsto_nhds_unique (h₁.congr' (.of_forall fun n => heq (q n))) h₂

private abbrev DeterministicAt
    (F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v))) : Prop :=
  ∀ (t s : ℝ≥0) (A : Set (Paths Z)), MeasurableSet[F t] A → ∀ b : C(Z, ℝ),
    ∫ w in A, b (eval (t+s) w) ∂law R v =
      ∫ w in A, act (R.transition s) b (eval t w) ∂law R v

private theorem deterministic_rightCont :
    DeterministicAt R v (mixFiltration R.law v).rightCont := by
  intro t s A hA b
  have happly : ∀ r > t, MeasurableSet[mixFiltration R.law v r] A := by
    rw [Filtration.rightCont_eq] at hA
    exact fun r hr => MeasurableSpace.measurableSet_iInf.mp
      (MeasurableSpace.measurableSet_iInf.mp hA r) hr
  refine all_lags R v A measurable_const s b fun q => ?_
  obtain ⟨r, hr⟩ := exists_right_seq t
  exact limit_times R v A (u := fun n _ => (r n : ℝ≥0)) (fun _ => measurable_const)
    measurable_const (.of_forall fun _ => hr) q b
    ((hr.eventually eventually_mem_nhdsWithin).mono
      fun n hn => markov_mix_continuous R v _ _ (happly _ hn) b)

private theorem dyadic_integral
    {F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v))}
    (hraw : ∀ t, past (Z := Z) t ≤ F t) (hdet : DeterministicAt R v F)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) {A : Set (Paths Z)}
    (hA : StoppedEvent (fixedAmbient (Mix R.law v)) F τ A)
    (n : ℕ) (s : ℝ≥0) (b : C(Z, ℝ)) :
    ∫ w in A ∩ {w | τ w < ⊤}, b (atStop (dyadicStop τ n) s w) ∂law R v =
      ∫ w in A ∩ {w | τ w < ⊤}, act (R.transition s) b (atStop (dyadicStop τ n) 0 w) ∂law R v := by
  let _ := fixedAmbient (Mix R.law v)
  let I := {t : ℝ≥0 // (↑t : WithTop ℝ≥0) ∈ range (dyadicStop τ n)}
  have hI : Countable I := by
    exact ((dyadicStop_countable τ n).preimage (WithTop.coe_injective)).to_subtype
  let U (t : I) : Set (Paths Z) := A ∩ {w | dyadicStop τ n w = ↑t.val}
  have hU (t : I) : MeasurableSet (U t) :=
    F.le _ _ (hA.on_dyadic_eq hτ n t.val)
  have hd : Pairwise (Disjoint on U) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun w hi hj => hij (Subtype.ext (WithTop.coe_injective ?_))
    exact hi.2.symm.trans hj.2
  have he : A ∩ {w | τ w < ⊤} = ⋃ t : I, U t := by
    ext w
    constructor
    · rintro ⟨hw, hfin⟩
      obtain ⟨t, et⟩ := WithTop.ne_top_iff_exists.mp (dyadicStop_finite n w hfin).2.ne
      exact mem_iUnion.mpr ⟨⟨t, ⟨w, et.symm⟩⟩, hw, et.symm⟩
    · intro hw
      obtain ⟨t, ha, ht⟩ := mem_iUnion.mp hw
      exact ⟨ha, lt_top_iff_ne_top.mpr fun e =>
        WithTop.coe_ne_top (ht.symm.trans ((dyadicStop_eq_top_iff n w).mpr e))⟩
  have hp := progressive_eval hraw
  have hstop := dyadicStop_isStoppingTime hτ n
  have h₁ := (b.continuous.measurable.comp (measurable_valueAtStop hp hstop s))
  have h₂ := (measurable_act (R.transition s) b.continuous.measurable).comp
    (measurable_valueAtStop hp hstop 0)
  have hfi : Integrable (fun w => b (atStop (dyadicStop τ n) s w)) (law R v) :=
    Integrable.of_bound h₁.aestronglyMeasurable ‖b‖ (.of_forall fun _ => b.norm_coe_le_norm _)
  have hgi : Integrable (fun w => act (R.transition s) b (atStop (dyadicStop τ n) 0 w)) (law R v) :=
    Integrable.of_bound h₂.aestronglyMeasurable ‖b‖ (.of_forall fun _ => norm_act _ b _)
  rw [he, integral_iUnion hU hd hfi.integrableOn, integral_iUnion hU hd hgi.integrableOn]
  apply tsum_congr
  intro t
  have hC := hdet t.val s (U t) (hA.on_dyadic_eq hτ n t.val) b
  refine (setIntegral_congr_fun (hU t) fun w hw => ?_).trans (hC.trans
    (setIntegral_congr_fun (hU t) fun w hw => ?_))
  · simp only [atStop, valueAtStop, (show dyadicStop τ n w = ↑t.val from hw.2), WithTop.untopD_coe]
  · simp only [atStop, valueAtStop, (show dyadicStop τ n w = ↑t.val from hw.2), WithTop.untopD_coe, add_zero]

private theorem strongAt_of_deterministic
    {F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v))}
    (hraw : ∀ t, past (Z := Z) t ≤ F t) (hdet : DeterministicAt R v F) :
    StrongAt (Mix R.law v) R.transition F := by
  intro τ hτ A hA s B hB
  let _ := fixedAmbient (Mix R.law v)
  let U := A ∩ {w | τ w < ⊤}
  have hmU : MeasurableSet U := hA.finite_ambient
  have hp := progressive_eval hraw
  refine measure_identity (law R v) hmU (measurable_valueAtStop hp hτ s)
    (measurable_valueAtStop hp hτ 0) (R.transition s) (fun b => ?_) hB
  have ht : Measurable (fun w => (τ w).untopD 0) := hτ.measurable'.untopD 0
  simp only [valueAtStop, add_zero]
  apply all_lags R v U ht s b
  intro q
  have hu n : Measurable (fun w => (dyadicStop τ n w).untopD 0) :=
    (dyadicStop_isStoppingTime hτ n).measurable'.untopD 0
  have hl : ∀ᵐ w ∂(law R v).restrict U, Tendsto (fun n => (dyadicStop τ n w).untopD 0)
      atTop (𝓝[>] (τ w).untopD 0) :=
    (ae_restrict_mem hmU).mono fun w hw => dyadicStop_tendsto_right w hw.2
  exact limit_times R v U hu ht hl q b (.of_forall fun n => by
    simpa only [atStop, valueAtStop, add_zero] using dyadic_integral R v hraw hdet hτ hA n (q : ℝ≥0) b)

/-- The stopped single-coordinate identity on each completed mixture. -/
theorem strongAt_mix : StrongAt (Mix R.law v) R.transition (mixFiltration R.law v) :=
  strongAt_of_deterministic R v (past_le_completedAt _)
    (fun t s _ hA b => markov_mix_continuous R v t s hA b)

theorem strongAt_universal (τ : Paths Z → WithTop ℝ≥0)
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (A : Set (Paths Z))
    (hA : StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A)
    (s : ℝ≥0) (B : Set Z) (hB : MeasurableSet B) :
    (Mix R.law v).completion ((A ∩ {w | τ w < ⊤}) ∩ ((atStop τ s) ⁻¹' B)) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.transition s (atStop τ 0 w) B ∂(Mix R.law v).completion :=
  strongAt_mix R v τ (isStoppingTime_mix_of_universal _ _ hτ) A
    (stoppedEvent_mix_of_universal _ _ hA) s B hB

section WholeFuture

variable {F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v))}
variable (hraw : ∀ t, past (Z := Z) t ≤ F t)

include hraw in
omit [CompactSpace Z] in
private theorem stopped_lintegral (hstrong : StrongAt (Mix R.law v) R.transition F)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) {A : Set (Paths Z)}
    (hA : StoppedEvent (fixedAmbient (Mix R.law v)) F τ A)
    (s : ℝ≥0) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in A ∩ {w | τ w < ⊤}, g (atStop τ s w) ∂law R v =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, (∫⁻ z, g z ∂(R.transition s (atStop τ 0 w))) ∂law R v := by
  let _ := fixedAmbient (Mix R.law v)
  let M := (law R v).restrict (A ∩ {w | τ w < ⊤})
  have h₀ := measurable_valueAtStop (progressive_eval hraw) hτ 0
  have hs := measurable_valueAtStop (progressive_eval hraw) hτ s
  have he : M.map (atStop τ s) = (M.map (atStop τ 0)).bind (R.transition s) := by
    ext B hB
    rw [Measure.map_apply hs hB, Measure.restrict_apply (hs hB), inter_comm,
      Measure.bind_apply hB (Kernel.aemeasurable _),
      lintegral_map ((R.transition s).measurable_coe hB) h₀]
    exact hstrong τ hτ A hA s B hB
  calc
    _ = ∫⁻ z, g z ∂M.map (atStop τ s) := (lintegral_map hg hs).symm
    _ = _ := by
      rw [he, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
        lintegral_map hg.lintegral_kernel h₀]

omit [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
private theorem stop_add_const {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (d : ℝ≥0) : IsStoppingTime F (fun w => τ w + ↑d) := by
  intro t
  by_cases ht : d ≤ t
  · have hset : {w | τ w + (↑d : WithTop ℝ≥0) ≤ ↑t} = {w | τ w ≤ ↑(t-d)} := by
      ext w
      cases e : τ w
      · simp only [mem_ofPred_eq, e, WithTop.top_add, WithTop.top_le_iff, WithTop.coe_ne_top]
      · simp only [mem_ofPred_eq, e, ← WithTop.coe_add, WithTop.coe_le_coe]
        exact le_tsub_iff_right ht |>.symm
    rw [hset]
    exact F.mono tsub_le_self _ (hτ (t-d))
  · have hset : {w | τ w + (↑d : WithTop ℝ≥0) ≤ ↑t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      apply ht
      have h : τ w + (↑d : WithTop ℝ≥0) ≤ ↑t := hw
      cases e : τ w with
      | top => simp only [e, WithTop.top_add, WithTop.top_le_iff, WithTop.coe_ne_top] at h
      | coe u =>
        rw [e, ← WithTop.coe_add, WithTop.coe_le_coe] at h
        exact (le_add_of_nonneg_left (show 0 ≤ u from zero_le)).trans h
    rw [hset]
    exact @MeasurableSet.empty _ (F t)

private abbrev stoppedShift (τ : Paths Z → WithTop ℝ≥0) (w : Paths Z) :=
  shift ((τ w).untopD 0) w

omit [CompactSpace Z] in
include hraw in
private theorem stopped_insert {τ : Paths Z → WithTop ℝ≥0}
    (hstrong : StrongAt (Mix R.law v) R.transition F)
    (hτ : IsStoppingTime F τ) {A : Set (Paths Z)}
    (hA : StoppedEvent (fixedAmbient (Mix R.law v)) F τ A)
    (d : ℝ≥0) {B : Set Z} (hB : MeasurableSet B)
    {C : Set (Paths Z)} (hC : MeasurableSet C)
    (ih : ∀ (σ : Paths Z → WithTop ℝ≥0), IsStoppingTime F σ →
      ∀ E, StoppedEvent (fixedAmbient (Mix R.law v)) F σ E →
      law R v ((E ∩ {w | σ w < ⊤}) ∩ stoppedShift σ ⁻¹' C) =
        ∫⁻ w in E ∩ {w | σ w < ⊤}, R.law (atStop σ 0 w) C ∂law R v) :
    law R v ((A ∩ {w | τ w < ⊤}) ∩
      stoppedShift τ ⁻¹' (eval d ⁻¹' B ∩ shift d ⁻¹' C)) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.law (atStop τ 0 w)
        (eval d ⁻¹' B ∩ shift d ⁻¹' C) ∂law R v := by
  let _ := fixedAmbient (Mix R.law v)
  let σ (w : Paths Z) := τ w + (↑d : WithTop ℝ≥0)
  have hσ : IsStoppingTime F σ := stop_add_const R v hτ d
  have hle w : τ w ≤ σ w := le_add_of_nonneg_right (show (0 : WithTop ℝ≥0) ≤ ↑d from WithTop.coe_le_coe.mpr zero_le)
  have hfin w : σ w < ⊤ ↔ τ w < ⊤ := by
    cases h : τ w with
    | top => simp only [σ, h, WithTop.top_add, lt_self_iff_false]
    | coe t => simp only [σ, h, ← WithTop.coe_add, WithTop.coe_lt_top]
  have htime w (hw : τ w < ⊤) : (σ w).untopD 0 = (τ w).untopD 0 + d := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hw.ne
    simp only [σ, ← ht, ← WithTop.coe_add, WithTop.untopD_coe]
  have hAσ : StoppedEvent (fixedAmbient (Mix R.law v)) F σ A := by
    refine ⟨hA.1, fun t => ?_⟩
    have he : A ∩ {w | σ w ≤ ↑t} =
        (A ∩ {w | τ w ≤ ↑t}) ∩ {w | σ w ≤ ↑t} := by
      ext w
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1, (hle w).trans h.2⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
    exact (hA.2 t).inter (hσ t)
  let E := A ∩ atStop σ 0 ⁻¹' B
  have hBσ := stoppedEvent_valueAtStop (progressive_eval hraw) hσ hB
  have hEσ : StoppedEvent (fixedAmbient (Mix R.law v)) F σ E := by
    refine ⟨hA.1.inter hBσ.1, fun t => ?_⟩
    have he : E ∩ {w | σ w ≤ ↑t} =
        (A ∩ {w | σ w ≤ ↑t}) ∩ (atStop σ 0 ⁻¹' B ∩ {w | σ w ≤ ↑t}) := by
      ext w
      simp [E, and_assoc, and_left_comm]
    rw [he]
    exact (hAσ.2 t).inter (hBσ.2 t)
  let g : Z → ℝ≥0∞ := fun z => R.law z C
  have hg : Measurable g := R.law.measurable_coe hC
  have hrow (z : Z) : R.law z (eval d ⁻¹' B ∩ shift d ⁻¹' C) =
      ∫⁻ y, B.indicator g y ∂(R.transition d z) := by
    have hp : Measurable[past (Z := Z) d] (eval d) :=
      Measurable.of_comap_le (le_iSup
        (fun u : {u : ℝ≥0 // u ≤ d} => MeasurableSpace.comap (eval (Z := Z) u.val) inferInstance)
        ⟨d, le_rfl⟩)
    rw [RealizationShift.markov_future_set R z d (hp hB) hC,
      lintegral_indicator hB, R.transition_apply,
      @setLIntegral_map (Paths Z) Z Subtype.instMeasurableSpace _ (R.law z)
        g (eval d) B hB hg (measurable_eval d)]
  have hpre : (A ∩ {w | τ w < ⊤}) ∩
      stoppedShift τ ⁻¹' (eval d ⁻¹' B ∩ shift d ⁻¹' C) =
      (E ∩ {w | σ w < ⊤}) ∩ stoppedShift σ ⁻¹' C := by
    ext w
    have hprew (hw : τ w < ⊤) : atStop σ 0 w = atStop τ d w := by
      simp only [valueAtStop, add_zero, htime w hw]
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E, hfin, stoppedShift, eval_shift]
    constructor
    · rintro ⟨⟨ha, hf⟩, hb, hc⟩
      refine ⟨⟨⟨ha, ?_⟩, hf⟩, ?_⟩
      · simpa only [hprew hf, valueAtStop] using hb
      · simpa only [shift_add, htime w hf, add_comm d] using hc
    · rintro ⟨⟨⟨ha, hb⟩, hf⟩, hc⟩
      refine ⟨⟨ha, hf⟩, ?_, ?_⟩
      · simpa only [hprew hf, valueAtStop] using hb
      · simpa only [shift_add, htime w hf, add_comm d] using hc
  have hmfin : MeasurableSet (A ∩ {w | τ w < ⊤}) := hA.finite_ambient
  have hme := measurable_valueAtStop (progressive_eval hraw) hτ d hB
  have he : E ∩ {w | σ w < ⊤} =
      (atStop τ d ⁻¹' B) ∩ (A ∩ {w | τ w < ⊤}) := by
    ext w
    simp only [E, mem_inter_iff, mem_preimage, mem_ofPred_eq, hfin]
    by_cases hf : τ w < ⊤
    · simp [hf, valueAtStop, htime w hf, and_comm]
    · simp [hf]
  rw [hpre, ih σ hσ E hEσ, he]
  simp_rw [hrow]
  calc
    _ = ∫⁻ w in atStop τ d ⁻¹' B ∩ (A ∩ {w | τ w < ⊤}), g (atStop τ d w) ∂law R v := by
      apply setLIntegral_congr_fun (hme.inter hmfin)
      intro w hw
      simp only [g, valueAtStop, add_zero, htime w hw.2.2]
    _ = ∫⁻ w in A ∩ {w | τ w < ⊤}, B.indicator g (atStop τ d w) ∂law R v := by
      have hi : (fun w : Paths Z => B.indicator g (atStop τ d w)) =
          (atStop τ d ⁻¹' B).indicator (fun w => g (atStop τ d w)) := by
        ext w
        by_cases hw : atStop τ d w ∈ B <;> simp [hw]
      rw [hi, lintegral_indicator hme, Measure.restrict_restrict hme]
    _ = _ := stopped_lintegral R v hraw hstrong hτ hA d (hg.indicator hB)

private def cylinder (base : ℝ≥0) (I : Finset ℝ≥0) (B : ℝ≥0 → Set Z) : Set (Paths Z) :=
  {w | ∀ r ∈ I, eval (r - base) w ∈ B r}

omit [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
private theorem measurableSet_cylinder (base : ℝ≥0) (I : Finset ℝ≥0) {B : ℝ≥0 → Set Z}
    (hB : ∀ r, MeasurableSet (B r)) :
    MeasurableSet (cylinder base I B) := by
  let C (r : I) : Set (Paths Z) := eval (r.val - base) ⁻¹' B r.val
  have he : cylinder base I B = ⋂ r : I, C r := by
    ext w
    simp [cylinder, C]
  rw [he]
  exact MeasurableSet.iInter (fun r => OrdinaryMarkov.measurable_eval _ (hB r.val))

omit [MeasurableSpace Z] [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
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

omit [CompactSpace Z] in
include hraw in
private theorem stopped_cylinder (hstrong : StrongAt (Mix R.law v) R.transition F)
    (I : Finset ℝ≥0) (B : ℝ≥0 → Set Z) (hB : ∀ r, MeasurableSet (B r))
    (base : ℝ≥0) (hbase : ∀ r ∈ I, base ≤ r)
    (τ : Paths Z → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (A : Set (Paths Z)) (hA : StoppedEvent (fixedAmbient (Mix R.law v)) F τ A) :
    law R v ((A ∩ {w | τ w < ⊤}) ∩ stoppedShift τ ⁻¹' cylinder base I B) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.law (atStop τ 0 w) (cylinder base I B) ∂law R v := by
  classical
  let _ := fixedAmbient (Mix R.law v)
  revert base τ A
  refine Finset.strongInductionOn I ?_
  intro I ih base hbase τ hτ A hA
  rcases I.eq_empty_or_nonempty with rfl | hn
  · have he : cylinder base ∅ B = univ := by ext w; simp [cylinder]
    simp [he]
  · let d := I.min' hn
    have hd : d ∈ I := I.min'_mem hn
    have hmin (r : ℝ≥0) (hr : r ∈ I) : d ≤ r := I.min'_le r hr
    rw [cylinder_split hd hmin (hbase d hd)]
    exact stopped_insert R v hraw hstrong hτ hA (d-base) (hB d)
      (measurableSet_cylinder d _ hB)
      (ih (I.erase d) (Finset.erase_ssubset hd) d
        (fun r hr => hmin r (Finset.mem_of_mem_erase hr)))

omit [CompactSpace Z] in
include hraw in
private theorem wholeAt_of_strong (hstrong : StrongAt (Mix R.law v) R.transition F) :
    WholeAt (Mix R.law v) R.law shift F := by
  let _ := fixedAmbient (Mix R.law v)
  intro τ hτ A hA C hC
  let U := A ∩ {w | τ w < ⊤}
  let M := (law R v).restrict U
  let μ : Measure[Subtype.instMeasurableSpace] (Paths Z) :=
    @Measure.map _ _ (fixedAmbient (Mix R.law v)) Subtype.instMeasurableSpace (stoppedShift τ) M
  let ν : Measure[Subtype.instMeasurableSpace] (Paths Z) := (M.map (atStop τ 0)).bind R.law
  have hm := measurable_cadlag_shift_atStop hraw hτ
  have h₀ := measurable_valueAtStop (progressive_eval hraw) hτ 0
  let family : Set (Set (ℝ≥0 → Z)) :=
    squareCylinders (fun _ : ℝ≥0 => {B : Set Z | MeasurableSet B})
  let pre (B : Set (ℝ≥0 → Z)) : Set (Paths Z) := Subtype.val ⁻¹' B
  have hgen : (Subtype.instMeasurableSpace : MeasurableSpace (Paths Z)) =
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
  let hcalc (C : Set (Paths Z)) (hC : MeasurableSet[Subtype.instMeasurableSpace] C) :
      (μ C = ν C) ↔
      law R v (U ∩ stoppedShift τ ⁻¹' C) =
        ∫⁻ w in U, R.law (atStop τ 0 w) C ∂law R v := by
    simp only [μ, ν, Measure.map_apply hm hC, Measure.restrict_apply (hm hC),
      inter_comm (stoppedShift τ ⁻¹' C) U, Measure.bind_apply hC R.law.aemeasurable,
      lintegral_map (R.law.measurable_coe hC) h₀, M]
  have he : μ = ν := by
    let _ : @IsFiniteMeasure _ Subtype.instMeasurableSpace μ := by
      constructor
      have eqVol : μ univ = M univ :=
        (Measure.map_apply hm (@MeasurableSet.univ _ Subtype.instMeasurableSpace)).trans
          (congrArg M (preimage_univ : stoppedShift τ ⁻¹' univ = univ))
      rw [eqVol]
      exact measure_lt_top M _
    let _ : @IsFiniteMeasure _ Subtype.instMeasurableSpace ν := inferInstance
    let _ : MeasurableSpace (Paths Z) := Subtype.instMeasurableSpace
    refine ext_of_generate_finite _ hgen hpi ?_ ?_
    · rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
      have hB' (r : ℝ≥0) : MeasurableSet (B r) := hB r (mem_univ r)
      have hc : pre ((I : Set ℝ≥0).pi B) = cylinder 0 I B := by
        ext w
        simp [pre, cylinder, eval, Set.mem_pi]
      rw [hc, hcalc _ (measurableSet_cylinder 0 I hB')]
      exact stopped_cylinder R v hraw hstrong I B hB' 0 (fun _ _ => zero_le) τ hτ A hA
    · rw [hcalc _ MeasurableSet.univ]
      simp
  exact (hcalc C hC).mp (congrArg (fun μ : Measure[Subtype.instMeasurableSpace] (Paths Z) => μ C) he)

end WholeFuture

/-- The stopped whole-future identity with the same path kernel as the realization. -/
theorem wholeAt_mix : WholeAt (Mix R.law v) R.law shift (mixFiltration R.law v) :=
  wholeAt_of_strong R v (past_le_completedAt _) (strongAt_mix R v)

theorem wholeAt_universal (τ : Paths Z → WithTop ℝ≥0)
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (A : Set (Paths Z))
    (hA : StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A)
    (C : Set (Paths Z)) (hC : MeasurableSet C) :
    (Mix R.law v).completion ((A ∩ {w | τ w < ⊤}) ∩ {w | shift ((τ w).untopD 0) w ∈ C}) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.law (atStop τ 0 w) C ∂(Mix R.law v).completion :=
  wholeAt_mix R v τ (isStoppingTime_mix_of_universal _ _ hτ) A
    (stoppedEvent_mix_of_universal _ _ hA) C hC

/-- The universal-filtration identity written intrinsically on its trimmed ambient law. -/
theorem strongAt_universalLaw (τ : Paths Z → WithTop ℝ≥0)
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (A : Set (Paths Z))
    (hA : StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A)
    (s : ℝ≥0) (B : Set Z) (hB : MeasurableSet B) :
    universalLaw R.law v ((A ∩ {w | τ w < ⊤}) ∩ (atStop τ s ⁻¹' B)) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.transition s (atStop τ 0 w) B ∂universalLaw R.law v := by
  have hU := hA.finite_ambient
  have hm := measurable_valueAtStop (progressive_eval_universal R.law) hτ
  have hf : Measurable[universalAmbient R.law]
      (fun w => R.transition s (atStop τ 0 w) B) := ((R.transition s).measurable_coe hB).comp (hm 0)
  rw [universalLaw_apply _ _ (hU.inter (hm s hB)),
    setLIntegral_universalLaw_eq _ _ hU hf, ← completedLaw_apply (Mix R.law v)]
  exact strongAt_universal R v τ hτ A hA s B hB

/-- Whole-future strong Markov intrinsically on the universal ambient law. -/
theorem wholeAt_universalLaw (τ : Paths Z → WithTop ℝ≥0)
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (A : Set (Paths Z))
    (hA : StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A)
    (C : Set (Paths Z)) (hC : MeasurableSet C) :
    universalLaw R.law v ((A ∩ {w | τ w < ⊤}) ∩
      {w | shift ((τ w).untopD 0) w ∈ C}) =
      ∫⁻ w in A ∩ {w | τ w < ⊤}, R.law (atStop τ 0 w) C ∂universalLaw R.law v := by
  have hU := hA.finite_ambient
  have hm := measurable_valueAtStop (progressive_eval_universal R.law) hτ 0
  have hs := measurable_cadlag_shift_atStop (past_le_universalAt R.law) hτ
  have hf : Measurable[universalAmbient R.law] (fun w => R.law (atStop τ 0 w) C) :=
    (R.law.measurable_coe hC).comp hm
  change universalLaw R.law v ((A ∩ {w | τ w < ⊤}) ∩ stoppedShift τ ⁻¹' C) = _
  rw [universalLaw_apply _ _ (hU.inter (hs hC)),
    setLIntegral_universalLaw_eq _ _ hU hf, ← completedLaw_apply (Mix R.law v)]
  exact wholeAt_universal R v τ hτ A hA C hC

section RightContinuity

private def pastFuture (t : ℝ≥0) : Set (Set (Paths Z)) :=
  {C | ∃ B, MeasurableSet[past t] B ∧
    ∃ U, MeasurableSet U ∧ C = B ∩ shift t ⁻¹' U}

omit [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
private theorem pastFuture_pi (t : ℝ≥0) : IsPiSystem (pastFuture (Z := Z) t) := by
  rintro _ ⟨B, hB, U, hU, rfl⟩ _ ⟨B', hB', U', hU', rfl⟩ _
  exact ⟨B ∩ B', hB.inter hB', U ∩ U', hU.inter hU', by
    ext w
    simp [and_assoc, and_left_comm]⟩

omit [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
private theorem pastFuture_generate (t : ℝ≥0) :
    Subtype.instMeasurableSpace = MeasurableSpace.generateFrom (pastFuture (Z := Z) t) := by
  apply le_antisymm
  · have he : (⨆ s, past (Z := Z) s) = Subtype.instMeasurableSpace := iSup_past_eq
    rw [← he]
    simp only [past]
    refine iSup_le fun s => iSup_le fun u => ?_
    rintro C ⟨B, hB, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    by_cases hu : u.val ≤ t
    · refine ⟨eval u.val ⁻¹' B, ?_, univ, MeasurableSet.univ, by simp⟩
      exact (le_iSup (fun v : {v : ℝ≥0 // v ≤ t} =>
        MeasurableSpace.comap (eval (Z := Z) v.val) inferInstance)
        ⟨u.val, hu⟩) _ ⟨B, hB, rfl⟩
    · refine ⟨univ, @MeasurableSet.univ _ (past t), eval (u.val-t) ⁻¹' B,
        measurable_eval _ hB, ?_⟩
      ext w
      simp [eval_shift, add_tsub_cancel_of_le (le_of_not_ge hu)]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨B, hB, U, hU, rfl⟩
    exact (OrdinaryMarkov.past_le t _ hB).inter (measurable_shift t hU)

private theorem integral_mul_condExp_aux {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    {m₁ : MeasurableSpace Ω} (hm : m₁ ≤ m₀)
    (hf : Measurable[m₁] f) (hg : Integrable g μ) (C : ℝ)
    (hbd : ∀ᵐ w ∂μ, ‖f w‖ ≤ C) :
    ∫ w, f w * g w ∂μ = ∫ w, f w * (μ[g|m₁]) w ∂μ :=
  (integral_condExp (f := f * g) hm).symm.trans
    (integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hm hf.stronglyMeasurable hg C hbd))

omit [CompactSpace Z] in
private theorem eq_condExp_indicator_of_whole
    {F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v))}
    (hraw : ∀ t, past (Z := Z) t ≤ F t) (hwhole : WholeAt (Mix R.law v) R.law shift F)
    (t : ℝ≥0) {B : Set (Paths Z)} (hB : MeasurableSet[past t] B)
    {U : Set (Paths Z)} (hU : MeasurableSet U) :
    (B.indicator fun w => (R.law (eval t w) U).toReal) =ᵐ[law R v]
      (law R v)[(B ∩ shift t ⁻¹' U).indicator (fun _ => (1 : ℝ))|F t] := by
  let _ := fixedAmbient (Mix R.law v)
  let f := B.indicator fun w => R.law (eval t w) U
  let C := B ∩ shift t ⁻¹' U
  have hp : Measurable[F t] (eval t : Paths Z → Z) := (progressive_eval hraw).adapted t
  have hf : Measurable[F t] f :=
    ((R.law.measurable_coe hU).comp hp).indicator (hraw t _ hB)
  have hC : MeasurableSet C :=
    raw_le_fixedAmbient _ _ ((OrdinaryMarkov.past_le t _ hB).inter (measurable_shift t hU))
  have hf' : Measurable[F t] (fun w => (f w).toReal) := hf.ennreal_toReal
  have hbd w : f w ≤ 1 := by
    by_cases hw : w ∈ B
    · change B.indicator (fun y => R.law (eval t y) U) w ≤ 1
      rw [indicator_of_mem hw]
      exact prob_le_one
    · simp [f, hw]
  have hto w : (f w).toReal = B.indicator (fun w => (R.law (eval t w) U).toReal) w := by
    by_cases hw : w ∈ B <;> simp [f, hw]
  have he : (fun w => (f w).toReal) =
      (B.indicator fun w => (R.law (eval t w) U).toReal) := funext hto
  rw [← he]
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t)
    ((integrable_const _).indicator hC) (fun E _ _ => ?_)
    (fun E hE _ => ?_) hf'.stronglyMeasurable.aestronglyMeasurable
  · exact (Integrable.of_bound (hf'.mono (F.le t) le_rfl).aestronglyMeasurable 1
      (.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono (by simp) (hbd w))).integrableOn
  · let τ : Paths Z → WithTop ℝ≥0 := fun _ => ↑t
    have hτ : IsStoppingTime F τ := isStoppingTime_const F _
    have hE' : StoppedEvent (fixedAmbient (Mix R.law v)) F τ (E ∩ B) := by
      have hEB := hE.inter (hraw t _ hB)
      refine ⟨F.le t _ hEB, fun r => ?_⟩
      by_cases hr : t ≤ r
      · have he : {w : Paths Z | τ w ≤ ↑r} = univ := eq_univ_of_forall fun _ =>
          WithTop.coe_le_coe.mpr hr
        rw [he, inter_univ]
        exact F.mono hr _ hEB
      · have he : {w : Paths Z | τ w ≤ ↑r} = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
          hr (WithTop.coe_le_coe.mp h)
        rw [he, inter_empty]
        exact @MeasurableSet.empty _ (F r)
    have h := hwhole τ hτ (E ∩ B) hE' U hU
    have he : law R v ((E ∩ B) ∩ shift t ⁻¹' U) =
        ∫⁻ w in E ∩ B, R.law (eval t w) U ∂law R v := by
      simp only [τ, atStop, valueAtStop, WithTop.untopD_coe, add_zero,
        WithTop.coe_lt_top, Set.ofPred_true] at h
      change law R v ((E ∩ B ∩ univ) ∩ shift t ⁻¹' U) =
        ∫⁻ w in E ∩ B ∩ univ, R.law (eval t w) U ∂law R v at h
      simpa only [inter_univ] using h
    rw [integral_toReal (hf.mono (F.le t) le_rfl).aemeasurable
      (.of_forall fun w => (hbd w).trans_lt ENNReal.one_lt_top),
      integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have hB' := F.le t _ (hraw t _ hB)
    rw [Measure.restrict_apply hC, lintegral_indicator hB', Measure.restrict_restrict hB',
      inter_comm B E]
    exact congrArg ENNReal.toReal (by simpa only [C, inter_assoc, inter_comm, inter_left_comm] using he.symm)

omit [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
private theorem measurableSet_past_of_condEq
    {t : ℝ≥0} {H : MeasurableSpace (Paths Z)}
    (htH : completedAt (Mix R.law v) t ≤ H) (hH : H ≤ fixedAmbient (Mix R.law v))
    (hcond : ∀ C ∈ pastFuture (Z := Z) t,
      (law R v)[C.indicator (fun _ => (1 : ℝ))|H] =ᵐ[law R v]
        (law R v)[C.indicator (fun _ => (1 : ℝ))|completedAt (Mix R.law v) t])
    {A : Set (Paths Z)} (hA : MeasurableSet[H] A) :
    MeasurableSet[completedAt (Mix R.law v) t] A := by
  let _ := fixedAmbient (Mix R.law v)
  let P := Mix R.law v
  let μ := law R v
  let F := completedAt P t
  let _ := fixedAmbient P
  have hF : F ≤ fixedAmbient P := htH.trans hH
  let f : Paths Z → ℝ := A.indicator 1
  let g := μ[f|F]
  have hmf : Measurable[H] f := measurable_const.indicator hA
  have hmg : Measurable[F] g := stronglyMeasurable_condExp.measurable
  have hif : Integrable f μ := (integrable_const 1).indicator (hH _ hA)
  have hig : Integrable g μ := integrable_condExp
  have hf w : ‖f w‖ ≤ 1 := by
    by_cases hw : w ∈ A <;> simp [f, hw]
  have hg : ∀ᵐ w ∂μ, ‖g w‖ ≤ 1 := by
    have h₀ : 0 ≤ᵐ[μ] g := condExp_nonneg (.of_forall (indicator_nonneg fun _ _ => zero_le_one))
    have h₁ : g ≤ᵐ[μ] 1 := (condExp_mono (m := F) hif (integrable_const 1)
      (.of_forall fun w => le_trans (le_abs_self _) (hf w))).trans_eq
        (.of_eq (condExp_const (μ := μ) hF (1 : ℝ)))
    filter_upwards [h₀, h₁] with w hw₀ hw₁
    exact (Real.norm_of_nonneg hw₀).trans_le hw₁
  have hπ (C : Set (Paths Z)) (hC : C ∈ pastFuture (Z := Z) t) :
      ∫ w in C, f w ∂μ = ∫ w in C, g w ∂μ := by
    have hc : MeasurableSet[Subtype.instMeasurableSpace] C := by
      rw [pastFuture_generate (Z := Z) t]
      exact MeasurableSpace.measurableSet_generateFrom hC
    have hmC : MeasurableSet[fixedAmbient P] C := raw_le_fixedAmbient P _ hc
    let p : Paths Z → ℝ := C.indicator 1
    have hp : Integrable p μ := (integrable_const _).indicator hmC
    let h := μ[p|F]
    have hh : Measurable[F] h := stronglyMeasurable_condExp.measurable
    have hhp : ∀ᵐ w ∂μ, ‖h w‖ ≤ 1 := by
      have h₀ : 0 ≤ᵐ[μ] h := condExp_nonneg
        (.of_forall (indicator_nonneg fun _ _ => zero_le_one))
      have h₁ : h ≤ᵐ[μ] 1 := (condExp_mono (m := F) hp (integrable_const 1)
        (.of_forall fun w => by by_cases hw : w ∈ C <;> simp [p, hw])).trans_eq
          (.of_eq (condExp_const (μ := μ) hF (1 : ℝ)))
      filter_upwards [h₀, h₁] with w hw₀ hw₁
      exact (Real.norm_of_nonneg hw₀).trans_le hw₁
    have hi (b : Paths Z → ℝ) : C.indicator b = fun w => b w * p w := by
      ext w
      by_cases hw : w ∈ C <;> simp [p, hw]
    rw [← integral_indicator hmC, ← integral_indicator hmC, hi f, hi g]
    calc
      _ = ∫ w, f w * (μ[p|H]) w ∂μ := integral_mul_condExp_aux hH hmf hp 1 (.of_forall hf)
      _ = ∫ w, f w * h w ∂μ :=
        integral_congr_ae ((hcond C hC).mono fun w hw => congrArg (f w * ·) hw)
      _ = ∫ w, g w * h w ∂μ := by
        simpa only [mul_comm] using integral_mul_condExp_aux hF hh hif 1 hhp
      _ = _ := (integral_mul_condExp_aux hF hmg hp 1 hg).symm
  have htotal : ∫ w, f w ∂μ = ∫ w, g w ∂μ := (integral_condExp hF).symm
  have hAll : ∀ C, MeasurableSet[Subtype.instMeasurableSpace] C →
      ∫ w in C, f w ∂μ = ∫ w in C, g w ∂μ := by
    refine MeasurableSpace.induction_on_inter (pastFuture_generate t) (pastFuture_pi t)
      (by simp) hπ ?_ ?_
    · intro C hC h
      have hc := raw_le_fixedAmbient P _ hC
      rw [setIntegral_compl hc hif, setIntegral_compl hc hig, htotal, h]
    · intro C hdisj hm h
      have hc : ∀ i, MeasurableSet[fixedAmbient P] (C i) := fun n => raw_le_fixedAmbient P _ (hm n)
      rw [integral_iUnion hc hdisj hif.integrableOn, integral_iUnion hc hdisj hig.integrableOn]
      exact tsum_congr h
  have hfg : f =ᵐ[μ] g := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hif.integrableOn) (fun _ _ _ => hig.integrableOn) (fun C hC _ => by
      obtain ⟨B, hB, hCB⟩ := (measurableSet_fixedAmbient_iff P C).mp hC
      have he : C =ᵐ[μ] B := hCB
      rw [setIntegral_congr_set he, setIntegral_congr_set he]
      exact hAll B hB)
  let B := g ⁻¹' {1}
  have hmB : MeasurableSet[F] B := hmg (measurableSet_singleton 1)
  have heq : A =ᵐ[P] B := hfg.mono fun w hw => by
    by_cases ha : w ∈ A
    · simp [B, ha, ← hw, f]
    · simp [B, ha, ← hw, f]
  obtain ⟨C, hC, hBC⟩ := (measurableSet_completedAt_iff P t B).mp hmB
  exact ⟨C, hC, heq.trans hBC⟩

/-- The completed natural filtration of every probability mixture is right-continuous. -/
theorem mixFiltration_rightContinuous : (mixFiltration R.law v).IsRightContinuous := by
  let F := mixFiltration R.law v
  have hraw : ∀ t, past (Z := Z) t ≤ F t := past_le_completedAt _
  have hraw' : ∀ t, past (Z := Z) t ≤ F.rightCont t :=
    fun t => (hraw t).trans (F.le_rightCont t)
  have hs := strongAt_of_deterministic R v hraw' (deterministic_rightCont R v)
  have hw := wholeAt_of_strong R v hraw' hs
  refine ⟨fun t A hA => ?_⟩
  refine measurableSet_past_of_condEq R v (F.le_rightCont t) (F.rightCont.le t) ?_ hA
  rintro _ ⟨B, hB, U, hU, rfl⟩
  exact (eq_condExp_indicator_of_whole R v hraw' hw t hB hU).symm.trans
    (eq_condExp_indicator_of_whole R v hraw (wholeAt_mix R v) t hB hU)

/-- The universal filtration is the intersection of the right-continuous mixture filtrations. -/
theorem universalFiltration_rightContinuous : (universalFiltration R.law).IsRightContinuous := by
  refine ⟨fun t A hA => ?_⟩
  rw [Filtration.rightCont_eq] at hA
  refine MeasurableSpace.measurableSet_iInf.mpr fun v => ?_
  apply (mixFiltration_rightContinuous R v).RC t _
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun s =>
    MeasurableSpace.measurableSet_iInf.mpr fun hs => ?_
  exact universalAt_le_completedAt R.law v s _ (MeasurableSpace.measurableSet_iInf.mp
    (MeasurableSpace.measurableSet_iInf.mp hA s) hs)

end RightContinuity

end Ginibre.Dirichlet.StrongMarkov
