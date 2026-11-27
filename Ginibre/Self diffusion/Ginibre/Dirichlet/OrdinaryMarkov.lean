import Ginibre.Dirichlet.CadlagExtension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Deterministic-time Markov property on the regularized path space. -/

noncomputable section

namespace Ginibre.Dirichlet.OrdinaryMarkov

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
open ClosedForm RationalUpcrossings
open CadlagExtension (Raw Paths)

variable {Z : Type*} [TopologicalSpace Z]

/-- Coordinate evaluation on the subtype of càdlàg paths. -/
def eval (t : ℝ≥0) (w : Paths Z) : Z := w.val t

/-- The constant path used at a start outside the refined good set. -/
def constPath (x : Z) : Paths Z := ⟨fun _ => x, IsCadlag.const⟩

section Measurable

variable [MeasurableSpace Z]

theorem measurable_eval (t : ℝ≥0) : Measurable (eval (Z := Z) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem measurable_constPath : Measurable (constPath (Z := Z)) :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => measurable_id)

/-- The uncompleted natural history, including the coordinate at time `t`. -/
abbrev past (t : ℝ≥0) : MeasurableSpace (Paths Z) :=
  ⨆ u : {u : ℝ≥0 // u ≤ t}, MeasurableSpace.comap (eval (Z := Z) u.val) inferInstance

theorem past_le (t : ℝ≥0) : past (Z := Z) t ≤ (inferInstance : MeasurableSpace (Paths Z)) :=
  iSup_le fun u => (measurable_eval u.val).comap_le

private def history (t : ℝ≥0) (w : Paths Z) (u : {u : ℝ≥0 // u ≤ t}) : Z :=
  eval u.val w

private theorem past_eq_comap (t : ℝ≥0) :
    past (Z := Z) t = MeasurableSpace.comap (history t) inferInstance := by
  change _ = MeasurableSpace.comap (history t) MeasurableSpace.pi
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels} {N : Set Z}
  {reg : KernelRegularity.Data G J N} (S : RationalSkeleton.Skeleton G J reg)

/-- The data supplied by C1/C2 on the given rational skeleton. -/
structure Extension where
  Y : Set Z
  borel : MeasurableSet Y
  subset : Y ⊆ reg.safe
  fullCap : G.cap Yᶜ = 0
  event : Set (Raw Z)
  event_borel : MeasurableSet event
  full_event : ∀ x ∈ Y, ∀ᵐ w ∂S.law x, w ∈ event
  regularize : Raw Z → Paths Z
  meas : Measurable regularize
  agree : ∀ w ∈ event, ∀ q : ℚ≥0, eval (q : ℝ≥0) (regularize w) = w q
  rational_right : ∀ w ∈ event, ∀ t, Tendsto w (right t) (𝓝 (eval t (regularize w)))
  stays : ∀ w ∈ event, ∀ t, eval t (regularize w) ∈ Y
  leftIn : ∀ w ∈ event, ∀ t : ℝ≥0, 0 < t → ∃ z ∈ Y,
    Tendsto w (left t) (𝓝 z) ∧ Tendsto (regularize w).val (𝓝[<] t) (𝓝 z)
  contained : ∀ w ∈ event, ∀ n : ℕ, ∃ k,
    (∀ q : ℚ≥0, (q : ℝ≥0) ≤ n → w q ∈ reg.Fk k) ∧
    ∀ t : ℝ≥0, t ≤ n → eval t (regularize w) ∈ reg.Fk k

theorem exists_extension [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]
    [SecondCountableTopology Z] [IsFiniteMeasure m] (hD : G.IsDirichlet) (hreg : G.RegularOnCompact) :
    Nonempty (Extension S) := by
  obtain ⟨Y, A, X, hY, hsub, hcap, hA, hfull, hX, h⟩ :=
    CadlagExtension.exists_stable_extension (reg := reg) hD hreg S
  exact ⟨⟨Y, hY, hsub, hcap, A, hA, hfull, X, hX, fun w hw => (h w hw).1,
    fun w hw t => ((h w hw).2.1 t).1, fun w hw t => ((h w hw).2.1 t).2,
    fun w hw => (h w hw).2.2.1, fun w hw => (h w hw).2.2.2⟩⟩

variable {S}

namespace Extension

variable (E : Extension S)

open scoped Classical in
/-- Push the rational law through its regularization on the refined good set.
Every other start has the constant-path law. -/
def law : Kernel Z (Paths Z) :=
  Kernel.piecewise E.borel (S.law.map E.regularize) (Kernel.deterministic constPath measurable_constPath)

instance law_markov : IsMarkovKernel E.law := by
  classical
  have := S.prob
  have := Kernel.IsMarkovKernel.map S.law E.meas
  unfold law
  infer_instance

theorem law_on {x : Z} (hx : x ∈ E.Y) : E.law x = (S.law x).map E.regularize := by
  simp [law, Kernel.piecewise_apply, hx, Kernel.map_apply _ E.meas]

theorem law_off {x : Z} (hx : x ∉ E.Y) : E.law x = Measure.dirac (constPath x) := by
  simp [law, Kernel.piecewise_apply, hx, Kernel.deterministic_apply]

/-- The real-time kernel is obtained by evaluating the path law. -/
def transition (t : ℝ≥0) : Kernel Z Z := E.law.map (eval t)

instance transition_markov (t : ℝ≥0) : IsMarkovKernel (E.transition t) :=
  Kernel.IsMarkovKernel.map E.law (measurable_eval t)

theorem transition_apply (x : Z) (t : ℝ≥0) :
    E.transition t x = (E.law x).map (eval t) := Kernel.map_apply _ (measurable_eval t) x

theorem rational_row {x : Z} (hx : x ∈ E.Y) (q : ℚ≥0) :
    E.transition (q : ℝ≥0) x = J.p (q : ℝ≥0) x := by
  rw [E.transition_apply, E.law_on hx, Measure.map_map (measurable_eval _) E.meas, ← S.coordinate x q]
  apply Measure.map_congr
  exact (E.full_event x hx).mono fun w hw => E.agree w hw q

theorem transition_off {x : Z} (hx : x ∉ E.Y) (t : ℝ≥0) :
    E.transition t x = Measure.dirac x := by
  rw [E.transition_apply, E.law_off hx, Measure.map_dirac' (measurable_eval _) _]
  rfl

theorem transition_zero : E.transition 0 = Kernel.id := by
  ext x B hB
  by_cases hx : x ∈ E.Y
  · simpa [J.p_zero] using congrArg (fun μ : Measure Z => μ B) (E.rational_row hx 0)
  · rw [E.transition_off hx, Kernel.id_apply]

theorem normal [MeasurableSingletonClass Z] (x : Z) : ∀ᵐ w ∂E.law x, eval 0 w = x := by
  apply (ae_map_iff (measurable_eval 0).aemeasurable (measurableSet_singleton x)).mp
  rw [← E.transition_apply, E.transition_zero, Kernel.id_apply]
  simp only [ae_dirac_eq]
  rfl

theorem stays_ae {x : Z} (hx : x ∈ E.Y) (t : ℝ≥0) :
    ∀ᵐ w ∂E.law x, eval t w ∈ E.Y := by
  rw [E.law_on hx, ae_map_iff E.meas.aemeasurable (measurable_eval t E.borel)]
  exact (E.full_event x hx).mono fun w hw => E.stays w hw t

/-- At every real time the derived row of a safe start charges only the refined good set. -/
theorem transition_invariant {x : Z} (hx : x ∈ E.Y) (t : ℝ≥0) :
    E.transition t x E.Yᶜ = 0 := by
  rw [E.transition_apply, Measure.map_apply (measurable_eval t) E.borel.compl]
  exact ae_iff.mp (E.stays_ae hx t)

private theorem above_eventually (t : ℝ≥0) : ∀ᶠ q : ℚ≥0 in right t, t < (q : ℝ≥0) := by
  have h : ∀ᶠ q : ℚ≥0 in right t, (q : ℝ≥0) ∈ Ioo t (t + 1) :=
    ((nhdsGT_basis t).comap (fun q : ℚ≥0 => (q : ℝ≥0))).mem_of_mem (lt_add_one t)
  exact h.mono fun _ hq => hq.1

private theorem below_eventually {t a : ℝ≥0} (ha : t < a) :
    ∀ᶠ q : ℚ≥0 in right t, (q : ℝ≥0) < a := by
  have h : ∀ᶠ q : ℚ≥0 in right t, (q : ℝ≥0) ∈ Ioo t a :=
    ((nhdsGT_basis t).comap (fun q : ℚ≥0 => (q : ℝ≥0))).mem_of_mem ha
  exact h.mono fun _ hq => hq.2

private theorem exists_approach (t : ℝ≥0) :
    ∃ r : ℕ → ℚ≥0, Tendsto r atTop (right t) := by
  have := right_neBot t
  have : (right t).IsCountablyGenerated := by unfold right; infer_instance
  exact Filter.exists_seq_tendsto (right t)

private theorem cast_approach {t : ℝ≥0} {r : ℕ → ℚ≥0} (hr : Tendsto r atTop (right t)) :
    Tendsto (fun n => (r n : ℝ≥0)) atTop (𝓝[>] t) :=
  tendsto_comap.comp hr

omit [MeasurableSpace Z] in
private theorem cadlag_approach {t : ℝ≥0} {r : ℕ → ℚ≥0} (hr : Tendsto r atTop (right t))
    (w : Paths Z) : Tendsto (fun n => eval (r n : ℝ≥0) w) atTop (𝓝 (eval t w)) :=
  (w.property.1 t).tendsto.comp (cast_approach hr)

private theorem add_approach {t : ℝ≥0} {r : ℕ → ℚ≥0} (hr : Tendsto r atTop (right t))
    (s : ℝ≥0) :
    Tendsto (fun n => (r n : ℝ≥0) + s) atTop (𝓝[>] (t + s)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨((cast_approach hr).mono_right nhdsWithin_le_nhds).add tendsto_const_nhds, ?_⟩
  exact (hr.eventually (above_eventually t)).mono fun n hn => by simpa using add_lt_add_right hn s

/-- A real history event pulled back to a good rational trace is a rational history
event at each strictly later rational time. This holds on the common event itself. -/
theorem past_representative [BorelSpace Z] [MetrizableSpace Z] {t : ℝ≥0} {r : ℚ≥0} (htr : t < (r : ℝ≥0))
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A) :
    ∃ B : Set (Raw Z), MeasurableSet[RationalSkeleton.ratPast r] B ∧
      ∀ w ∈ E.event, E.regularize w ∈ A ↔ w ∈ B := by
  rw [past_eq_comap] at hA
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let m' : MeasurableSpace E.event :=
    MeasurableSpace.comap Subtype.val (RationalSkeleton.ratPast r)
  let H (w : E.event) := history t (E.regularize w.val)
  have hm : @Measurable _ _ m' _ H := by
    apply Measurable.of_eval
    intro u
    have hut := u.property
    have hur : u.val < (r : ℝ≥0) := hut.trans_lt htr
    have := right_neBot u.val
    have : (right u.val).IsCountablyGenerated := by unfold right; infer_instance
    apply measurable_of_tendsto_metrizable' (right u.val)
      (f := fun q (w : E.event) => w.val (min q r))
    · intro q
      apply Measurable.of_comap_le
      rw [show (fun w : E.event => w.val (min q r)) =
        (fun w : Raw Z => w (min q r)) ∘ Subtype.val from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (le_iSup (fun k : {k : ℚ≥0 // k ≤ r} =>
          MeasurableSpace.comap (fun w : Raw Z => w k.val) inferInstance) ⟨min q r, min_le_right _ _⟩)
    · apply tendsto_pi_nhds.mpr
      intro w
      apply (E.rational_right w.val w.property u.val).congr'
      exact (below_eventually hur).mono fun q hq => by
        change w.val q = w.val (min q r)
        rw [min_eq_left (NNRat.cast_lt.mp hq).le]
  obtain ⟨B, hB, he⟩ := MeasurableSpace.measurableSet_comap.mp (hm hA')
  refine ⟨B, hB, fun w hw => ?_⟩
  change (⟨w, hw⟩ : E.event) ∈ H ⁻¹' A' ↔ (⟨w, hw⟩ : E.event) ∈ Subtype.val ⁻¹' B
  rw [he]

private def follow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Kernel Z Z)
    (f : Ω → Z) (hf : Measurable f) : Measure Z :=
  ((K.comap f hf) ∘ₖ Kernel.const Unit μ) ()

private instance follow_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Kernel Z Z) [IsFiniteKernel K] (f : Ω → Z) (hf : Measurable f) :
    IsFiniteMeasure (follow μ K f hf) := by
  unfold follow
  infer_instance

omit [TopologicalSpace Z] in
private theorem follow_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Kernel Z Z) [IsFiniteKernel K] (f : Ω → Z) (hf : Measurable f)
    {B : Set Z} (hB : MeasurableSet B) :
    follow μ K f hf B = ∫⁻ w, K (f w) B ∂μ := by
  rw [follow, Kernel.comp_apply' _ _ _ hB]
  simp only [Kernel.const_apply, Kernel.comap_apply]

omit [TopologicalSpace Z] in
private theorem integral_follow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Kernel Z Z) [IsFiniteKernel K] (f : Ω → Z) (hf : Measurable f)
    (b : Z → ℝ) (hb : Integrable b (follow μ K f hf)) :
    ∫ z, b z ∂follow μ K f hf = ∫ w, act K b (f w) ∂μ := by
  rw [follow, Kernel.integral_comp hb]
  simp only [Kernel.const_apply, Kernel.comap_apply, act]

omit [TopologicalSpace Z] in
private theorem bounded_integrable {M : Measure Z} [IsFiniteMeasure M]
    {b : Z → ℝ} (hb : Measurable b) {C : ℝ} (hC : ∀ z, ‖b z‖ ≤ C) :
    Integrable b M := Integrable.of_bound hb.aestronglyMeasurable C (.of_forall hC)

omit [TopologicalSpace Z] in
private theorem norm_act_le (K : Kernel Z Z) [IsFiniteKernel K] {b : Z → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ z, ‖b z‖ ≤ C) {z : Z} (hz : K z univ ≤ 1) :
    ‖act K b z‖ ≤ C := by
  unfold act
  refine (norm_integral_le_of_norm_le_const (.of_forall hb)).trans ?_
  apply mul_le_of_le_one_right hC
  simpa [measureReal_def] using ENNReal.toReal_mono (by simp) hz

variable [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]

omit [MetrizableSpace Z] in
private theorem raw_setIntegral (x : Z) (r q : ℚ≥0) {B : Set (Raw Z)}
    (hB : MeasurableSet[RationalSkeleton.ratPast r] B) (b : C(Z, ℝ)) :
    ∫ w in B, b (w (r + q)) ∂S.law x =
      ∫ w in B, act (J.p (q : ℝ≥0)) b (w r) ∂S.law x := by
  have := S.prob
  let M := (S.law x).restrict B
  let K := J.p (q : ℝ≥0)
  have hmap : M.map (fun w => w (r + q)) = follow M K (fun w => w r) (measurable_pi_apply r) := by
    ext U hU
    rw [Measure.map_apply (measurable_pi_apply _) hU, follow_apply _ _ _ _ hU]
    change (S.law x).restrict B ((fun w : Raw Z => w (r + q)) ⁻¹' U) = _
    rw [Measure.restrict_apply ((measurable_pi_apply (r + q) (X := fun _ => Z)) hU), inter_comm]
    exact S.ordinary x r q B hB U hU
  change (∫ w, b (w (r + q)) ∂M) = ∫ w, act K b (w r) ∂M
  rw [← integral_map (measurable_pi_apply _).aemeasurable b.continuous.measurable.aestronglyMeasurable,
    hmap]
  exact integral_follow M K _ _ b (bounded_integrable b.continuous.measurable b.norm_coe_le_norm)

private theorem setIntegral_rational_approx {x : Z} (hx : x ∈ E.Y) {t : ℝ≥0} {r : ℚ≥0}
    (htr : t < (r : ℝ≥0)) (q : ℚ≥0) {A : Set (Paths Z)}
    (hA : MeasurableSet[past t] A) (b : C(Z, ℝ)) :
    ∫ w in A, b (eval ((r : ℝ≥0) + (q : ℝ≥0)) w) ∂E.law x =
      ∫ w in A, act (J.p (q : ℝ≥0)) b (eval (r : ℝ≥0) w) ∂E.law x := by
  obtain ⟨B, hB, hAB⟩ := E.past_representative htr hA
  have he : E.regularize ⁻¹' A =ᵐ[S.law x] B :=
    (E.full_event x hx).mono fun w hw => propext (hAB w hw)
  have hmA := past_le t A hA
  rw [E.law_on hx]
  rw [setIntegral_map (f := fun w => b (eval ((r : ℝ≥0) + (q : ℝ≥0)) w)) hmA
      ((b.continuous.measurable.comp (measurable_eval _)).aestronglyMeasurable) E.meas.aemeasurable,
    setIntegral_map (f := fun w => act (J.p (q : ℝ≥0)) b (eval (r : ℝ≥0) w)) hmA
      (((measurable_act _ b.continuous.measurable).comp
        (measurable_eval _)).aestronglyMeasurable) E.meas.aemeasurable,
    Measure.restrict_congr_set he]
  calc
    _ = ∫ w in B, b (w (r + q)) ∂S.law x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (E.full_event x hx)] with w hw
      rw [← NNRat.cast_add, E.agree w hw]
    _ = ∫ w in B, act (J.p (q : ℝ≥0)) b (w r) ∂S.law x := raw_setIntegral x r q hB b
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (E.full_event x hx)] with w hw
      rw [E.agree w hw]

omit [CompactSpace Z] [MetrizableSpace Z] in
private theorem tendsto_rational_act {t : ℝ≥0} {r : ℕ → ℚ≥0}
    (hr : Tendsto r atTop (right t)) (q : ℚ≥0) (b : C(Z, ℝ))
    {w : Raw Z} (hw : w ∈ E.event) :
    Tendsto (fun n => act (J.p (q : ℝ≥0)) b (eval (r n : ℝ≥0) (E.regularize w))) atTop
      (𝓝 (act (J.p (q : ℝ≥0)) b (eval t (E.regularize w)))) := by
  by_cases hq : q = 0
  · subst q
    have hp (z : Z) : act (J.p ((0 : ℚ≥0) : ℝ≥0)) b z = b z := by
      rw [NNRat.cast_zero, J.p_zero, act, Kernel.id_apply, integral_dirac' _ _ b.continuous.measurable.stronglyMeasurable]
    simp only [hp]
    exact b.continuous.continuousAt.tendsto.comp (cadlag_approach hr (E.regularize w))
  obtain ⟨M, hM⟩ := exists_nat_gt t
  obtain ⟨k, _, hblock⟩ := E.contained w hw M
  have hc : ContinuousOn (act (J.p (q : ℝ≥0)) b) (reg.Fk k) := by
    let q' : PositiveRat := ⟨q.val, NNRat.coe_pos.mpr (pos_of_ne_zero hq)⟩
    exact ((reg.preCont k b).2 q').mono (reg.refines k)
  have ht : eval t (E.regularize w) ∈ reg.Fk k := hblock _ hM.le
  apply (hc _ ht).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨cadlag_approach hr (E.regularize w),
    (hr.eventually (below_eventually hM)).mono fun n hn => hblock _ hn.le⟩

private theorem markov_rational_lag_continuous {x : Z} (hx : x ∈ E.Y) (t : ℝ≥0) (q : ℚ≥0)
    {A : Set (Paths Z)} (hA : MeasurableSet[past t] A) (b : C(Z, ℝ)) :
    ∫ w in A, b (eval (t + (q : ℝ≥0)) w) ∂E.law x =
      ∫ w in A, act (E.transition (q : ℝ≥0)) b (eval t w) ∂E.law x := by
  obtain ⟨r, hr⟩ := exists_approach t
  let M := (E.law x).restrict A
  have hleft : Tendsto (fun n => ∫ w, b (eval ((r n : ℝ≥0) + (q : ℝ≥0)) w) ∂M) atTop
      (𝓝 (∫ w, b (eval (t + (q : ℝ≥0)) w) ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
      (fun _ => (b.continuous.measurable.comp (measurable_eval _)).aestronglyMeasurable)
      (integrable_const _)
    · exact fun _ => .of_forall fun _ => b.norm_coe_le_norm _
    · exact .of_forall fun w => b.continuous.continuousAt.tendsto.comp
        ((w.property.1 (t + (q : ℝ≥0))).tendsto.comp (add_approach hr _))
  have hr_ae : ∀ᵐ w ∂E.law x,
      Tendsto (fun n => act (J.p (q : ℝ≥0)) b (eval (r n : ℝ≥0) w)) atTop
        (𝓝 (act (J.p (q : ℝ≥0)) b (eval t w))) := by
    have hm : MeasurableSet {w : Paths Z |
      Tendsto (fun n => act (J.p (q : ℝ≥0)) b (eval (r n : ℝ≥0) w)) atTop
        (𝓝 (act (J.p (q : ℝ≥0)) b (eval t w)))} := by
      let f (a : ℝ≥0) (w : Paths Z) := act (J.p (q : ℝ≥0)) b (eval a w)
      have hf (a : ℝ≥0) : Measurable (f a) :=
        (measurable_act _ b.continuous.measurable).comp (measurable_eval a)
      have hm0 : MeasurableSet {w : Paths Z |
          Tendsto (fun n => ‖f (r n : ℝ≥0) w - f t w‖) atTop (𝓝 0)} :=
        measurableSet_tendsto (𝓝 (0 : ℝ)) fun n => ((hf _).sub (hf _)).norm
      convert hm0 using 1
      ext w
      exact tendsto_iff_norm_sub_tendsto_zero
    rw [E.law_on hx, ae_map_iff E.meas.aemeasurable hm]
    exact (E.full_event x hx).mono fun _ hw => E.tendsto_rational_act hr q b hw
  have hright : Tendsto (fun n => ∫ w, act (J.p (q : ℝ≥0)) b (eval (r n : ℝ≥0) w) ∂M)
      atTop (𝓝 (∫ w, act (J.p (q : ℝ≥0)) b (eval t w) ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
      (fun _ => ((measurable_act _ b.continuous.measurable).comp
        (measurable_eval _)).aestronglyMeasurable) (integrable_const _)
    · exact fun _ => .of_forall fun _ => norm_act_le _ (norm_nonneg _) b.norm_coe_le_norm
        (J.p_mass _ _)
    · exact ae_restrict_of_ae hr_ae
  have he := (hr.eventually (above_eventually t)).mono fun n hn =>
    E.setIntegral_rational_approx hx hn q hA b
  change (∫ w, b (eval (t + (q : ℝ≥0)) w) ∂M) = _
  refine (tendsto_nhds_unique (hleft.congr' he) hright).trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (E.stays_ae hx t)] with w hw
  rw [act, act, E.rational_row hw]

omit [MetrizableSpace Z] in
/-- Right continuity in the lag of continuous test integrals for the derived rows. -/
theorem tendsto_transition_act {s : ℝ≥0} {q : ℕ → ℚ≥0} (hq : Tendsto q atTop (right s))
    (b : C(Z, ℝ)) (y : Z) :
    Tendsto (fun n => act (E.transition (q n : ℝ≥0)) b y) atTop
      (𝓝 (act (E.transition s) b y)) := by
  have he (t : ℝ≥0) : act (E.transition t) b y = ∫ w, b (eval t w) ∂E.law y := by
    rw [act, E.transition_apply, integral_map (measurable_eval _).aemeasurable
      b.continuous.measurable.aestronglyMeasurable]
  simp only [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
    (fun _ => (b.continuous.measurable.comp (measurable_eval _)).aestronglyMeasurable)
    (integrable_const _)
  · exact fun _ => .of_forall fun _ => b.norm_coe_le_norm _
  · exact .of_forall fun w => b.continuous.continuousAt.tendsto.comp (cadlag_approach hq w)

private theorem markov_continuous (x : Z) (t s : ℝ≥0) {A : Set (Paths Z)}
    (hA : MeasurableSet[past t] A) (b : C(Z, ℝ)) :
    ∫ w in A, b (eval (t + s) w) ∂E.law x =
      ∫ w in A, act (E.transition s) b (eval t w) ∂E.law x := by
  by_cases hx : x ∈ E.Y
  · obtain ⟨q, hq⟩ := exists_approach s
    let M := (E.law x).restrict A
    have hl : Tendsto (fun n => ∫ w, b (eval (t + (q n : ℝ≥0)) w) ∂M) atTop
        (𝓝 (∫ w, b (eval (t + s) w) ∂M)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
        (fun _ => (b.continuous.measurable.comp (measurable_eval _)).aestronglyMeasurable)
        (integrable_const _)
      · exact fun _ => .of_forall fun _ => b.norm_coe_le_norm _
      · apply Eventually.of_forall
        intro w
        have ht := add_approach hq t
        simp only [add_comm s t, add_comm t (q _ : ℝ≥0)] at ht ⊢
        exact b.continuous.continuousAt.tendsto.comp ((w.property.1 _).tendsto.comp ht)
    have hr : Tendsto (fun n => ∫ w, act (E.transition (q n : ℝ≥0)) b (eval t w) ∂M)
        atTop (𝓝 (∫ w, act (E.transition s) b (eval t w) ∂M)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
        (fun _ => ((measurable_act _ b.continuous.measurable).comp
          (measurable_eval _)).aestronglyMeasurable) (integrable_const _)
      · exact fun _ => .of_forall fun _ => norm_act_le _ (norm_nonneg _) b.norm_coe_le_norm
          (by simp)
      · exact .of_forall fun w => E.tendsto_transition_act hq b (eval t w)
    exact tendsto_nhds_unique (hl.congr fun n => E.markov_rational_lag_continuous hx t (q n) hA b) hr
  · rw [E.law_off hx]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    have hp' : MeasurableSet {w : Paths Z | b (eval (t + s) w) =
        act (E.transition s) b (eval t w)} :=
      measurableSet_eq_fun (b.continuous.measurable.comp (measurable_eval _))
        ((measurable_act _ b.continuous.measurable).comp (measurable_eval _))
    apply (ae_dirac_iff hp').mpr
    change b x = act (E.transition s) b x
    rw [act, E.transition_off hx, integral_dirac' _ _ b.continuous.measurable.stronglyMeasurable]

private theorem markov_measure (x : Z) (t s : ℝ≥0) {A : Set (Paths Z)}
    (hA : MeasurableSet[past t] A) :
    ((E.law x).restrict A).map (eval (t + s)) =
      follow ((E.law x).restrict A) (E.transition s) (eval t) (measurable_eval t) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro b
  let g := b.toContinuousMap
  change (∫ z, g z ∂((E.law x).restrict A).map (eval (t+s))) =
    ∫ z, g z ∂follow ((E.law x).restrict A) (E.transition s) (eval t) (measurable_eval t)
  rw [integral_map (measurable_eval _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_follow _ _ _ _ _ (bounded_integrable g.continuous.measurable g.norm_coe_le_norm)]
  exact E.markov_continuous x t s hA g

/-- The ordinary Markov identity for all Borel terminal sets at deterministic times. -/
theorem markov (x : Z) (t s : ℝ≥0) {A : Set (Paths Z)} (hA : MeasurableSet[past t] A)
    {B : Set Z} (hB : MeasurableSet B) :
    E.law x (A ∩ (eval (t+s) ⁻¹' B)) =
      ∫⁻ w in A, E.transition s (eval t w) B ∂E.law x := by
  have h := congrArg (fun M : Measure Z => M B) (E.markov_measure x t s hA)
  change (((E.law x).restrict A).map (eval (t+s))) B = _ at h
  rw [Measure.map_apply (measurable_eval _) hB, Measure.restrict_apply (measurable_eval _ hB),
    inter_comm, follow_apply _ _ _ _ hB] at h
  exact h

/-- Bounded Borel test version on the uncompleted natural past. -/
theorem markov_setIntegral (x : Z) (t s : ℝ≥0) {A : Set (Paths Z)} (hA : MeasurableSet[past t] A)
    {b : Z → ℝ} (hb : Measurable b) (hbd : ∃ C : ℝ, ∀ z, ‖b z‖ ≤ C) :
    ∫ w in A, b (eval (t+s) w) ∂E.law x =
      ∫ w in A, act (E.transition s) b (eval t w) ∂E.law x := by
  obtain ⟨C, hC⟩ := hbd
  rw [← integral_map (measurable_eval _).aemeasurable hb.aestronglyMeasurable,
    E.markov_measure x t s hA]
  exact integral_follow _ _ _ _ b (bounded_integrable hb hC)

/-- Chapman–Kolmogorov for the derived all-real-time kernels at every start. -/
theorem transition_add (t s : ℝ≥0) : E.transition (t+s) = E.transition s ∘ₖ E.transition t := by
  ext x B hB
  rw [E.transition_apply, Measure.map_apply (measurable_eval _) hB, Kernel.comp_apply' _ _ _ hB,
    E.transition_apply,
    lintegral_map ((E.transition s).measurable_coe hB) (measurable_eval t)]
  simpa only [univ_inter, Measure.restrict_univ] using E.markov x t s MeasurableSet.univ hB

private theorem measure_eq_dense {B : Set C(Z, ℝ)} (hd : Dense B)
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ b ∈ B, (∫ z, b z ∂μ) = ∫ z, b z ∂ν) : μ = ν := by
  have hc (M : Measure Z) [IsFiniteMeasure M] : Continuous (fun f : C(Z,ℝ) => ∫ y, f y ∂M) := by
    let I := ContinuousMap.toLp (E := ℝ) 1 M ℝ
    exact (continuous_integral.comp I.continuous).congr fun f =>
      integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) M (𝕜 := ℝ) f)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    (isClosed_eq (hc μ) (hc ν)).closure_subset_iff.mpr h (hd f.toContinuousMap)

omit [CompactSpace Z] [MetrizableSpace Z] in
/-- The polar complement of the refined starting set is null for the reference measure. -/
theorem ae_start [IsFiniteMeasure m] : ∀ᵐ x ∂m, x ∈ E.Y := by
  rw [ae_iff]
  exact le_antisymm ((G.measure_le_cap E.Yᶜ).trans E.fullCap.le) bot_le

omit [MetrizableSpace Z] in
private theorem act_eq_ae [IsFiniteMeasure m] (t : ℝ≥0) (b : C(Z, ℝ)) :
    act (E.transition t) b =ᵐ[m] act (J.p t) b := by
  by_cases ht : t = 0
  · subst t
    rw [E.transition_zero, J.p_zero]
  have ht0 := pos_of_ne_zero ht
  obtain ⟨q, hq⟩ := exists_approach t
  have hb : MemLp (b : Z → ℝ) 2 m := MemLp.of_bound b.continuous.measurable.aestronglyMeasurable ‖b‖
    (.of_forall b.norm_coe_le_norm)
  let u := hb.toLp (b : Z → ℝ)
  have hmatch : ∀ᶠ n in atTop,
      (⇑(G.semigroup (q n : ℝ≥0) u)) =ᵐ[m] act (E.transition (q n : ℝ≥0)) b := by
    filter_upwards [hq.eventually (above_eventually t)] with n hn
    refine ((J.p_rep _ (ht0.trans hn) b b.continuous.measurable
      ⟨‖b‖, fun z => by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm z⟩ hb).2.2).trans ?_
    exact E.ae_start.mono fun x hx => by rw [act, act, E.rational_row hx]
  have he : (⇑(G.semigroup t u)) =ᵐ[m] act (J.p t) b :=
    (J.p_rep t ht0 b b.continuous.measurable
      ⟨‖b‖, fun z => by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm z⟩ hb).2.2
  have hp : Tendsto (fun n => G.semigroup (q n : ℝ≥0) u) atTop (𝓝 (G.semigroup t u)) :=
    (G.semigroup_continuous u).continuousAt.tendsto.comp
      ((cast_approach hq).mono_right nhdsWithin_le_nhds)
  have h₁ : TendstoInMeasure m (fun n => act (E.transition (q n : ℝ≥0)) b) atTop (act (J.p t) b) :=
    TendstoInMeasure.congr' hmatch he (tendstoInMeasure_of_tendsto_Lp hp)
  have h₂ : TendstoInMeasure m (fun n => act (E.transition (q n : ℝ≥0)) b) atTop
      (act (E.transition t) b) :=
    tendstoInMeasure_of_tendsto_ae
      (fun _ => (measurable_act _ b.continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall (E.tendsto_transition_act hq b))
  exact tendstoInMeasure_ae_unique h₂ h₁

/-- Plain association at each fixed real time, as equality of rows almost everywhere. -/
theorem fixed_real [IsFiniteMeasure m] (t : ℝ≥0) :
    ∀ᵐ x ∂m, E.transition t x = J.p t x := by
  have := reg.Bcount.to_subtype
  have h : ∀ᵐ x ∂m, ∀ b : reg.B, act (E.transition t) b.val x = act (J.p t) b.val x :=
    ae_all_iff.mpr fun b => E.act_eq_ae t b.val
  filter_upwards [h] with x hx
  exact measure_eq_dense reg.Bdense fun b hb => hx ⟨b, hb⟩

/-- For each fixed time a bounded Borel test of the derived row represents the semigroup's
L² value. This assertion is equality almost everywhere for the reference measure. -/
theorem semigroup_ae [IsFiniteMeasure m] (t : ℝ≥0) {b : Z → ℝ}
    (hb : Measurable b) (hbd : ∃ C : ℝ, ∀ z, |b z| ≤ C) (hbLp : MemLp b 2 m) :
    (⇑(G.semigroup t (hbLp.toLp b))) =ᵐ[m] act (E.transition t) b := by
  by_cases ht : t = 0
  · subst t
    rw [G.semigroup_zero, one_apply_eq_self, E.transition_zero]
    refine hbLp.coeFn_toLp.trans (.of_forall fun x => ?_)
    rw [act, Kernel.id_apply, integral_dirac' _ _ hb.stronglyMeasurable]
  refine ((J.p_rep t (pos_of_ne_zero ht) b hb hbd hbLp).2.2).trans ?_
  exact (E.fixed_real t).mono fun x hx => by rw [act, act, hx]

end Extension

end Measurable

end Ginibre.Dirichlet.OrdinaryMarkov
