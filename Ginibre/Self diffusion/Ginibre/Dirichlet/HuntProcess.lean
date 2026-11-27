import Ginibre.Dirichlet.StrongMarkov

/-! Quasi-left-continuity at finite increasing stopping times on the compact
realization. We test the two states in FOT (7.2.21) by their distance.
The inner limit may see the left limit at the shifted time. -/

noncomputable section
namespace Ginibre.Dirichlet.HuntProcess

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal
open ClosedForm AugmentedFiltration StrongMarkov
open CadlagExtension (Paths)
open OrdinaryMarkov (eval past measurable_eval)
open RealizedContinuity
open Ginibre.Dyn.GinMarkovProcess (Realization)

variable {Z : Type*} [TopologicalSpace Z]

/-- The state seen by an increasing sequence of times at lag s. -/
private def side (u : ℕ → ℝ≥0) (t s : ℝ≥0) (w : Paths Z) : Z := by
  classical
  exact if ∃ n, u n = t then eval (t+s) w else w.val.leftLim (t+s)

private theorem time_cases {u : ℕ → ℝ≥0} {t : ℝ≥0} (hm : Monotone u)
    (hl : Tendsto u atTop (𝓝 t)) :
    ((∃ n, u n = t) ∧ u =ᶠ[atTop] fun _ => t) ∨
    ((¬ ∃ n, u n = t) ∧ Tendsto u atTop (𝓝[<] t)) := by
  by_cases he : ∃ n, u n = t
  · obtain ⟨n, hn⟩ := he
    exact Or.inl ⟨⟨n, hn⟩, eventually_atTop.2 ⟨n, fun k hk =>
      le_antisymm (hm.ge_of_tendsto hl k) (hn ▸ hm hk)⟩⟩
  · exact Or.inr ⟨he, tendsto_nhdsWithin_iff.mpr ⟨hl,
      .of_forall fun n => lt_of_le_of_ne (hm.ge_of_tendsto hl n) (fun h => he ⟨n,h⟩)⟩⟩

private theorem tendsto_side (w : Paths Z) {u : ℕ → ℝ≥0} {t : ℝ≥0}
    (hm : Monotone u) (hl : Tendsto u atTop (𝓝 t)) (s : ℝ≥0) :
    Tendsto (fun n => eval (u n+s) w) atTop (𝓝 (side u t s w)) := by
  classical
  rcases time_cases hm hl with ⟨he, h⟩ | ⟨he,h⟩
  · simp only [side, ite_eq_left he]
    exact tendsto_const_nhds.congr' (h.mono fun n hn => by dsimp only at hn ⊢; rw [hn])
  · simp only [side, ite_eq_right he]
    apply (w.property.tendsto_nhdsLT_leftLim (t+s)).comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hl.add_const s,
      (h.eventually self_mem_nhdsWithin).mono fun n hn => add_lt_add_left hn s⟩

private theorem side_right [T3Space Z] (w : Paths Z) {u : ℕ → ℝ≥0} {t : ℝ≥0}
    (hm : Monotone u) (hl : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun s => side u t s w) (𝓝[>] 0) (𝓝 (eval t w)) := by
  apply (closed_nhds_basis _).tendsto_right_iff.2
  rintro C ⟨hC, hclosed⟩
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((w.property.isRightContinuous t) hC)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d-t from tsub_pos_of_lt hd)] with s hs
  apply hclosed.mem_of_tendsto (tendsto_side w hm hl s)
  have hts : t+s ∈ Ioo t d := ⟨by simpa using hs.1, by
    have := hs.2
    rw [lt_tsub_iff_right] at this
    simpa [add_comm] using this⟩
  exact ((hl.add_const s).eventually (isOpen_Ioo.mem_nhds hts)).mono fun n hn => hsub hn

variable [MeasurableSpace Z]
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S) (v : ProbabilityMeasure Z)

private abbrev law := completedLaw (Mix R.law v)

variable [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]

omit [CompactSpace Z] in
private theorem act_side {w : Paths Z} (hw : w ∈ continuityEvent R)
    {u : ℕ → ℝ≥0} {t : ℝ≥0} (hm : Monotone u) (hl : Tendsto u atTop (𝓝 t))
    (q : ℚ≥0) (b : C(Z,ℝ)) :
    Tendsto (fun n => act (R.transition (q:ℝ≥0)) b (eval (u n) w)) atTop
      (𝓝 (act (R.transition (q:ℝ≥0)) b (side u t 0 w))) := by
  classical
  rcases time_cases hm hl with ⟨he,h⟩ | ⟨he,h⟩
  · simp only [side, ite_eq_left he, add_zero]
    exact tendsto_const_nhds.congr' (h.mono fun n hn => by dsimp only at hn ⊢; rw [hn])
  · have hpos : 0 < t := lt_of_le_of_lt (show 0 ≤ u 0 from bot_le)
        (lt_of_le_of_ne (hm.ge_of_tendsto hl 0) (fun h => he ⟨0,h⟩))
    obtain ⟨z,hz,_,_,hc⟩ := transition_act_left R hw t hpos
    have h₁ : Tendsto (fun n => eval (u n) w) atTop (𝓝 z) := hz.comp h
    have h₂ : Tendsto (fun n => eval (u n) w) atTop (𝓝 (side u t 0 w)) := by
      simpa only [add_zero] using tendsto_side w hm hl 0
    have hz' := tendsto_nhds_unique h₁ h₂
    exact hz' ▸ (hc q b).comp h


attribute [local instance] Realization.prob

private theorem restart_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} [IsProbabilityMeasure P] {K : Kernel A B} [IsMarkovKernel K]
    {θ : A → B} (hθ : Measurable θ) (he : ∀ B, MeasurableSet B → P (θ ⁻¹' B) = ∫⁻ a, K a B ∂P)
    {f : B → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ b, ‖f b‖ ≤ C) :
    ∫ a, f (θ a) ∂P = ∫ a, (∫ b, f b ∂ K a) ∂P := by
  have hmap : P.map θ = K ∘ₘ P := by
    ext B hB
    simpa only [Measure.map_apply hθ hB, Measure.bind_apply hB K.aemeasurable] using he B hB
  have hi : Integrable f (K ∘ₘ P) := Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hb)
  rw [← integral_map hθ.aemeasurable hf.aestronglyMeasurable, hmap]
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

/-- Whole-future strong Markov integrated against a bounded functional at a finite stop. -/
private theorem restart {u : Paths Z → ℝ≥0}
    (hu : IsStoppingTime (mixFiltration R.law v) (fun w => (u w : WithTop ℝ≥0)))
    {f : Paths Z → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ w, ‖f w‖ ≤ C) :
    ∫ w, f (ShiftMarkov.shift (u w) w) ∂law R v =
      ∫ w, (∫ p, f p ∂ R.law (eval (u w) w)) ∂law R v := by
  let X := fun w => eval (u w) w
  let θ := fun w => ShiftMarkov.shift (u w) w
  have hx0 : valueAtStop eval (fun w => (↑(u w) : WithTop ℝ≥0)) 0 = X := by
    funext w
    simp only [X, valueAtStop, WithTop.untopD_coe, add_zero]
  have hx := hx0 ▸ measurable_valueAtStop (progressive_eval_mix R.law v) hu 0
  have hθ : Measurable[fixedAmbient (Mix R.law v)] θ := by
    simpa only [θ, WithTop.untopD_coe] using
      measurable_cadlag_shift_atStop (past_le_completedAt _) hu
  apply @restart_integral _ _ (fixedAmbient (Mix R.law v)) Subtype.instMeasurableSpace
    (law R v) _ (R.law.comap X hx) _ θ hθ _ f hf C hb
  intro B hB
  have h := wholeAt_mix R v _ hu univ
    ⟨MeasurableSet.univ, fun t => by simpa using hu t⟩ B hB
  have hfin : {w | (↑(u w) : WithTop ℝ≥0) < ⊤} = univ := eq_univ_of_forall fun _ => WithTop.coe_lt_top _
  change law R v ((univ ∩ {w | (↑(u w) : WithTop ℝ≥0) < ⊤}) ∩ θ ⁻¹' B) =
    ∫⁻ w in univ ∩ {w | (↑(u w) : WithTop ℝ≥0) < ⊤}, R.law (atStop (fun w => ↑(u w)) 0 w) B ∂law R v at h
  rw [hfin, inter_univ, univ_inter, Measure.restrict_univ] at h
  simpa only [atStop, hx0, Kernel.comap_apply] using h

section Distance
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def distanceTest (x : X) : C(X,ℝ) := ⟨dist x, continuous_const.dist continuous_id⟩
private def diameterTest : C(X × X,ℝ) := ⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩

private theorem row_lipschitz (K : Kernel X X) [IsMarkovKernel K] (x y z : X) :
    |act K (distanceTest x) z - act K (distanceTest y) z| ≤ dist x y := by
  have hi (a : X) : Integrable (distanceTest a) (K z) :=
    Integrable.of_bound (distanceTest a).continuous.measurable.aestronglyMeasurable
      ‖distanceTest a‖ (.of_forall (distanceTest a).norm_coe_le_norm)
  rw [act, act, ← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := K z)
    (f := fun p => distanceTest x p - distanceTest y p)
    (C := dist x y) (.of_forall fun p => abs_dist_sub_le x y p)

omit [BorelSpace X] in
private theorem row_bound (K : Kernel X X) [IsMarkovKernel K] (x : X) :
    ‖act K (distanceTest x) x‖ ≤ ‖diameterTest (X := X)‖ := by
  unfold act
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := K x)
    (f := distanceTest x) (.of_forall fun p => diameterTest.norm_coe_le_norm (x,p))

end Distance

/-- Bounded-convergence step used for both orders of the iterated limit. -/
private theorem integral_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {a : ℕ → Ω → ℝ} {f : Ω → ℝ} (hma : ∀ n, Measurable (a n)) {C : ℝ}
    (hb : ∀ n x, ‖a n x‖ ≤ C) (hl : ∀ᵐ x ∂P, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, a n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hma n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hb n)) hl

/-- The inner limit at a positive rational lag uses the common continuity
event. The second limit sends this lag down to zero through rationals. -/
private theorem qlc_finite (u : ℕ → Paths Z → ℝ≥0) (t : Paths Z → ℝ≥0)
    (hu : ∀ n, IsStoppingTime (mixFiltration R.law v) (fun w => (u n w : WithTop ℝ≥0)))
    (ht : IsStoppingTime (mixFiltration R.law v) (fun w => (t w : WithTop ℝ≥0)))
    (hm : Monotone u) (hl : ∀ w, Tendsto (fun n => u n w) atTop (𝓝 (t w))) :
    ∀ᵐ w ∂law R v, Tendsto (fun n => eval (u n w) w) atTop (𝓝 (eval (t w) w)) := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  let A := fun n (s : ℝ≥0) (w : Paths Z) => eval (u n w + s) w
  let V := fun (s : ℝ≥0) (w : Paths Z) => side (fun n => u n w) (t w) s w
  let T := fun w => eval (t w) w
  let gap := fun s (x : Z) => act (R.transition s) (distanceTest x) x
  have hs_eval (b : Paths Z → ℝ≥0)
      (hs : IsStoppingTime (mixFiltration R.law v) (fun w => (↑(b w) : WithTop ℝ≥0))) (s : ℝ≥0) :
      Measurable[fixedAmbient (Mix R.law v)] (fun w => eval (b w + s) w) :=
    measurable_valueAtStop (progressive_eval_mix R.law v) hs s
  have hA n s := hs_eval _ (hu n) s
  have hT : Measurable[fixedAmbient (Mix R.law v)] T := by simpa only [T, add_zero] using hs_eval _ ht 0
  have hmon w : Monotone (fun n => u n w) := fun _ _ h => hm h w
  have hv s w : Tendsto (fun n => A n s w) atTop (𝓝 (V s w)) :=
    tendsto_side w (hmon w) (hl w) s
  have hV s : Measurable[fixedAmbient (Mix R.law v)] (V s) :=
    by
      let _ := fixedAmbient (Mix R.law v)
      exact measurable_of_tendsto_metrizable (fun n => hA n s) (tendsto_pi_nhds.mpr (hv s))
  have row s x : gap s x = ∫ p, dist (eval 0 p) (eval s p) ∂(R.law x) := by
    simp only [gap, act, R.transition_apply, integral_map (measurable_eval s).aemeasurable
      (distanceTest x).continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [R.normal x] with p hp
    rw [hp]
    rfl
  have hg s : Measurable (gap s) := by
    rw [funext (row s)]
    exact (((measurable_eval 0).dist (measurable_eval s)).stronglyMeasurable.integral_kernel
      (κ := R.law)).measurable
  have bound (x y : Z) : ‖dist x y‖ ≤ ‖diameterTest (X := Z)‖ := diameterTest.norm_coe_le_norm (x,y)
  have step n s : ∫ w, dist (A n 0 w) (A n s w) ∂law R v =
      ∫ w, gap s (A n 0 w) ∂law R v := by
    have h := restart R v (hu n) ((measurable_eval 0).dist (measurable_eval s))
      (fun w => bound (eval 0 w) (eval s w))
    simpa only [A, row, ShiftMarkov.eval_shift, add_zero] using h
  have hev : ∀ᵐ w ∂law R v, w ∈ continuityEvent R := ae_mem_continuityEvent_bind R (v : Measure Z)
  let _ := fixedAmbient (Mix R.law v)
  have inner (q : ℚ≥0) : ∫ w, dist (V 0 w) (V q w) ∂law R v =
      ∫ w, gap q (V 0 w) ∂law R v := by
    have left := integral_limit (law R v) (fun n => (hA n 0).dist (hA n q))
      (fun _ _ => bound _ _) (.of_forall fun w => (hv 0 w).dist (hv q w))
    have ha : ∀ᵐ w ∂law R v, Tendsto (fun n => gap q (A n 0 w)) atTop (𝓝 (gap q (V 0 w))) := by
      filter_upwards [hev] with w hw
      have fixed : Tendsto (fun n => act (R.transition q) (distanceTest (V 0 w)) (A n 0 w))
          atTop (𝓝 (gap q (V 0 w))) := by
        simpa only [A, add_zero] using act_side R hw (hmon w) (hl w) q (distanceTest (V 0 w))
      apply fixed.congr_dist
      apply squeeze_zero (fun _ => dist_nonneg)
        (fun n => (Real.dist_eq _ _).symm ▸ row_lipschitz (R.transition q) (V 0 w) (A n 0 w) (A n 0 w))
      simpa only [dist_self] using (tendsto_const_nhds (x := V 0 w)).dist (hv 0 w)
    have right := integral_limit (law R v) (fun n => (hg (q:ℝ≥0)).comp (hA n 0))
      (fun n w => row_bound (R.transition q) (A n 0 w)) ha
    exact tendsto_nhds_unique (left.congr (fun n => step n q)) right
  let _ := RationalUpcrossings.right_neBot (0 : ℝ≥0)
  have : (RationalUpcrossings.right 0).IsCountablyGenerated := by unfold RationalUpcrossings.right; infer_instance
  obtain ⟨q, hr⟩ := Filter.exists_seq_tendsto (RationalUpcrossings.right 0)
  have hq : Tendsto (fun k => (q k : ℝ≥0)) atTop (𝓝[>] (0 : ℝ≥0)) := tendsto_comap.comp hr
  have left := integral_limit (law R v) (fun k => (hV 0).dist (hV (q k)))
    (fun _ _ => bound _ _) (.of_forall fun w => (tendsto_const_nhds (x := V 0 w)).dist
      ((side_right w (hmon w) (hl w)).comp hq))
  have lag (x : Z) : Tendsto (fun k => gap (q k) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, gap, R.transition_zero, act, Kernel.id_apply, integral_dirac,
      distanceTest, ContinuousMap.coe_mk, dist_self] using
      (transition_act_lag_right R x 0 (distanceTest x)).comp hq
  have right := integral_limit (law R v) (fun k => (hg (q k)).comp (hV 0))
    (fun k w => row_bound (R.transition (q k)) (V 0 w)) (.of_forall fun w => lag (V 0 w))
  have hz : ∫ w, dist (V 0 w) (T w) ∂law R v = 0 := by
    simpa only [integral_zero] using tendsto_nhds_unique (left.congr (fun k => inner (q k))) right
  have hi := Integrable.of_bound (μ := law R v) ((hV 0).dist hT).aestronglyMeasurable _
    (.of_forall fun w => bound (V 0 w) (T w))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) hi).mp hz] with w hw
  have he : V 0 w = T w := dist_eq_zero.mp hw
  simpa only [A, add_zero, he, T] using hv 0 w

/-- Quasi-left-continuity on the finite-lifetime test region of a completed law. -/
def QLCAt (P : Measure (Paths Z)) (F : Filtration ℝ≥0 (fixedAmbient P)) : Prop :=
  ∀ (σ : ℕ → Paths Z → WithTop ℝ≥0) (τ : Paths Z → WithTop ℝ≥0),
    (∀ n, IsStoppingTime F (σ n)) → IsStoppingTime F τ →
    Monotone σ → τ = ⨆ n, σ n →
    ∀ᵐ w ∂P.completion, τ w < ⊤ →
      Tendsto (fun n => atStop (σ n) 0 w) atTop (𝓝 (atStop τ 0 w))

private def capTime (b : ℝ≥0) (a : WithTop ℝ≥0) : ℝ≥0 := (min a (↑b)).untopD 0

private theorem coe_capTime (b : ℝ≥0) (a : WithTop ℝ≥0) :
    (↑(capTime b a) : WithTop ℝ≥0) = min a (↑b) := by
  unfold capTime
  cases a with
  | top => simp only [min_eq_right le_top, WithTop.untopD_coe]
  | coe x =>
    rcases le_total x b with h | h
    · simp only [min_eq_left (WithTop.coe_le_coe.mpr h), WithTop.untopD_coe]
    · simp only [min_eq_right (WithTop.coe_le_coe.mpr h), WithTop.untopD_coe]

/-- Quasi-left-continuity in the completed filtration for each initial probability. -/
theorem qlcAt_mix : QLCAt (Mix R.law v) (mixFiltration R.law v) := by
  intro σ τ hσ hτ hm hsup
  have hlim w : Tendsto (fun n => σ n w) atTop (𝓝 (τ w)) := by
    rw [hsup, iSup_apply]
    exact tendsto_atTop_iSup (fun _ _ h => hm h w)
  have hlocal (k : ℕ) :
      ∀ᵐ w ∂law R v, Tendsto (fun n => eval (capTime k (σ n w)) w) atTop
        (𝓝 (eval (capTime k (τ w)) w)) := by
    apply qlc_finite R v
    · intro n
      simpa only [coe_capTime] using (hσ n).min_const (k:ℝ≥0)
    · simpa only [coe_capTime] using hτ.min_const (k:ℝ≥0)
    · intro a b hab w
      apply WithTop.coe_le_coe.mp
      simp only [coe_capTime]
      exact min_le_min_right _ (hm hab w)
    · intro w
      exact (WithTop.tendsto_untopD 0
        (((min_le_right _ _).trans_lt (WithTop.coe_lt_top (k:ℝ≥0))).ne)).comp
        ((hlim w).min tendsto_const_nhds)
  filter_upwards [ae_all_iff.mpr hlocal] with w hw hfin
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  obtain ⟨k, hk⟩ := exists_nat_ge a
  have hkτ : τ w ≤ (↑(k:ℝ≥0) : WithTop ℝ≥0) := ha ▸ WithTop.coe_le_coe.mpr hk
  have hmw : Monotone (fun n => σ n w) := fun _ _ h => hm h w
  have hkn n : σ n w ≤ (↑(k:ℝ≥0) : WithTop ℝ≥0) :=
    (hmw.ge_of_tendsto (hlim w) n).trans hkτ
  simpa only [atStop, valueAtStop, add_zero, capTime, min_eq_left hkτ, min_eq_left (hkn _)] using hw k

/-- Universal stopping times tested under each completed initial law. -/
theorem qlcAt_universal (σ : ℕ → Paths Z → WithTop ℝ≥0) (τ : Paths Z → WithTop ℝ≥0)
    (hσ : ∀ n, IsStoppingTime (universalFiltration R.law) (σ n))
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (hm : Monotone σ) (hsup : τ = ⨆ n, σ n) :
    ∀ᵐ w ∂(Mix R.law v).completion, τ w < ⊤ →
      Tendsto (fun n => atStop (σ n) 0 w) atTop (𝓝 (atStop τ 0 w)) :=
  qlcAt_mix R v σ τ (fun n => isStoppingTime_mix_of_universal _ _ (hσ n))
    (isStoppingTime_mix_of_universal _ _ hτ) hm hsup

/-- The same universal-filtration assertion, under the law on its own ambient σ-field. -/
theorem qlcAt_universalLaw (σ : ℕ → Paths Z → WithTop ℝ≥0) (τ : Paths Z → WithTop ℝ≥0)
    (hσ : ∀ n, IsStoppingTime (universalFiltration R.law) (σ n))
    (hτ : IsStoppingTime (universalFiltration R.law) τ) (hm : Monotone σ) (hsup : τ = ⨆ n, σ n) :
    ∀ᵐ w ∂universalLaw R.law v, τ w < ⊤ →
      Tendsto (fun n => atStop (σ n) 0 w) atTop (𝓝 (atStop τ 0 w)) := by
  have hh := qlcAt_universal R v σ τ hσ hτ hm hsup
  have hh0 := (ae_iff (μ := law R v)).mp hh
  let _ := universalAmbient R.law
  have ht := measurableSet_tendsto_fun (l := atTop)
    (fun n => measurable_valueAtStop (progressive_eval_universal R.law) (hσ n) 0)
    (measurable_valueAtStop (progressive_eval_universal R.law) hτ 0)
  rw [ae_iff]
  have hneg : MeasurableSet {w | ¬ (τ w < ⊤ → Tendsto (fun n => atStop (σ n) 0 w) atTop
      (𝓝 (atStop τ 0 w)))} := by
    have he : {w | ¬ (τ w < ⊤ → Tendsto (fun n => atStop (σ n) 0 w) atTop
        (𝓝 (atStop τ 0 w)))} = {w | τ w < ⊤} ∩
        {w | Tendsto (fun n => atStop (σ n) 0 w) atTop (𝓝 (atStop τ 0 w))}ᶜ := by
      ext w
      exact not_imp
    rw [he]
    exact (measurableSet_lt hτ.measurable' measurable_const).inter ht.compl
  rw [universalLaw_apply _ _ hneg, ← completedLaw_apply (Mix R.law v)]
  exact hh0

omit [CompactSpace Z] in
/-- Joint measurability for the raw path σ-field. -/
theorem measurable_uncurry_shift :
    Measurable (Function.uncurry (ShiftMarkov.shift (Z := Z))) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Paths Z)) :=
    ⟨past, past_mono, OrdinaryMarkov.past_le⟩
  have he := measurable_uncurry_of_progressive (progressive_eval (F := F) (fun _ => le_rfl))
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro s
  exact he.comp ((measurable_fst.add_const s).prodMk measurable_snd)

/-- In the isolated-cemetery convention, `none` denotes the cemetery state
or its constant path. At infinite time every coordinate is the cemetery. -/
def cemeteryEval (t : WithTop ℝ≥0) (w : Option (Paths Z)) : Option Z :=
  WithTop.recTopCoe (C := fun _ => Option Z) none (fun s => w.map (eval s)) t

/-- The shift at infinite time is the constant cemetery path. -/
def cemeteryShift (t : WithTop ℝ≥0) (w : Option (Paths Z)) : Option (Paths Z) :=
  WithTop.recTopCoe (C := fun _ => Option (Paths Z)) none (fun s => w.map (ShiftMarkov.shift s)) t

/-- First cemetery time, including the value at infinity. -/
def cemeteryLifetime (w : Option (Paths Z)) : WithTop ℝ≥0 :=
  sInf {t | cemeteryEval t w = none}

omit [MeasurableSpace Z] [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
theorem cemeteryLifetime_none : cemeteryLifetime (Z := Z) none = 0 := by
  have h : {t | cemeteryEval (Z := Z) t none = none} = univ := by
    apply eq_univ_of_forall
    intro t
    cases t <;> rfl
  rw [cemeteryLifetime, h, sInf_univ]
  rfl

/-- Lifetime of an ordinary path of the compact realization. -/
abbrev lifetime (w : Paths Z) : WithTop ℝ≥0 := cemeteryLifetime (some w)

omit [MeasurableSpace Z] [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z] in
theorem lifetime_eq_top (w : Paths Z) : lifetime w = ⊤ := by
  have h : {t | cemeteryEval t (some w) = none} = {⊤} := by
    ext t
    cases t with
    | top => simp [cemeteryEval]
    | coe s =>
      change some (eval s w) = none ↔ (↑s : WithTop ℝ≥0) = ⊤
      simp only [reduceCtorEq, WithTop.coe_ne_top]
  rw [lifetime, cemeteryLifetime, h, csInf_singleton]

/-- Hunt conditions on the given realization, including the intrinsic
universal-filtration identities under each trimmed initial law. -/
structure CompactHunt (R : Realization G J reg S) : Prop where
  probability : IsMarkovKernel R.law
  normal : ∀ x, ∀ᵐ w ∂(R.law x), eval 0 w = x
  cadlag : ∀ w : Paths Z, IsCadlag w.val
  infinite_lifetime : ∀ w : Paths Z, lifetime w = ⊤
  full_rows : ∀ t x, R.transition t x univ = 1
  shift_measurable : Measurable (Function.uncurry (ShiftMarkov.shift (Z := Z)))
  shift_eval : ∀ s t (w : Paths Z), eval s (ShiftMarkov.shift t w) = eval (t+s) w
  shift_zero : ∀ w : Paths Z, ShiftMarkov.shift 0 w = w
  shift_add : ∀ s t (w : Paths Z), ShiftMarkov.shift t (ShiftMarkov.shift s w) = ShiftMarkov.shift (t+s) w
  mix : ∀ v : ProbabilityMeasure Z,
    (∀ t, mixFiltration R.law v t = completedAt (Mix R.law v) t) ∧
    (mixFiltration R.law v).IsRightContinuous ∧
    StrongAt (Mix R.law v) R.transition (mixFiltration R.law v) ∧
    QLCAt (Mix R.law v) (mixFiltration R.law v) ∧
    WholeAt (Mix R.law v) R.law ShiftMarkov.shift (mixFiltration R.law v)
  universal : (∀ t, universalFiltration R.law t = universalAt R.law t) ∧
    (universalFiltration R.law).IsRightContinuous
  link : ∀ (v : ProbabilityMeasure Z) t, universalAt R.law t ≤ completedAt (Mix R.law v) t
  universal_qlc : ∀ (v : ProbabilityMeasure Z) (σ : ℕ → Paths Z → WithTop ℝ≥0)
    (τ : Paths Z → WithTop ℝ≥0),
    (∀ n, IsStoppingTime (universalFiltration R.law) (σ n)) →
    IsStoppingTime (universalFiltration R.law) τ → Monotone σ → τ = ⨆ n, σ n →
    ∀ᵐ w ∂universalLaw R.law v, τ w < ⊤ →
      Tendsto (fun n => atStop (σ n) 0 w) atTop (𝓝 (atStop τ 0 w))
  universal_strong : ∀ (v : ProbabilityMeasure Z) τ, IsStoppingTime (universalFiltration R.law) τ →
    ∀ A, StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A →
    ∀ s B, MeasurableSet B →
      universalLaw R.law v ((A ∩ {w | τ w < ⊤}) ∩ (atStop τ s ⁻¹' B)) =
        ∫⁻ w in A ∩ {w | τ w < ⊤}, R.transition s (atStop τ 0 w) B ∂universalLaw R.law v
  universal_whole : ∀ (v : ProbabilityMeasure Z) τ, IsStoppingTime (universalFiltration R.law) τ →
    ∀ A, StoppedEvent (universalAmbient R.law) (universalFiltration R.law) τ A →
    ∀ C : Set (Paths Z), MeasurableSet C →
      universalLaw R.law v ((A ∩ {w | τ w < ⊤}) ∩ {w | ShiftMarkov.shift ((τ w).untopD 0) w ∈ C}) =
        ∫⁻ w in A ∩ {w | τ w < ⊤}, R.law (atStop τ 0 w) C ∂universalLaw R.law v

/-- The Hunt postcondition for the very same compact realization. -/
theorem compactHunt : CompactHunt R where
  probability := R.prob
  normal := R.normal
  cadlag := fun w => w.property
  infinite_lifetime := lifetime_eq_top
  full_rows := fun _ _ => measure_univ
  shift_measurable := measurable_uncurry_shift
  shift_eval := fun s t => ShiftMarkov.eval_shift t s
  shift_zero := ShiftMarkov.shift_zero
  shift_add := fun s t => ShiftMarkov.shift_add t s
  mix := fun v => ⟨fun _ => rfl, mixFiltration_rightContinuous R v, strongAt_mix R v,
    qlcAt_mix R v, wholeAt_mix R v⟩
  universal := ⟨fun _ => rfl, universalFiltration_rightContinuous R⟩
  link := universalAt_le_completedAt R.law
  universal_qlc := fun v => qlcAt_universalLaw R v
  universal_strong := fun v => strongAt_universalLaw R v
  universal_whole := fun v => wholeAt_universalLaw R v

open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)

/-- The nonempty Ginibre witness with the compact Hunt conditions attached. -/
theorem ginSpec_compactHunt :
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
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) ∧ CompactHunt R := by
  obtain ⟨c, K, hrep, J, N, hseed, hstrict, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths⟩ := Ginibre.Dyn.GinMarkovProcess.ginSpec_nonvacuous
  exact ⟨c, K, hrep, J, N, hseed, hstrict, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths, compactHunt R⟩

end Ginibre.Dirichlet.HuntProcess
