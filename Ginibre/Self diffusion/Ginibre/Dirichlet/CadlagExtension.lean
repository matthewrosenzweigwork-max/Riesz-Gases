import Ginibre.Dirichlet.RationalUpcrossings
import Ginibre.Dirichlet.PolarHitting
import Ginibre.Dirichlet.RationalSkeleton
import Mathlib.Topology.Order.Cadlag

/-! Right regularization of rational trajectories on compact continuity blocks. -/

noncomputable section

namespace Ginibre.Dirichlet.CadlagExtension

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
open ClosedForm ClosedForm.TestAlgebra RationalUpcrossings

abbrev Raw (Z : Type*) := ℚ≥0 → Z
abbrev Paths (Z : Type*) [TopologicalSpace Z] := {p : ℝ≥0 → Z // IsCadlag p}

private instance countableTime : Countable ℚ≥0 := Subtype.val_injective.countable

variable {Z : Type*} [TopologicalSpace Z]

/-- Continuous separating tests determine a limit on an eventually occupied compact block. -/
theorem exists_limit_on_block {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → Z}
    {K : Set Z} (hk : IsCompact K) (hw : ∀ᶠ i in l, w i ∈ K)
    {H : Set (Z → ℝ)} (hc : ∀ f ∈ H, ContinuousOn f K)
    (hs : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ f ∈ H, f x ≠ f y)
    (hl : ∀ f ∈ H, ∃ a, Tendsto (f ∘ w) l (𝓝 a)) :
    ∃ z ∈ K, Tendsto w l (𝓝 z) := by
  obtain ⟨z, hz, hcz⟩ := hk.exists_clusterPt (le_principal_iff.mpr (mem_map.mpr hw))
  refine ⟨z, hz, hk.tendsto_nhds_of_unique_mapClusterPt hw ?_⟩
  intro y hy hcy
  by_contra hne
  obtain ⟨f, hf, hdiff⟩ := hs y hy z hz hne
  obtain ⟨a, ha⟩ := hl f hf
  have val_eq {v : Z} (hv : v ∈ K) (hcv : ClusterPt v (map w l)) : f v = a := by
    let : (𝓝 v ⊓ map w l).NeBot := hcv
    have hwithin : 𝓝 v ⊓ map w l ≤ 𝓝[K] v :=
      le_inf inf_le_left (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr hw)))
    exact tendsto_nhds_unique ((hc f hf v hv).tendsto.mono_left hwithin)
      ((tendsto_map'_iff.mpr ha).mono_left inf_le_right)
  exact hdiff ((val_eq hy hcy).trans (val_eq hz hcz).symm)

private theorem right_Ioo {s a b : ℝ≥0} (ha : a ≤ s) (hb : s < b) :
    ∀ᶠ q : ℚ≥0 in right s, (q : ℝ≥0) ∈ Ioo a b := by
  filter_upwards [((nhdsGT_basis s).comap (fun q : ℚ≥0 => (q : ℝ≥0))).mem_of_mem hb] with q h
  exact ⟨ha.trans_lt h.1,h.2⟩

private theorem right_bound (t : ℝ≥0) : ∃ n : ℕ, ∀ᶠ q : ℚ≥0 in right t, (q : ℝ≥0) ≤ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ⟨n,(right_Ioo le_rfl hn).mono fun _ h => h.2.le⟩

private theorem left_bound (t : ℝ≥0) : ∃ n : ℕ, ∀ᶠ q : ℚ≥0 in left t, (q : ℝ≥0) ≤ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨n, ?_⟩
  have h : ∀ᶠ q : ℚ≥0 in left t, (q : ℝ≥0) ∈ Iio t := tendsto_comap self_mem_nhdsWithin
  exact h.mono fun _ hq => le_trans (le_of_lt hq) hn.le

private theorem right_inside {w : Raw Z} {v : ℝ≥0 → Z}
    (hr : ∀ t, Tendsto w (right t) (𝓝 (v t))) {F : Set Z} (hF : IsClosed F)
    {a b : ℝ≥0} (hw : ∀ q : ℚ≥0, (q : ℝ≥0) ∈ Ioo a b → w q ∈ F)
    {s : ℝ≥0} (hs : s ∈ Ioo a b) : v s ∈ F := by
  let := right_neBot s
  exact hF.mem_of_tendsto (hr s) ((right_Ioo hs.1.le hs.2).mono hw)

private theorem left_of_rational [RegularSpace Z] {w : Raw Z} {v : ℝ≥0 → Z}
    (hr : ∀ t, Tendsto w (right t) (𝓝 (v t))) {t : ℝ≥0} (ht : 0 < t)
    {z : Z} (hz : Tendsto w (left t) (𝓝 z)) : Tendsto v (𝓝[<] t) (𝓝 z) := by
  apply (closed_nhds_basis z).tendsto_right_iff.mpr
  rintro F ⟨hn,hF⟩
  have hb := nhdsLT_basis_of_exists_lt (show ∃ s, s < t from ⟨0,ht⟩)
  obtain ⟨a,ha,hall⟩ := (hb.comap (fun q : ℚ≥0 => (q : ℝ≥0))).mem_iff.mp (hz hn)
  filter_upwards [hb.mem_of_mem ha] with s hs
  exact right_inside hr hF (fun q h => hall h) hs

/-- Taking rational right limits preserves both one-sided limits in real time. -/
theorem cadlag_of_rational_limits [RegularSpace Z] {w : Raw Z} {v : ℝ≥0 → Z}
    (hr : ∀ t, Tendsto w (right t) (𝓝 (v t)))
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ z, Tendsto w (left t) (𝓝 z)) : IsCadlag v := by
  constructor
  · intro t
    apply (closed_nhds_basis (v t)).tendsto_right_iff.mpr
    rintro F ⟨hn,hF⟩
    obtain ⟨b,hb,hall⟩ := ((nhdsGT_basis t).comap (fun q : ℚ≥0 => (q : ℝ≥0))).mem_iff.mp (hr t hn)
    filter_upwards [(nhdsGT_basis t).mem_of_mem hb] with s hs
    exact right_inside hr hF (fun q h => hall h) hs
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨z,hz⟩ := hl t ht
      exact ⟨z,left_of_rational hr ht hz⟩
    · have he : t = 0 := le_antisymm (le_of_not_gt ht) (bot_le : 0 ≤ t)
      subst t
      exact ⟨v 0, by simp⟩

/-- A pointwise right-limit choice on a measurable event gives a measurable path map.
The extension is the constant path at the initial observation on the complement. -/
theorem measurable_extension [MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {A : Set (Raw Z)} (hA : MeasurableSet A)
    (hR : ∀ w ∈ A, ∀ t, ∃ z, Tendsto w (right t) (𝓝 z))
    (hL : ∀ w ∈ A, ∀ t, 0 < t → ∃ z, Tendsto w (left t) (𝓝 z)) :
    ∃ X : Raw Z → Paths Z, Measurable X ∧
      ∀ w ∈ A, ∀ t, Tendsto w (right t) (𝓝 ((X w).val t)) := by
  classical
  let v (w : Raw Z) (t : ℝ≥0) := if h : w ∈ A then (hR w h t).choose else w 0
  have hr (w : Raw Z) (h : w ∈ A) (t : ℝ≥0) : Tendsto w (right t) (𝓝 (v w t)) := by
    simpa [v, h] using (hR w h t).choose_spec
  have hc (w : Raw Z) : IsCadlag (v w) := by
    by_cases h : w ∈ A
    · exact cadlag_of_rational_limits (hr w h) (hL w h)
    · simp [v, h, IsCadlag.const]
  refine ⟨fun w => ⟨v w, hc w⟩, Measurable.subtype_mk ?_, hr⟩
  apply Measurable.of_eval
  intro t
  let _ := right_neBot t
  have : (right t).IsCountablyGenerated := by unfold right; infer_instance
  apply measurable_of_tendsto_metrizable' (right t)
    (f := fun q : ℚ≥0 => A.piecewise (fun w : Raw Z => w q) (fun w => w 0))
    (fun q => Measurable.piecewise hA (measurable_pi_apply q) (measurable_pi_apply 0))
  apply tendsto_pi_nhds.mpr
  intro w
  by_cases h : w ∈ A
  · simpa [piecewise, h] using hr w h t
  · simp [piecewise,h,v]

variable [MeasurableSpace Z] [CompactSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [MetrizableSpace Z]
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    {m : Measure Z} [IsFiniteMeasure m] {G : ClosedForm (Lp ℝ 2 m) D}
    {J : G.AnalyticKernels} {N : Set Z} (reg : KernelRegularity.Data G J N)
    {P : Kernel Z (Raw Z)} [IsMarkovKernel P]

omit [CompactSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  [IsFiniteMeasure m] [IsMarkovKernel P] in
private theorem safe_paths (hP : PolarHitting.IsRationalMarkovLaw J P)
    (x : Z) (hx : x ∈ reg.safe) : ∀ᵐ w ∂P x, ∀ q, w q ∈ reg.safe := by
  apply ae_all_iff.mpr
  intro q
  by_cases hz : q = 0
  · subst q
    exact (hP.initial x).mono fun _ h => h.symm ▸ hx
  · apply ae_iff.mpr
    have h := hP.ordinary x 0 q univ MeasurableSet.univ reg.safeᶜ reg.borel.compl
    simp only [univ_inter, zero_add, Measure.restrict_univ] at h
    change P x ((fun w : Raw Z => w q) ⁻¹' reg.safeᶜ) = 0
    rw [h]
    apply (lintegral_congr_ae _).trans lintegral_zero
    filter_upwards [hP.initial x] with w hw
    rw [hw]
    exact (reg.invariant x hx).1 ⟨q.val, by exact_mod_cast pos_iff_ne_zero.mpr hz⟩

/-- Compact containment and the scalar upcrossing event give one measurable extension
and rational one-sided limits everywhere on a common event. -/
theorem exists_extension (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hP : PolarHitting.IsRationalMarkovLaw J P) :
    ∃ (Y : Set Z) (A : Set (Raw Z)) (X : Raw Z → Paths Z),
    MeasurableSet Y ∧ Y ⊆ reg.safe ∧ G.cap Yᶜ = 0 ∧ MeasurableSet A ∧
    (∀ x ∈ Y, ∀ᵐ w ∂P x, w ∈ A) ∧ Measurable X ∧
    ∀ w ∈ A,
      (∀ t, Tendsto w (right t) (𝓝 ((X w).val t))) ∧
      (∀ t, 0 < t → ∃ z, Tendsto w (left t) (𝓝 z)) ∧
      (∀ n : ℕ, ∃ k, (∀ q : ℚ≥0, (q : ℝ≥0) ≤ n → w q ∈ reg.Fk k) ∧
        ∀ t : ℝ≥0, t ≤ n → (X w).val t ∈ reg.Fk k) := by
  obtain ⟨L,Y,_,hK,hY,hsub,hcap,hC,hfull⟩ :=
    PolarHitting.exists_compact_containment J hD hreg hP reg
  obtain ⟨B,hB,hBF,hlim⟩ := exists_resolvent_event reg (fun x => P x)
    (fun _ _ => inferInstance) (fun x _ => hP.ordinary x) (safe_paths reg hP)
  let A := PolarHitting.containmentEvent L ∩ B
  have hA : MeasurableSet A := hC.inter hB
  have get {w : Raw Z} (hw : w ∈ A) {l : Filter ℚ≥0} [l.NeBot]
      (hbd : ∃ n : ℕ, ∀ᶠ q : ℚ≥0 in l, (q : ℝ≥0) ≤ n)
      (hh : ∀ b ∈ reg.H, ∃ z, Tendsto (fun q => R G J b (w q)) l (𝓝 z)) :
      ∃ z, Tendsto w l (𝓝 z) := by
    obtain ⟨n,hn⟩ := hbd
    obtain ⟨k,hk⟩ := hw.1 n
    let H := (R G J) '' reg.H
    refine (exists_limit_on_block (H := H) (hK k).1 (hn.mono hk) ?_ ?_ ?_).imp
      fun z h => h.2
    · rintro _ ⟨b,hb,rfl⟩
      exact (reg.cont k _ (reg.alg.2.2.2.2.2 b hb)).mono (hK k).2.1
    · intro x hx y hy hne
      exact reg.resolventSep x (reg.safeSub ((hK k).2.2 hx))
        y (reg.safeSub ((hK k).2.2 hy)) hne
    · rintro _ ⟨b,hb,rfl⟩
      exact hh b hb
  have hr (w : Raw Z) (hw : w ∈ A) (t : ℝ≥0) : ∃ z, Tendsto w (right t) (𝓝 z) := by
    let _ := right_neBot t
    exact get hw (right_bound t) fun b hb => (hlim w hw.2 b hb).1.1 t
  have hl (w : Raw Z) (hw : w ∈ A) (t : ℝ≥0) (ht : 0 < t) :
      ∃ z, Tendsto w (left t) (𝓝 z) := by
    let _ := left_neBot ht
    exact get hw (left_bound t) fun b hb => (hlim w hw.2 b hb).1.2 t ht
  obtain ⟨X,hX,hXR⟩ := measurable_extension hA hr hl
  refine ⟨Y,A,X,hY,hsub,hcap,hA,?_,hX,?_⟩
  · intro x hx
    exact (hfull x hx).and (hBF x (hsub hx))
  · intro w hw
    refine ⟨hXR w hw,hl w hw,?_⟩
    intro n
    obtain ⟨k,hk⟩ := hw.1 (n+1)
    refine ⟨k,fun q hq => (hK k).2.1 (hk q (by exact_mod_cast hq.trans (Nat.cast_le.mpr (Nat.le_succ n)))),?_⟩
    intro t ht
    let _ := right_neBot t
    apply (reg.compact k).isClosed.mem_of_tendsto (hXR w hw t)
    have hlt : t < (n:ℝ≥0) + 1 := lt_of_le_of_lt ht (lt_add_one _)
    exact (right_Ioo le_rfl hlt).mono fun q hq => (hK k).2.1 (hk q (by simpa using hq.2.le))

private def step (k : ℕ) : ℚ≥0 := ⟨(reg.time k).val,(reg.time k).property.le⟩

omit [CompactSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  [IsFiniteMeasure m] in
private theorem shifted_time (t : ℚ≥0) :
    Tendsto (fun k => t + step reg k)
      atTop (right (t : ℝ≥0)) := by
  apply tendsto_comap_iff.mpr
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hs : Tendsto (fun k => ((step reg k : ℚ≥0) : ℝ≥0)) atTop (𝓝 0) := by
      apply NNReal.tendsto_coe.mp
      exact reg.zeroLimit
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (t : ℝ≥0))).add hs
  · exact Eventually.of_forall fun k => by
      change (t : ℝ≥0) < ((t + step reg k : ℚ≥0) : ℝ≥0)
      exact_mod_cast (lt_add_of_pos_right t (show 0 < step reg k from (reg.time k).property))

omit [SecondCountableTopology Z] in
private theorem measure_eq_dense {B : Set C(Z, ℝ)} (hd : Dense B)
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ b ∈ B, (∫ z, b z ∂μ) = ∫ z, b z ∂ν) : μ = ν := by
  have hc (M : Measure Z) [IsFiniteMeasure M] : Continuous (fun f : C(Z,ℝ) => ∫ y, f y ∂M) := by
    let I := ContinuousMap.toLp (E := ℝ) 1 M ℝ
    exact (continuous_integral.comp I.continuous).congr fun f =>
      integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) M (𝕜 := ℝ) f)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    (isClosed_eq (hc μ) (hc ν)).closure_subset_iff.mpr h (hd f.toContinuousMap)

omit [SecondCountableTopology Z] [MetrizableSpace Z] [IsFiniteMeasure m] in
private theorem markov_setIntegral (hP : PolarHitting.IsRationalMarkovLaw J P)
    (x : Z) (t s : ℚ≥0) (B : Set Z) (hB : MeasurableSet B) (b : C(Z,ℝ)) :
    let M := (P x).restrict ((fun w : Raw Z => w t) ⁻¹' B)
    (∫ w, b (w (t+s)) ∂M) = ∫ w, act (J.p (s : ℝ≥0)) b (w t) ∂M := by
  intro M
  let κ := (J.p (s : ℝ≥0)).comap (fun w : Raw Z => w t) (measurable_pi_apply _)
  let η := Kernel.const Unit M
  have ht : @Measurable _ _ (PolarHitting.past t) _ (fun w : Raw Z => w t) :=
    Measurable.of_comap_le (le_iSup (fun r : {q : ℚ≥0 // q ≤ t} =>
      MeasurableSpace.comap (fun w : Raw Z => w r.val) inferInstance) ⟨t,le_rfl⟩)
  have he : M.map (fun w => w (t+s)) = (κ ∘ₖ η) () := by
    ext C hC
    rw [Measure.map_apply (measurable_pi_apply _) hC, Kernel.comp_apply' _ _ _ hC,
      Kernel.const_apply, Measure.restrict_apply ((measurable_pi_apply _) hC), inter_comm]
    exact hP.ordinary x t s _ (ht hB) C hC
  rw [← integral_map (measurable_pi_apply _).aemeasurable b.continuous.measurable.aestronglyMeasurable, he]
  apply Kernel.integral_comp
  exact Integrable.of_bound b.continuous.measurable.aestronglyMeasurable ‖b‖
    (.of_forall fun z => b.norm_coe_le_norm z)

omit [IsFiniteMeasure m] in
/-- FOT 7.2.3(ii). The regularized rational coordinate equals the raw coordinate
simultaneously at all rational times under each indicated starting law. -/
theorem ae_agree_rationals (hP : PolarHitting.IsRationalMarkovLaw J P) {x : Z}
    (hx : x ∈ reg.safe) {X : Raw Z → Paths Z} (hX : Measurable X)
    (hR : ∀ᵐ w ∂P x, ∀ t, Tendsto w (right t) (𝓝 ((X w).val t))) :
    ∀ᵐ w ∂P x, ∀ t : ℚ≥0, (X w).val (t : ℝ≥0) = w t := by
  apply ae_all_iff.mpr
  intro t
  let a (w : Raw Z) := w t
  let v (w : Raw Z) := (X w).val (t : ℝ≥0)
  have ha : Measurable a := measurable_pi_apply _
  have hv : Measurable v := (measurable_pi_apply _).comp (measurable_subtype_coe.comp hX)
  let s := step reg
  have he (B : Set Z) (hB : MeasurableSet B) :
      ((P x).restrict (a ⁻¹' B)).map v = ((P x).restrict (a ⁻¹' B)).map a := by
    let M := (P x).restrict (a ⁻¹' B)
    apply measure_eq_dense reg.Bdense
    intro b hb
    rw [integral_map hv.aemeasurable b.continuous.measurable.aestronglyMeasurable,
      integral_map ha.aemeasurable b.continuous.measurable.aestronglyMeasurable]
    have h1 : Tendsto (fun k => ∫ w, b (w (t+s k)) ∂M) atTop (𝓝 (∫ w, b (v w) ∂M)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
        (fun k => (b.continuous.measurable.comp (measurable_pi_apply _)).aestronglyMeasurable)
        (integrable_const _)
      · exact fun k => .of_forall fun w => b.norm_coe_le_norm _
      · filter_upwards [ae_restrict_of_ae hR] with w hw
        exact b.continuous.continuousAt.tendsto.comp ((hw _).comp (shifted_time reg t))
    have h2 : Tendsto (fun k => ∫ w, act (J.p (s k : ℝ≥0)) b (w t) ∂M)
        atTop (𝓝 (∫ w, b (a w) ∂M)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
        (fun k => ((measurable_act _ b.continuous.measurable).comp ha).aestronglyMeasurable)
        (integrable_const _)
      · intro k
        refine .of_forall fun w => (norm_integral_le_of_norm_le_const
          (.of_forall fun z => b.norm_coe_le_norm z)).trans ?_
        rw [measureReal_def]
        exact mul_le_of_le_one_right (norm_nonneg _) (by
          simpa using ENNReal.toReal_mono (by simp) (J.p_mass _ (w t)))
      · filter_upwards [ae_restrict_of_ae (safe_paths reg hP x hx)] with w hw
        exact (reg.limits _ (reg.alg.1 _ hb) _ (reg.safeSub (hw t))).1
    exact tendsto_nhds_unique (h1.congr fun k => markov_setIntegral hP x t (s k) B hB b) h2
  have hp : (P x).map (fun w => (a w,v w)) = (P x).map (fun w => (a w,a w)) := by
    apply Measure.ext_prod
    intro B C hB hC
    have h := congrArg (fun M : Measure Z => M C) (he B hB)
    simpa only [Measure.map_apply (ha.prodMk hv) (hB.prod hC),
      Measure.map_apply (ha.prodMk ha) (hB.prod hC), mk_preimage_prod,
      Measure.map_apply hv hC, Measure.map_apply ha hC,
      Measure.restrict_apply (hv hC), Measure.restrict_apply (ha hC), inter_comm] using h
  have hdiag : ∀ᵐ z ∂(P x).map (fun w => (a w,v w)), z.2 = z.1 := by
    rw [hp, ae_map_iff (ha.prodMk ha).aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)]
    exact .of_forall fun _ => rfl
  exact (ae_map_iff (ha.prodMk hv).aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)).mp hdiag

omit [SecondCountableTopology Z] [MetrizableSpace Z] in
/-- Simultaneous FOT 7.2.4 refinement: every bounded-horizon rational limit lies
in the same co-polar set of starts. The exceptional event is Borel. -/
theorem stable_refinement (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hP : PolarHitting.IsRationalMarkovLaw J P) {S : Set Z} (hSm : MeasurableSet S)
    (hSc : G.cap Sᶜ = 0) :
    ∃ (Y : Set Z) (B : Set (Raw Z)), MeasurableSet Y ∧ Y ⊆ S ∧ G.cap Yᶜ = 0 ∧
      MeasurableSet B ∧ (∀ x ∈ Y, P x B = 0) ∧
      ∀ w ∉ B, ∀ (l : Filter ℚ≥0) [l.NeBot] (n : ℕ),
        (∀ᶠ q : ℚ≥0 in l, (q : ℝ≥0) ≤ n) → ∀ z, Tendsto w l (𝓝 z) → z ∈ Y := by
  classical
  let Good := {s : Set Z // MeasurableSet s ∧ G.cap sᶜ = 0}
  have refineOne (s : Good) : ∃ (s' : Good) (bad : Set (Raw Z)),
      s'.val ⊆ s.val ∧ MeasurableSet bad ∧ (∀ x ∈ s'.val, P x bad = 0) ∧
      ∀ w ∉ bad, ∀ (l : Filter ℚ≥0) [l.NeBot] (n : ℕ),
        (∀ᶠ q : ℚ≥0 in l, (q : ℝ≥0) ≤ n) → ∀ z, Tendsto w l (𝓝 z) → z ∈ s.val := by
    obtain ⟨O,Y,_,hO,_,hbm,hm,hsub,hcap,hnull⟩ :=
      PolarHitting.exists_polar_hitEnvelope J hD hreg hP s.property.2 s.property.2
    refine ⟨⟨Y,hm,hcap⟩,PolarHitting.hitEnvelope O,hsub,hbm,hnull,?_⟩
    intro w hw l _ n hn z hz
    by_contra hbad
    exact hw (PolarHitting.mem_hitEnvelope_of_tendsto (fun k => (hO k).1)
      (fun k => (hO k).2 hbad) (q := id) n hn hz)
  choose next bad hnext using refineOne
  let chain : ℕ → Good := Nat.rec ⟨S,hSm,hSc⟩ (fun _ s => next s)
  let Y := ⋂ k, (chain k).val
  let B := ⋃ k, bad (chain k)
  refine ⟨Y,B,MeasurableSet.iInter (fun k => (chain k).property.1),?_,?_,
    MeasurableSet.iUnion (fun k => (hnext (chain k)).2.1),?_,?_⟩
  · exact iInter_subset (fun k => (chain k).val) 0
  · change (G.capacityOuterMeasure hD) (⋂ k, (chain k).val)ᶜ = 0
    rw [compl_iInter]
    exact measure_iUnion_null fun k => (chain k).property.2
  · intro x hx
    refine measure_iUnion_null fun k => (hnext (chain k)).2.2.1 x ?_
    exact mem_iInter.mp hx (k+1)
  · intro w hw l _ n hn z hz
    exact mem_iInter.mpr fun k => (hnext (chain k)).2.2.2 w
      (fun h => hw (mem_iUnion.mpr ⟨k,h⟩)) l n hn z hz

/-- C1 and C2 on the input rational law. The single Borel event carries rational
agreement, all real values, rational and real left limits, and compact containment. -/
theorem exists_stable_extension (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (S : RationalSkeleton.Skeleton G J reg) :
    ∃ (Y : Set Z) (A : Set (Raw Z)) (X : Raw Z → Paths Z),
    MeasurableSet Y ∧ Y ⊆ reg.safe ∧ G.cap Yᶜ = 0 ∧ MeasurableSet A ∧
    (∀ x ∈ Y, ∀ᵐ w ∂S.law x, w ∈ A) ∧ Measurable X ∧
    ∀ w ∈ A,
      (∀ q : ℚ≥0, (X w).val (q : ℝ≥0) = w q) ∧
      (∀ t, Tendsto w (right t) (𝓝 ((X w).val t)) ∧ (X w).val t ∈ Y) ∧
      (∀ t, 0 < t → ∃ z ∈ Y, Tendsto w (left t) (𝓝 z) ∧ Tendsto (X w).val (𝓝[<] t) (𝓝 z)) ∧
      (∀ n : ℕ, ∃ k, (∀ q : ℚ≥0, (q : ℝ≥0) ≤ n → w q ∈ reg.Fk k) ∧
        ∀ t : ℝ≥0, t ≤ n → (X w).val t ∈ reg.Fk k) := by
  let P := S.law
  let _ := S.prob
  have hP : PolarHitting.IsRationalMarkovLaw J P := by
    refine ⟨fun x => ?_,S.ordinary⟩
    have hx : ∀ᵐ z ∂(P x).map (fun w => w 0), z = x := by
      rw [show (P x).map (fun w => w 0) = Measure.dirac x from S.start x]
      simp
    exact (ae_map_iff (f := fun w : Raw Z => w 0) (p := fun z => z = x)
      (measurable_pi_apply 0).aemeasurable (measurableSet_singleton x)).mp hx
  obtain ⟨S₀,A,X,hSm,hsub,hSc,hA,hfull,hX,hlim⟩ := exists_extension reg hD hreg hP
  obtain ⟨Y,B,hY,hYS,hcap,hB,hnull,hstable⟩ := stable_refinement hD hreg hP hSm hSc
  let agree := {w : Raw Z | ∀ q : ℚ≥0, (X w).val (q : ℝ≥0) = w q}
  have hm : MeasurableSet agree := by
    simp only [agree, ofPred_forall]
    exact MeasurableSet.iInter fun q : ℚ≥0 => measurableSet_eq_fun
      ((measurable_pi_apply (q : ℝ≥0)).comp (measurable_subtype_coe.comp hX)) (measurable_pi_apply q)
  refine ⟨Y,A ∩ Bᶜ ∩ agree,X,hY,hYS.trans hsub,hcap,(hA.inter hB.compl).inter hm,?_,hX,?_⟩
  · intro x hx
    have h₁ := hfull x (hYS hx)
    have h₂ : ∀ᵐ w ∂P x, w ∈ Bᶜ := measure_eq_zero_iff_ae_notMem.mp (hnull x hx)
    have h₃ := ae_agree_rationals reg hP (hsub (hYS hx)) hX
      (h₁.mono fun w hw => (hlim w hw).1)
    exact (h₁.and h₂).and h₃
  · intro w hw
    obtain ⟨hr,hl,hc⟩ := hlim w hw.1.1
    refine ⟨hw.2,?_,?_,hc⟩
    · intro t
      obtain ⟨n,hn⟩ := right_bound t
      let _ := right_neBot t
      exact ⟨hr t,hstable w hw.1.2 (right t) n hn _ (hr t)⟩
    · intro t ht
      obtain ⟨n,hn⟩ := left_bound t
      obtain ⟨z,hz⟩ := hl t ht
      let _ := left_neBot ht
      exact ⟨z,hstable w hw.1.2 (left t) n hn z hz,hz,left_of_rational hr ht hz⟩

end Ginibre.Dirichlet.CadlagExtension
