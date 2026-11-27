import Ginibre.Limit.ExpBound
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Weak convergence of the ordered Campbell measures on a bounded mark window -/

namespace GinibreLimit.BoundedMark

open MeasureTheory ProbabilityTheory Filter Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open scoped ENNReal BoundedContinuousFunction

noncomputable section

abbrev MarkedThree := (Fin 3 → ℂ) × Conf

/-- The unnormalised third Campbell measure with all three marks in the open disk. -/
def beta (κ : Option ℕ) (a : ℂ) (r : ℝ) : FiniteMeasure MarkedThree :=
  ⟨(Gamma (law κ : Measure Conf) 3).restrict (marksIn 3 (Metric.ball a r)), by
    apply isFiniteMeasure_Gamma_window _ _ measurableSet_ball
    exact (lintegral_facCount_law_le κ 3 measurableSet_ball Metric.isBounded_ball).trans_lt
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))⟩

@[simp] theorem beta_coe (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    (beta κ a r : Measure MarkedThree) =
      (Gamma (law κ : Measure Conf) 3).restrict {y | ∀ j, y.1 j ∈ Metric.ball a r} := rfl

/-- The mass is the expected third falling factorial of the open-window count. -/
theorem beta_mass (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    (beta κ a r : Measure MarkedThree) univ =
      ∫⁻ ξ, Moments.facCount 3 (Metric.ball a r) ξ ∂(law κ : Measure Conf) :=
  Gamma_window _ _ measurableSet_ball

private def windowKernel (D : Set ℂ) (hD : MeasurableSet D) : Kernel Conf MarkedThree :=
  (campbellKernel 3).restrict (measurableSet_marksIn 3 hD)

private theorem windowKernel_mass {D : Set ℂ} (hD : MeasurableSet D) (ξ : Conf) :
    windowKernel D hD ξ univ = Moments.facCount 3 D ξ := by
  rw [windowKernel, Kernel.restrict_apply, Measure.restrict_apply_univ]
  exact campbellKernel_marksIn 3 ξ hD

/-- The ordered window sum, expressed as integration against the restricted Campbell kernel. -/
def windowSum (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) (ξ : Conf) : ℝ :=
  ∫ y, F y ∂windowKernel (Metric.ball a r) measurableSet_ball ξ

theorem measurable_windowSum (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) :
    Measurable (windowSum F a r) :=
  (F.continuous.measurable.stronglyMeasurable.integral_kernel).measurable

private abbrev InWindow (ξ : Conf) (D : Set ℂ) := {u : Occ ξ // u.1 ∈ D}

private abbrev WindowData (D : Set ℂ) (n : ℕ) :=
  {q : Conf × (Fin n → ℂ) // q.1.toMeasure.restrict D = conf q.2 ∧ ∀ j, q.2 j ∈ D}

private def occurrenceFiber (ξ : Conf) {D : Set ℂ} {z : ℂ} (hz : z ∈ D) :
    Fin (mult ξ z) ≃ {u : InWindow ξ D // u.1.1 = z} where
  toFun j := ⟨⟨⟨z, j⟩, hz⟩, rfl⟩
  invFun u := u.2 ▸ u.1.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨w, j⟩, hw⟩, he⟩
    change w = z at he
    subst w
    rfl

private def windowFiberEquiv {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D)
    (q : WindowData D n) (z : ℂ) :
    {j : Fin n // q.1.2 j = z} ≃ {u : InWindow q.1.1 D // u.1.1 = z} := by
  classical
  by_cases hz : z ∈ D
  · have h := measure_singleton_eq_card q.1.1 hD q.2.1 hz
    rw [← mult_cast] at h
    have hc : Fintype.card {j : Fin n // q.1.2 j = z} = Fintype.card (Fin (mult q.1.1 z)) := by
      rw [Fintype.card_subtype, Fintype.card_fin]
      exact_mod_cast h.symm
    exact (Fintype.equivOfCardEq hc).trans (occurrenceFiber _ hz)
  · let : IsEmpty {j : Fin n // q.1.2 j = z} :=
      ⟨fun j => hz (j.2 ▸ q.2.2 j.1)⟩
    let : IsEmpty {u : InWindow q.1.1 D // u.1.1 = z} :=
      ⟨fun u => hz (u.2 ▸ u.1.2)⟩
    exact Equiv.equivOfIsEmpty _ _

private def windowEquiv {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D) (q : WindowData D n) :
    Fin n ≃ InWindow q.1.1 D :=
  Equiv.ofFiberEquiv (windowFiberEquiv hD q)

private lemma windowEquiv_value {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D)
    (q : WindowData D n) (j : Fin n) :
    (windowEquiv hD q j).1.1 = q.1.2 j :=
  Equiv.ofFiberEquiv_map (windowFiberEquiv hD q) j

private def windowEmbEquiv {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D)
    (q : WindowData D n) :
    (Fin 3 ↪ Fin n) ≃ {e : Fin 3 ↪ Occ q.1.1 // ∀ j, (e j).1 ∈ D} where
  toFun e :=
    ⟨(e.trans (windowEquiv hD q).toEmbedding).trans (Function.Embedding.subtype _),
      fun j => (windowEquiv hD q (e j)).2⟩
  invFun e :=
    (⟨fun j => ⟨e.1 j, e.2 j⟩, fun i j hij => e.1.injective (congrArg Subtype.val hij)⟩ :
      Fin 3 ↪ InWindow q.1.1 D).trans (windowEquiv hD q).symm.toEmbedding
  left_inv e := by
    apply Function.Embedding.ext
    intro j
    exact (windowEquiv hD q).symm_apply_apply (e j)
  right_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    exact congrArg (Subtype.val : InWindow q.1.1 D → Occ q.1.1)
      ((windowEquiv hD q).apply_symm_apply ⟨e.1 j, e.2 j⟩)

private lemma tuple_windowEmbEquiv {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D)
    (q : WindowData D n) (e : Fin 3 ↪ Fin n) :
    tuple q.1.1 (windowEmbEquiv hD q e).1 = q.1.2 ∘ e :=
  funext fun j => windowEquiv_value hD q (e j)

private theorem windowKernel_eq_sum {D : Set ℂ} {n : ℕ} (hD : MeasurableSet D)
    (q : WindowData D n) :
    windowKernel D hD q.1.1 = ∑ e : Fin 3 ↪ Fin n,
      Measure.dirac (tuple q.1.1 (windowEmbEquiv hD q e).1,
        erase q.1.1 (windowEmbEquiv hD q e).1) := by
  classical
  apply Measure.ext
  intro A hA
  rw [windowKernel, Kernel.restrict_apply, Measure.restrict_apply hA,
    ← lintegral_indicator_one (hA.inter (measurableSet_marksIn 3 hD)),
    lintegral_campbellKernel 3 q.1.1 ((measurable_one).indicator
      (hA.inter (measurableSet_marksIn 3 hD)))]
  let Good : Set (Fin 3 ↪ Occ q.1.1) := {e | ∀ j, (e j).1 ∈ D}
  let f (e : Fin 3 ↪ Occ q.1.1) : ℝ≥0∞ :=
    A.indicator 1 (tuple q.1.1 e, erase q.1.1 e)
  have hf (e : Fin 3 ↪ Occ q.1.1) :
      (A ∩ marksIn 3 D).indicator (1 : MarkedThree → ℝ≥0∞) (tuple q.1.1 e, erase q.1.1 e) =
        Good.indicator f e := by
    by_cases he : e ∈ Good
    · have hm : (tuple q.1.1 e, erase q.1.1 e) ∈ marksIn 3 D := he
      simp [f, Set.indicator, hm, he]
    · have hm : (tuple q.1.1 e, erase q.1.1 e) ∉ marksIn 3 D := he
      simp [Set.indicator, hm, he]
  simp_rw [hf]
  have hreindex := (windowEmbEquiv hD q).tsum_eq (fun e : Good => f e.1)
  rw [← tsum_subtype Good f]
  calc
    _ = ∑' e : Fin 3 ↪ Fin n, f (windowEmbEquiv hD q e).1 := hreindex.symm
    _ = _ := by
      rw [tsum_fintype, Measure.coe_finsetSum, Finset.sum_apply]
      simp only [f, Measure.dirac_apply' _ hA]

private theorem windowSum_eq_sum (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) {n : ℕ}
    (q : WindowData (Metric.ball a r) n) :
    windowSum F a r q.1.1 = ∑ e : Fin 3 ↪ Fin n,
      F (tuple q.1.1 (windowEmbEquiv measurableSet_ball q e).1,
        erase q.1.1 (windowEmbEquiv measurableSet_ball q e).1) := by
  rw [windowSum, windowKernel_eq_sum measurableSet_ball q,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem continuous_windowSum_data (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) (n : ℕ) :
    Continuous (fun q : WindowData (Metric.ball a r) n => windowSum F a r q.1.1) := by
  rw [continuous_iff_continuousAt]
  intro q
  simp_rw [ContinuousAt, windowSum_eq_sum]
  refine tendsto_finsetSum _ fun e _ => ?_
  let emb (p : WindowData (Metric.ball a r) n) := (windowEmbEquiv measurableSet_ball p e).1
  have hx : Tendsto (fun p : WindowData (Metric.ball a r) n => p.1.1) (𝓝 q) (𝓝 q.1.1) :=
    continuous_subtype_val.fst.continuousAt
  have hp : Tendsto (fun p : WindowData (Metric.ball a r) n => tuple p.1.1 (emb p))
      (𝓝 q) (𝓝 (tuple q.1.1 (emb q))) := by
    simp_rw [emb, tuple_windowEmbEquiv]
    exact (continuous_pi fun j => (continuous_apply (e j)).comp
      continuous_subtype_val.snd).continuousAt
  have he : Tendsto (fun p : WindowData (Metric.ball a r) n => erase p.1.1 (emb p))
      (𝓝 q) (𝓝 (erase q.1.1 (emb q))) :=
    tendsto_erase hx hp (fun p => toMeasure_eq_rest_add p.1.1 (emb p))
      (toMeasure_eq_rest_add q.1.1 (emb q))
  exact (F.continuous.tendsto _).comp (hp.prodMk_nhds he)

private lemma conf_restrict_eq {n : ℕ} {D : Set ℂ} (hD : MeasurableSet D)
    (b : Fin n → ℂ) (hb : ∀ j, b j ∈ D) : (conf b).restrict D = conf b := by
  apply Measure.ext
  intro A hA
  simp only [Measure.restrict_apply hA, conf, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (hA.inter hD), Measure.dirac_apply' _ hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : b j ∈ A
  · rw [indicator_of_mem (show b j ∈ A ∩ D from ⟨hj, hb j⟩), indicator_of_mem hj]
  · rw [indicator_of_notMem (fun h : b j ∈ A ∩ D => hj h.1), indicator_of_notMem hj]

private lemma restrict_ball_eq_conf {ξ : Conf} {a : ℂ} {r : ℝ} {n : ℕ} {b : Fin n → ℂ}
    (hb : ∀ j, b j ∈ Metric.ball a r)
    (h : ξ.toMeasure.restrict (Metric.closedBall a r) = conf b) :
    ξ.toMeasure.restrict (Metric.ball a r) = conf b := by
  rw [← Measure.restrict_restrict_of_subset Metric.ball_subset_closedBall, h,
    conf_restrict_eq measurableSet_ball b hb]

/-- The ordered sum is continuous at any configuration with zero count on the boundary sphere.
The matching argument keeps multiplicities. -/
theorem continuousAt_windowSum (F : MarkedThree →ᵇ ℝ) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Conf) (hS : ξ.toMeasure (Metric.sphere a r) = 0) :
    ContinuousAt (windowSum F a r) ξ := by
  have hfront : ξ.toMeasure (frontier (Metric.closedBall a r)) = 0 := by
    rw [frontier_closedBall a hr.ne']
    exact hS
  obtain ⟨n, x, hx, hxball, hmatch⟩ := window_matching (ξs := id) tendsto_id a hr.ne' hfront
  let q : WindowData (Metric.ball a r) n := ⟨(ξ, x), restrict_ball_eq_conf hxball hx, hxball⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hclose : {p : WindowData (Metric.ball a r) n |
      dist (windowSum F a r p.1.1) (windowSum F a r ξ) < ε} ∈ 𝓝 q :=
    (Metric.tendsto_nhds.1 ((continuous_windowSum_data F a r n).continuousAt (x := q))) ε hε
  obtain ⟨S, hS, hsub⟩ := (mem_nhds_subtype _ _ _).1 hclose
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hS
  have hVball : {b : Fin n → ℂ | ∀ j, b j ∈ Metric.ball a r} ∈ 𝓝 x := by
    exact eventually_all.2 fun j =>
      (continuous_apply j).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hxball j))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hVball)
  filter_upwards [hU, hmatch δ hδ] with η hη ⟨b, hb, _, hdist⟩
  have hbV : b ∈ V ∩ {b : Fin n → ℂ | ∀ j, b j ∈ Metric.ball a r} :=
    hδsub (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 hdist))
  let p : WindowData (Metric.ball a r) n := ⟨(η, b), restrict_ball_eq_conf hbV.2 hb, hbV.2⟩
  exact hsub (a := p) (hUV ⟨hη, hbV.1⟩)


/-- The kernel integral is the sum over all ordered distinct occurrences in the window. -/
theorem windowSum_eq_occSum (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) (ξ : Conf) :
    windowSum F a r ξ = ∑' e : {ι : Fin 3 ↪ Occ ξ // ∀ j, (ι j).1 ∈ Metric.ball a r},
      F (tuple ξ e.1, erase ξ e.1) := by
  obtain ⟨n, b, hb, hmem⟩ := exists_tuple_restrict ξ measurableSet_ball Metric.isBounded_ball
  let q : WindowData (Metric.ball a r) n := ⟨(ξ, b), hb, hmem⟩
  rw [show windowSum F a r ξ = windowSum F a r q.1.1 from rfl, windowSum_eq_sum F a r q]
  rw [← (windowEmbEquiv measurableSet_ball q).tsum_eq
    (fun e => F (tuple ξ e.1, erase ξ e.1)), tsum_fintype]

/-- Cubic control of the absolute window sum, uniformly in the configuration. -/
theorem abs_windowSum_le (F : MarkedThree →ᵇ ℝ) (a : ℂ) (r : ℝ) (ξ : Conf) :
    |windowSum F a r ξ| ≤ ‖F‖ * (ξ.toMeasure (Metric.ball a r)).toReal ^ 3 := by
  let D := Metric.ball a r
  let K := windowKernel D measurableSet_ball ξ
  have hK : K univ = Moments.facCount 3 D ξ := windowKernel_mass measurableSet_ball ξ
  let : IsFiniteMeasure K := ⟨hK ▸ Moments.facCount_lt_top 3 measurableSet_ball
    Metric.isBounded_ball ξ⟩
  have hfac : Moments.facCount 3 D ξ ≤ ξ.toMeasure D ^ 3 := by
    unfold Moments.facCount
    calc ∏ j : Fin 3, (ξ.toMeasure D - (j : ℕ)) ≤ ∏ _ : Fin 3, ξ.toMeasure D :=
      Finset.prod_le_prod fun _ _ => tsub_le_self
      _ = _ := by simp
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖F‖ * K.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ F.norm_coe_le_norm)
    _ ≤ _ := by
      rw [measureReal_def, hK, ← ENNReal.toReal_pow]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
        (ENNReal.pow_ne_top (ξ.lt_top_of_bounded Metric.isBounded_ball).ne) hfac) (norm_nonneg _)

/-- Integrating a test under the bounded Campbell measure integrates its window sum. -/
theorem integral_beta_eq (F : MarkedThree →ᵇ ℝ) (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    ∫ y, F y ∂(beta κ a r : Measure MarkedThree) =
      ∫ ξ, windowSum F a r ξ ∂(law κ : Measure Conf) := by
  have hi := F.integrable (μ := (beta κ a r : Measure MarkedThree))
  have hΓ : Gamma (law κ : Measure Conf) 3 =
      (campbellKernel 3 ∘ₖ Kernel.const Unit (law κ : Measure Conf)) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    rfl
  rw [beta_coe, hΓ] at hi ⊢
  exact Kernel.setIntegral_comp (measurableSet_marksIn 3 measurableSet_ball) hi

private def clip (T x : ℝ) : ℝ := max (-T) (min T x)

private theorem continuous_clip (T : ℝ) : Continuous (clip T) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clip_le {T : ℝ} (hT : 0 < T) (x : ℝ) : |clip T x| ≤ T := by
  change |max (-T) (min T x)| ≤ T
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clip_le {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |x - clip T x| ≤ |x| ^ 2 / T := by
  by_cases hlow : x < -T
  · have hx : x ≤ 0 := by linarith
    rw [clip, min_eq_right (by linarith : x ≤ T), max_eq_left hlow.le,
      abs_of_nonpos (by linarith : x - -T ≤ 0), abs_of_nonpos hx, le_div_iff₀ hT]
    nlinarith [mul_nonneg hT.le (show 0 ≤ -T - x by linarith)]
  · by_cases hhigh : T < x
    · rw [clip, min_eq_left hhigh.le, max_eq_right (by linarith : -T ≤ T),
        abs_of_nonneg (sub_nonneg.mpr hhigh.le), abs_of_nonneg (hT.le.trans hhigh.le),
        le_div_iff₀ hT]
      nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hhigh.le)]
    · rw [clip, min_eq_right (le_of_not_gt hhigh), max_eq_right (le_of_not_gt hlow), sub_self, abs_zero]
      positivity

private def sixthMomentBound (a : ℂ) (r : ℝ) : ℝ :=
  720 * Real.exp (Real.pi⁻¹ * (volume (Metric.ball a r)).toReal * (Real.exp 1 - 1))

private lemma integral_count_six_le (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    ∫ ξ, (ξ.toMeasure (Metric.ball a r)).toReal ^ 6 ∂(law κ : Measure Conf) ≤
      sixthMomentBound a r := by
  let f : Conf → ℝ≥0∞ := fun ξ => ξ.toMeasure (Metric.ball a r) ^ 6
  have hm : Measurable f := (measurable_count measurableSet_ball).pow_const _
  have hf : ∀ ξ : Conf, f ξ < ⊤ := fun ξ =>
    ENNReal.pow_lt_top (ξ.lt_top_of_bounded Metric.isBounded_ball)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num : (720 : ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top)
    (lintegral_count_six_law_le κ (D := Metric.ball a r) measurableSet_ball Metric.isBounded_ball)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  simpa [f, sixthMomentBound, ← integral_toReal hm.aemeasurable (ae_of_all _ hf),
    ENNReal.toReal_pow] using h

private theorem integrable_windowSum (F : MarkedThree →ᵇ ℝ) (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    Integrable (windowSum F a r) (law κ : Measure Conf) := by
  have hcount := integrable_count_pow_law κ 3 (D := Metric.ball a r) measurableSet_ball
    Metric.isBounded_ball
  refine (hcount.const_mul ‖F‖).mono' (measurable_windowSum F a r).aestronglyMeasurable ?_
  exact ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact abs_windowSum_le F a r ξ

private theorem integrable_clip_windowSum (F : MarkedThree →ᵇ ℝ) (κ : Option ℕ) (a : ℂ)
    (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ξ => clip T (windowSum F a r ξ)) (law κ : Measure Conf) :=
  Integrable.of_bound ((continuous_clip T).measurable.comp (measurable_windowSum F a r)).aestronglyMeasurable
    T (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact abs_clip_le hT _)

private theorem integral_clip_error (F : MarkedThree →ᵇ ℝ) (κ : Option ℕ) (a : ℂ) (r : ℝ)
    {T : ℝ} (hT : 0 < T) :
    |(∫ ξ, windowSum F a r ξ ∂(law κ : Measure Conf)) -
      (∫ ξ, clip T (windowSum F a r ξ) ∂(law κ : Measure Conf))| ≤
      ‖F‖ ^ 2 * sixthMomentBound a r / T := by
  let μ : Measure Conf := law κ
  let f := windowSum F a r
  let g (ξ : Conf) := clip T (f ξ)
  let m (ξ : Conf) := (ξ.toMeasure (Metric.ball a r)).toReal ^ 6
  change |(∫ ξ, f ξ ∂μ) - (∫ ξ, g ξ ∂μ)| ≤ _
  have hf : Integrable f μ := integrable_windowSum F κ a r
  have hg : Integrable g μ := integrable_clip_windowSum F κ a r hT
  have hm : Integrable m μ := integrable_count_pow_law κ 6 measurableSet_ball Metric.isBounded_ball
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ ξ, |f ξ - g ξ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (‖F‖ ^ 2 / T) * m ξ ∂μ := by
      refine integral_mono (hf.sub hg).abs (hm.const_mul _) fun ξ => ?_
      calc
        _ ≤ |f ξ| ^ 2 / T := abs_sub_clip_le hT _
        _ ≤ (‖F‖ * (ξ.toMeasure (Metric.ball a r)).toReal ^ 3) ^ 2 / T :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (abs_windowSum_le F a r ξ) _) hT.le
        _ = _ := by dsimp [m]; ring
    _ = (‖F‖ ^ 2 / T) * (∫ ξ, m ξ ∂μ) := integral_const_mul _ _
    _ ≤ (‖F‖ ^ 2 / T) * sixthMomentBound a r :=
      mul_le_mul_of_nonneg_left (integral_count_six_le κ a r) (by positivity)
    _ = _ := by ring

/-- Convergence of every bounded continuous real-valued test of the bounded Campbell measures. -/
theorem tendsto_integral_beta (F : MarkedThree →ᵇ ℝ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => ∫ y, F y ∂(beta (some N) a r : Measure MarkedThree)) atTop
      (𝓝 (∫ y, F y ∂(beta none a r : Measure MarkedThree))) := by
  simp_rw [integral_beta_eq]
  let I (κ : Option ℕ) := ∫ ξ, windowSum F a r ξ ∂(law κ : Measure Conf)
  let J (T : ℝ) (κ : Option ℕ) := ∫ ξ, clip T (windowSum F a r ξ) ∂(law κ : Measure Conf)
  change Tendsto (fun N => I (some N)) atTop (𝓝 (I none))
  have hJ {T : ℝ} (hT : 0 < T) :
      Tendsto (fun N => J T (some N)) atTop (𝓝 (J T none)) := by
    refine tendsto_integral_of_ae_continuous_prob (μs := fun N => law (some N)) (μ := law none)
      unmarked_tendsto ((continuous_clip T).measurable.comp (measurable_windowSum F a r))
      (fun ξ => abs_clip_le hT _) ?_
    filter_upwards [Moments.ae_sphere_null_of_tendsto (s := id) (μ := ginInf)
      unmarked_tendsto a r] with ξ hξ
    exact (continuous_clip T).continuousAt.comp (continuousAt_windowSum F a hr ξ hξ)
  let C := ‖F‖ ^ 2 * sixthMomentBound a r
  have hC : 0 ≤ C := by unfold C sixthMomentBound; positivity
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := exists_gt (max 0 (3 * C / ε))
  have hT0 : 0 < T := (le_max_left _ _).trans_lt hT
  have hCT : C / T < ε / 3 := by
    have h := (div_lt_iff₀ hε).1 ((le_max_right 0 _).trans_lt hT)
    exact (div_lt_iff₀ hT0).2 (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 (hJ hT0) (ε / 3) (by positivity)] with N hN
  have hleft : dist (I (some N)) (J T (some N)) ≤ C / T := by
    rw [Real.dist_eq]; exact integral_clip_error F _ a r hT0
  have hright : dist (J T none) (I none) ≤ C / T := by
    rw [dist_comm, Real.dist_eq]; exact integral_clip_error F _ a r hT0
  exact (dist_triangle4 (I (some N)) (J T (some N)) (J T none) (I none)).trans_lt
    (by linarith)

/-- Weak convergence of ordered Campbell measures with all three marks in the fixed disk. -/
theorem bounded_mark_tendsto (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => beta (some N) a r) atTop (𝓝 (beta none a r)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => tendsto_integral_beta F a hr

/-- Weak convergence here includes convergence of the unnormalised masses. -/
theorem beta_mass_tendsto (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => (beta (some N) a r).mass) atTop (𝓝 (beta none a r).mass) :=
  (FiniteMeasure.continuous_mass.tendsto (beta none a r)).comp (bounded_mark_tendsto a hr)

end
end GinibreLimit.BoundedMark
