import Ginibre.Finite.TransportAll
import Ginibre.Rotation.EdgeChain





























namespace Ginibre.Finite

open MeasureTheory Finset Ginibre.Rotation
open scoped ENNReal

noncomputable section

/-! ## Configuration views -/

/-- The configuration minus the point with label `i`. -/
def restOne {N : ℕ} (x : Fin N → ℂ) (i : Fin N) : Measure ℂ :=
  ∑ j : Fin N, if j = i then 0 else Measure.dirac (x j)

/-- Tag at the first mark, the other two marks returned to the configuration. -/
def markView (z : (Fin 3 → ℂ) × Measure ℂ) : ℂ × Measure ℂ :=
  (z.1 0, z.2 + Measure.dirac (z.1 1) + Measure.dirac (z.1 2))

lemma measurable_markView : Measurable markView := by
  refine ((measurable_pi_apply 0).comp measurable_fst).prodMk ?_
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [Measure.add_apply, Measure.dirac_apply' _ hS]
  refine (((Measure.measurable_coe hS).comp measurable_snd).add ?_).add ?_
  · exact (measurable_const.indicator hS).comp ((measurable_pi_apply 1).comp measurable_fst)
  · exact (measurable_const.indicator hS).comp ((measurable_pi_apply 2).comp measurable_fst)

lemma mem_map_fin3 {N : ℕ} (ι : Fin 3 ↪ Fin N) (j : Fin N) :
    j ∈ Finset.univ.map ι ↔ j = ι 0 ∨ j = ι 1 ∨ j = ι 2 := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (h | h | h) <;> exact ⟨_, h.symm⟩

/-- `ξ − Σ_{marks} δ + δ_{x_{ι1}} + δ_{x_{ι2}} = ξ − δ_{x_{ι0}}`. -/
lemma restConf_add_two {N : ℕ} (x : Fin N → ℂ) (ι : Fin 3 ↪ Fin N) :
    restConf x ι + Measure.dirac (x (ι 1)) + Measure.dirac (x (ι 2)) = restOne x (ι 0) := by
  have h01 : ι 0 ≠ ι 1 := fun h => absurd (ι.injective h) (by decide)
  have h02 : ι 0 ≠ ι 2 := fun h => absurd (ι.injective h) (by decide)
  have h12 : ι 1 ≠ ι 2 := fun h => absurd (ι.injective h) (by decide)
  have e1 : Measure.dirac (x (ι 1)) =
      ∑ j : Fin N, if j = ι 1 then Measure.dirac (x j) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  have e2 : Measure.dirac (x (ι 2)) =
      ∑ j : Fin N, if j = ι 2 then Measure.dirac (x j) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [e1, e2, restConf, restOne, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj0 : j = ι 0
  · subst hj0
    simp [h01, h02]
  · by_cases hj1 : j = ι 1
    · subst hj1
      simp [h12, Ne.symm h01]
    · by_cases hj2 : j = ι 2
      · subst hj2
        simp [Ne.symm h02, Ne.symm h12]
      · have hm : j ∉ Finset.univ.map ι := by rw [mem_map_fin3]; tauto
        simp [hm, hj0, hj1, hj2]

/-! ## The squared endpoint difference and the slice certificate -/

/-- `|F_{p_j} − F_{p_i}|²` for the labelled triple `q = (p, ζ)`, with `p₀ = p_i`, `p₁ = p_j`. -/
def edgeSq {n : ℕ} (Flab : ℂ → Measure ℂ → ℝ) (q : P3 n) : ℝ :=
  (Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) -
    Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2))) ^ 2

/-- **`EdgeSlice` (explicit regularity hypothesis).**  For every labelled good triple, a `C¹`
function of the three moving positions with the two endpoint values, whose moving gradient
energy along the exchange orbit is bounded by the full energy `G` of the moved configuration. -/
def EdgeSlice (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) : Prop :=
  ∀ q ∈ goodP0A n L δ M a, ∃ Φ : (Fin 3 → ℂ) → ℝ, ContDiff ℝ 1 Φ ∧
    Φ q.1 = Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
    Φ (rot alpha q.1) = Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradSq Φ (rot s q.1)) ≤ G (markView (toConf n (Phi n s q)))

/-- The laboratory slice `(x, (u, v), η) ↦ F(x, η + δ_u + δ_v)`. -/
def sliceF (Flab : ℂ → Measure ℂ → ℝ) : ℂ × (Fin 2 → ℂ) × Measure ℂ → ℝ :=
  fun z => Flab z.1 (z.2.2 + Measure.dirac (z.2.1 0) + Measure.dirac (z.2.1 1))

/-- `EdgeSlice` from the global `C1Moving` hypothesis of `EdgeChain` and domination of the moving
gradient energy by `G`. -/
theorem edgeSlice_of_C1Moving (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞)
    (hC1 : ∀ ζ : Fin n → ℂ, C1Moving (sliceF Flab) (conf ζ))
    (hdom : ∀ (η : Measure ℂ) (y : Fin 3 → ℂ),
      ENNReal.ofReal (gradEnergy (sliceF Flab) η y) ≤
        G (y 0, η + Measure.dirac (y 1) + Measure.dirac (y 2))) :
    EdgeSlice n L δ M a Flab G := by
  intro q _
  refine ⟨liftF (sliceF Flab) (conf q.2), contDiff_liftF _ _ (hC1 q.2), ?_, ?_, ?_⟩
  · simp [liftF, sliceF]
  · rw [(endpoint_identity (sliceF Flab) (conf q.2) q.1).1]
    simp [sliceF]
  · intro s _
    exact hdom (conf q.2) (rot s q.1)

lemma continuous_gradSq_path (Φ : (Fin 3 → ℂ) → ℝ) (hΦ : ContDiff ℝ 1 Φ) (p : Fin 3 → ℂ) :
    Continuous fun s : ℝ => gradSq Φ (rot s p) := by
  have hcf : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  unfold gradSq
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun s : ℝ => (fderiv ℝ Φ (rot s p)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j) :=
    (hcf.comp (continuous_path p)).clm_comp continuous_const
  exact (continuous_norm.comp h1).pow 2

/-- **Per-triple chain-rule bound, integrated form** (edge_chain along the orbit). -/
theorem edgeSq_le {n : ℕ} {L δ M : ℝ} (hL : 0 < L) {a : ℂ} {Flab : ℂ → Measure ℂ → ℝ}
    {G : ℂ × Measure ℂ → ℝ≥0∞} (hE : EdgeSlice n L δ M a Flab G) {q : P3 n}
    (hq : q ∈ goodP0A n L δ M a) :
    ENNReal.ofReal (edgeSq Flab q) ≤ ENNReal.ofReal (12 * alpha * L ^ 2) *
      ∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q))) := by
  obtain ⟨Φ, hΦ, h0, hα, hdom⟩ := hE q hq
  have hpos : ∀ j, ‖q.1 j - a‖ ≤ 2 * L := fun j => (hq.1.1.1 j).le
  have hch := chain_rule_bound_twelve Φ hΦ L a q.1 hpos
  have hedge : edgeSq Flab q = (Φ (rot alpha q.1) - Φ q.1) ^ 2 := by
    rw [edgeSq, h0, hα]
  have hc : Continuous fun s : ℝ => gradSq Φ (rot s q.1) := continuous_gradSq_path Φ hΦ q.1
  have hαpos := alpha_pos
  have hI : ENNReal.ofReal (∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s q.1)) ≤
      ∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q))) := by
    rw [intervalIntegral.integral_of_le hαpos.le,
      ofReal_integral_eq_lintegral_ofReal
        ((hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun s => gradSq_nonneg Φ _)]
    calc ∫⁻ s in Set.Ioc (0 : ℝ) alpha, ENNReal.ofReal (gradSq Φ (rot s q.1))
        ≤ ∫⁻ s in Set.Icc (0 : ℝ) alpha, ENNReal.ofReal (gradSq Φ (rot s q.1)) :=
          lintegral_mono_set Set.Ioc_subset_Icc_self
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hdom
  rw [hedge]
  calc ENNReal.ofReal ((Φ (rot alpha q.1) - Φ q.1) ^ 2)
      ≤ ENNReal.ofReal (12 * alpha * L ^ 2 * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s q.1)) :=
        ENNReal.ofReal_le_ofReal hch
    _ = ENNReal.ofReal (12 * alpha * L ^ 2) *
          ENNReal.ofReal (∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s q.1)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by gcongr

/-! ## Integration over the good event and transport -/

lemma measurable_Phi_joint (n : ℕ) : Measurable fun z : ℝ × P3 n => Phi n z.1 z.2 := by
  have hc : Continuous fun z : ℝ × P3 n => rot z.1 z.2.1 := by
    refine continuous_pi fun j => ?_
    exact Continuous.rot_apply' (f := fun z : ℝ × P3 n => z.1) (g := fun z : ℝ × P3 n => z.2.1)
      continuous_fst (continuous_fst.comp continuous_snd) j
  exact hc.measurable.prodMk (measurable_snd.comp measurable_snd)

lemma measurable_GT {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G) (n : ℕ) :
    Measurable fun q : P3 n => G (markView (toConf n q)) :=
  hG.comp (measurable_markView.comp (measurable_toConf n))

instance (n : ℕ) : SFinite (campbell3 n) := by unfold campbell3; infer_instance

lemma good_step {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (a : ℂ)
    {Flab : ℂ → Measure ℂ → ℝ} {G : ℂ × Measure ℂ → ℝ≥0∞}
    (hE : EdgeSlice n L δ M a Flab G) :
    ∫⁻ q in goodP0A n L δ M a, ENNReal.ofReal (edgeSq Flab q) ∂campbell3 n ≤
      ENNReal.ofReal (12 * alpha * L ^ 2) * ∫⁻ q in goodP0A n L δ M a,
        (∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q)))) ∂campbell3 n := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (measurableSet_goodP0A n L δ M a) fun q hq => edgeSq_le hL hE hq

lemma swap_step {n : ℕ} (L δ M : ℝ) (a : ℂ) {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q in goodP0A n L δ M a,
        (∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q)))) ∂campbell3 n =
      ∫⁻ s in Set.Icc (0 : ℝ) alpha,
        (∫⁻ q in goodP0A n L δ M a, G (markView (toConf n (Phi n s q))) ∂campbell3 n) := by
  have hP : Measurable fun z : P3 n × ℝ => Phi n z.2 z.1 := by
    have hc : Continuous fun z : P3 n × ℝ => rot z.2 z.1.1 := by
      refine continuous_pi fun j => ?_
      exact Continuous.rot_apply' (f := fun z : P3 n × ℝ => z.2)
        (g := fun z : P3 n × ℝ => z.1.1) continuous_snd (continuous_fst.comp continuous_fst) j
    exact hc.measurable.prodMk (measurable_snd.comp measurable_fst)
  have hjoint : Measurable fun z : P3 n × ℝ => G (markView (toConf n (Phi n z.2 z.1))) :=
    (measurable_GT hG n).comp hP
  exact lintegral_lintegral_swap (f := fun (q : P3 n) (s : ℝ) => G (markView (toConf n (Phi n s q))))
    hjoint.aemeasurable

lemma transport_step {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ)
    {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G) (s : ℝ) :
    ∫⁻ q in goodP0A n L δ M a, G (markView (toConf n (Phi n s q))) ∂campbell3 n ≤
      ENNReal.ofReal (R0 L δ M) *
        ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n := by
  have hmap := transport_le_P0A_all n hL hδ a s (M := M)
  rw [← lintegral_map (measurable_GT hG n) (measurable_Phi n s), ← smul_eq_mul,
    ← lintegral_smul_measure]
  exact lintegral_mono' hmap le_rfl

/-- **Good event to retained event**: the good-event edge integral is bounded by
`12 α L² · α · R₀` times the retained integral of the moved energy test. -/
theorem lintegral_good_le {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ)
    {Flab : ℂ → Measure ℂ → ℝ} {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G)
    (hE : EdgeSlice n L δ M a Flab G) :
    ∫⁻ q in goodP0A n L δ M a, ENNReal.ofReal (edgeSq Flab q) ∂campbell3 n ≤
      ENNReal.ofReal (12 * alpha * L ^ 2) * (ENNReal.ofReal alpha * (ENNReal.ofReal (R0 L δ M) *
        ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n)) := by
  refine (good_step hL a hE).trans ?_
  rw [swap_step L δ M a hG]
  gcongr
  calc ∫⁻ s in Set.Icc (0 : ℝ) alpha,
        (∫⁻ q in goodP0A n L δ M a, G (markView (toConf n (Phi n s q))) ∂campbell3 n)
      ≤ ∫⁻ _s in Set.Icc (0 : ℝ) alpha, ENNReal.ofReal (R0 L δ M) *
          ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n :=
        lintegral_mono fun s => transport_step hL hδ a hG s
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-! ## The recount (factor `m²`) -/

/-- The retained test on `(marks, remainder)`: marks in `B(a,4L)`, remainder count in `B(a,4L)` at
most `K₀`, times the energy at the tag. -/
def T3 (L M : ℝ) (a : ℂ) (G : ℂ × Measure ℂ → ℝ≥0∞) (z : (Fin 3 → ℂ) × Measure ℂ) : ℝ≥0∞ :=
  if (∀ j, ‖z.1 j - a‖ < 4 * L) ∧ z.2 (Metric.ball a (4 * L)) ≤ (K0 M : ℝ≥0∞) then
    G (markView z) else 0

lemma measurable_T3 {L M : ℝ} {a : ℂ} {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (T3 L M a G) := by
  refine Measurable.ite ?_ (hG.comp measurable_markView) measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.forall fun j => measurable_lt_prop
      (by fun_prop : Measurable fun z : (Fin 3 → ℂ) × Measure ℂ => ‖z.1 j - a‖) measurable_const
  · exact measurableSet_setOfPred.1
      (measurableSet_le ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        measurable_snd) measurable_const)

lemma conf_ball (n : ℕ) (ζ : Fin n → ℂ) (a : ℂ) (r : ℝ) :
    conf ζ (Metric.ball a r) = ((Finset.univ.filter fun k => ‖ζ k - a‖ < r).card : ℝ≥0∞) := by
  simp only [conf, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, Set.indicator, Metric.mem_ball,
    dist_eq_norm, Pi.one_apply]
  rw [Finset.card_filter]
  push_cast
  rfl

lemma countIn_append (n : ℕ) (p : Fin 3 → ℂ) (ζ : Fin n → ℂ) (a : ℂ) (r : ℝ)
    (hp : ∀ j, ‖p j - a‖ < r) :
    countIn (Fin.append p ζ) a r = 3 + (Finset.univ.filter fun k => ‖ζ k - a‖ < r).card := by
  unfold countIn
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp [hp]

/-- On the retained set, the retained test dominates the moved energy test. -/
lemma ret_le_T3 {n : ℕ} {L M : ℝ} {a : ℂ} (G : ℂ × Measure ℂ → ℝ≥0∞) (q : P3 n) :
    (retSet n L M a).indicator (fun q => G (markView (toConf n q))) q ≤ T3 L M a G (toConf n q) := by
  by_cases hq : q ∈ retSet n L M a
  · rw [Set.indicator_of_mem hq]
    obtain ⟨hp, hc⟩ := hq
    have hcard : (Finset.univ.filter fun k => ‖q.2 k - a‖ < 4 * L).card ≤ K0 M := by
      rw [countIn_append n q.1 q.2 a _ hp] at hc
      omega
    have hcond : (∀ j, ‖(toConf n q).1 j - a‖ < 4 * L) ∧
        (toConf n q).2 (Metric.ball a (4 * L)) ≤ (K0 M : ℝ≥0∞) := by
      refine ⟨hp, ?_⟩
      simp only [toConf]
      rw [conf_ball]
      exact_mod_cast hcard
    simp [T3, hcond]
  · rw [Set.indicator_of_notMem hq]; exact bot_le

/-- The labelled set of points in `B(a, 4L)`. -/
def inBall {N : ℕ} (x : Fin N → ℂ) (a : ℂ) (r : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j => ‖x j - a‖ < r

lemma restConf_ball {N : ℕ} (x : Fin N → ℂ) (ι : Fin 3 ↪ Fin N) (a : ℂ) (r : ℝ) :
    restConf x ι (Metric.ball a r) = ((inBall x a r \ Finset.univ.map ι).card : ℝ≥0∞) := by
  simp only [restConf, Measure.coe_finsetSum, Finset.sum_apply]
  have : ∀ j : Fin N, (if j ∈ Finset.univ.map ι then (0 : Measure ℂ) else Measure.dirac (x j))
      (Metric.ball a r) = if j ∈ inBall x a r \ Finset.univ.map ι then 1 else 0 := by
    intro j
    by_cases hj : j ∈ Finset.univ.map ι
    · simp [hj]
    · simp only [hj, ite_false, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator, Metric.mem_ball, dist_eq_norm, inBall, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true, and_true, Pi.one_apply]
  simp only [this]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Cardinality of ordered triples with prescribed first label and the other two in `S`. -/
lemma card_fiber_le {N : ℕ} (i : Fin N) (S : Finset (Fin N)) :
    (Finset.univ.filter fun ι : Fin 3 ↪ Fin N => ι 0 = i ∧ ι 1 ∈ S ∧ ι 2 ∈ S).card ≤
      S.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun ι => (ι 1, ι 2)) ?_ ?_
  · intro ι hι
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hι
    simp [hι.2.1, hι.2.2]
  · intro ι hι κ hκ h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hι hκ
    simp only [Prod.mk.injEq] at h
    ext j
    fin_cases j
    · simp [hι.1, hκ.1]
    · simp [h.1]
    · simp [h.2]

/-- **Pointwise recount**: `Σ_ι T3 ≤ m² Σ_i 1_{B(a,4L)}(x_i) G(x_i, ξ − δ_{x_i})`. -/
theorem recount_le {N : ℕ} (L M : ℝ) (a : ℂ) (G : ℂ × Measure ℂ → ℝ≥0∞) (x : Fin N → ℂ) :
    orderedSum (T3 L M a G) x ≤ ((K0 M + 3) ^ 2 : ℕ) *
      ∑ i, (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) := by
  set S := inBall x a (4 * L)
  set m := K0 M + 3
  have hterm : ∀ ι : Fin 3 ↪ Fin N, T3 L M a G (x ∘ ι, restConf x ι) ≤
      if ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m then G (x (ι 0), restOne x (ι 0)) else 0 := by
    intro ι
    unfold T3
    split_ifs with h1 h2
    · simp only [markView, Function.comp_apply, restConf_add_two]; exact le_rfl
    · exfalso; apply h2
      obtain ⟨hp, hc⟩ := h1
      have hS : ∀ j, ι j ∈ S := fun j =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp j : ‖x (ι j) - a‖ < 4 * L)⟩
      refine ⟨hS 0, hS 1, hS 2, ?_⟩
      rw [restConf_ball] at hc
      have hc' : (S \ Finset.univ.map ι).card ≤ K0 M := by exact_mod_cast hc
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := Finset.univ.map ι)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
      omega
    · exact bot_le
    · exact le_rfl
  calc orderedSum (T3 L M a G) x
      ≤ ∑ ι : Fin 3 ↪ Fin N, (if ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m then
          G (x (ι 0), restOne x (ι 0)) else 0) := Finset.sum_le_sum fun ι _ => hterm ι
    _ = ∑ i : Fin N, ∑ ι ∈ Finset.univ.filter (fun ι : Fin 3 ↪ Fin N => ι 0 = i),
          (if ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m then
            G (x (ι 0), restOne x (ι 0)) else 0) :=
        (Finset.sum_fiberwise _ (fun ι : Fin 3 ↪ Fin N => ι 0) _).symm
    _ ≤ ∑ i : Fin N, (m ^ 2 : ℕ) * (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S ∧ S.card ≤ m
        · have hin : ‖x i - a‖ < 4 * L := by simpa [S, inBall] using hi.1
          simp only [hin, ite_true]
          calc ∑ ι ∈ Finset.univ.filter (fun ι : Fin 3 ↪ Fin N => ι 0 = i),
                (if ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m then
                  G (x (ι 0), restOne x (ι 0)) else 0)
              = ∑ ι ∈ Finset.univ.filter (fun ι : Fin 3 ↪ Fin N => ι 0 = i),
                (if ι 1 ∈ S ∧ ι 2 ∈ S then G (x i, restOne x i) else 0) := by
                refine Finset.sum_congr rfl fun ι hι => ?_
                have h0 : ι 0 = i := (Finset.mem_filter.1 hι).2
                rw [h0]
                simp [hi.1, hi.2]
            _ = ((Finset.univ.filter fun ι : Fin 3 ↪ Fin N =>
                  ι 0 = i ∧ ι 1 ∈ S ∧ ι 2 ∈ S).card : ℝ≥0∞) * G (x i, restOne x i) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  nsmul_eq_mul, Finset.filter_filter]
            _ ≤ (m ^ 2 : ℕ) * G (x i, restOne x i) := by
                gcongr
                exact_mod_cast (card_fiber_le i S).trans (Nat.pow_le_pow_left hi.2 2)
        · have hz : ∀ ι ∈ Finset.univ.filter (fun ι : Fin 3 ↪ Fin N => ι 0 = i),
              (if ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m then
                G (x (ι 0), restOne x (ι 0)) else 0) = 0 := by
            intro ι hι
            have h0 : ι 0 = i := (Finset.mem_filter.1 hι).2
            have hn : ¬(ι 0 ∈ S ∧ ι 1 ∈ S ∧ ι 2 ∈ S ∧ S.card ≤ m) := by
              rintro ⟨h0S, -, -, hc⟩
              exact hi ⟨h0 ▸ h0S, hc⟩
            simp only [hn, ite_false]
          rw [Finset.sum_eq_zero hz]
          exact bot_le
    _ = _ := by rw [← Finset.mul_sum]

/-! ## Γ₁ identification -/

lemma restConf_one {N : ℕ} (x : Fin N → ℂ) (e : Fin 1 ↪ Fin N) : restConf x e = restOne x (e 0) := by
  unfold restConf restOne
  refine Finset.sum_congr rfl fun j _ => ?_
  have : j ∈ Finset.univ.map e ↔ j = e 0 := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
    · rintro rfl; exact ⟨0, rfl⟩
  simp only [this]

/-- The right side is the first Campbell integral over `x ∈ B(a, 4L)`:
`Σ_i 1_{B}(x_i) G(x_i, ξ − δ_{x_i}) = Σ_{e : Fin 1 ↪ Fin N} …` (`orderedSum` with `k = 1`). -/
theorem gamma1_eq_orderedSum {N : ℕ} (L : ℝ) (a : ℂ) (G : ℂ × Measure ℂ → ℝ≥0∞) (x : Fin N → ℂ) :
    ∑ i, (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) =
      orderedSum (fun z : (Fin 1 → ℂ) × Measure ℂ =>
        if ‖z.1 0 - a‖ < 4 * L then G (z.1 0, z.2) else 0) x := by
  unfold orderedSum
  simp only [Function.comp_apply, restConf_one]
  exact (Fintype.sum_equiv (Equiv.uniqueEmbeddingEquivResult)
    (fun e : Fin 1 ↪ Fin N => if ‖x (e 0) - a‖ < 4 * L then G (x (e 0), restOne x (e 0)) else 0)
    (fun i => if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) (fun e => rfl)).symm

/-! ## lem:edge at finite N -/

/-- `C_edge = 12 α² L² R₀ m²`, `m = K₀ + 3`. -/
def Cedge (L δ M : ℝ) : ℝ := 12 * alpha ^ 2 * L ^ 2 * R0 L δ M * ((K0 M + 3 : ℕ) : ℝ) ^ 2

/-- **`SelectionDominated` (explicit selection hypothesis).**  The selected integrand `sel` is
dominated by the sum over ordered triples of a measurable per-triple test `H`, which vanishes off
the labelled good event and is bounded there by the squared endpoint difference. -/
def SelectionDominated (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (sel : (Fin (3 + n) → ℂ) → ℝ≥0∞) (H : (Fin 3 → ℂ) × Measure ℂ → ℝ≥0∞) : Prop :=
  Measurable H ∧ (∀ x, sel x ≤ orderedSum H x) ∧
    ∀ q : P3 n, H (toConf n q) ≤
      (goodP0A n L δ M a).indicator (fun q => ENNReal.ofReal (edgeSq Flab q)) q

/-- **lem:edge at finite N.**  Under `EdgeSlice` and `SelectionDominated`,
`E_{μ_N}[sel] ≤ C_edge · E_{μ_N} Σ_i 1_{B(a,4L)}(x_i) G(x_i, ξ − δ_{x_i})`. -/
theorem edge_fin (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ)
    (Flab : ℂ → Measure ℂ → ℝ) (G : ℂ × Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hE : EdgeSlice n L δ M a Flab G)
    (sel : (Fin (3 + n) → ℂ) → ℝ≥0∞) (H : (Fin 3 → ℂ) × Measure ℂ → ℝ≥0∞)
    (hS : SelectionDominated n L δ M a Flab sel H) :
    ∫⁻ x, sel x ∂finLaw (3 + n) ≤ ENNReal.ofReal (Cedge L δ M) *
      ∫⁻ x, ∑ i, (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) ∂finLaw (3 + n) := by
  obtain ⟨hHm, hsel, hH⟩ := hS
  have hdens_fin : ∀ᵐ q ∂(volume : Measure (P3 n)), campbellDensity 3 n q < ⊤ :=
    Filter.Eventually.of_forall fun q => by
      unfold campbellDensity
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  -- Campbell (k = 3) as an integral against `campbell3`
  have hcamp : ∀ (F : (Fin 3 → ℂ) × Measure ℂ → ℝ≥0∞), Measurable F →
      ∫⁻ x, orderedSum F x ∂finLaw (3 + n) = ∫⁻ q, F (toConf n q) ∂campbell3 n := by
    intro F hF
    rw [campbell 3 n hF, campbell3,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_campbellDensity 3 n)
        hdens_fin]
    refine lintegral_congr fun q => ?_
    simp only [Pi.mul_apply, toConf]
    ring
  set RHS := ∫⁻ x, ∑ i, (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) ∂finLaw (3 + n)
  have hret : ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n ≤
      ((K0 M + 3) ^ 2 : ℕ) * RHS := by
    rw [← lintegral_indicator (measurableSet_retSet n L M a)]
    calc ∫⁻ q, (retSet n L M a).indicator (fun q => G (markView (toConf n q))) q ∂campbell3 n
        ≤ ∫⁻ q, T3 L M a G (toConf n q) ∂campbell3 n := lintegral_mono fun q => ret_le_T3 G q
      _ = ∫⁻ x, orderedSum (T3 L M a G) x ∂finLaw (3 + n) := (hcamp _ (measurable_T3 hG)).symm
      _ ≤ ∫⁻ x, ((K0 M + 3) ^ 2 : ℕ) *
            ∑ i, (if ‖x i - a‖ < 4 * L then G (x i, restOne x i) else 0) ∂finLaw (3 + n) :=
          lintegral_mono fun x => recount_le L M a G x
      _ = _ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  have hgood := lintegral_good_le hL hδ a hG hE
  have hαpos := alpha_pos
  have hR : 0 ≤ R0 L δ M := by unfold R0; positivity
  calc ∫⁻ x, sel x ∂finLaw (3 + n)
      ≤ ∫⁻ x, orderedSum H x ∂finLaw (3 + n) := lintegral_mono hsel
    _ = ∫⁻ q, H (toConf n q) ∂campbell3 n := hcamp H hHm
    _ ≤ ∫⁻ q, (goodP0A n L δ M a).indicator (fun q => ENNReal.ofReal (edgeSq Flab q)) q
          ∂campbell3 n := lintegral_mono hH
    _ = ∫⁻ q in goodP0A n L δ M a, ENNReal.ofReal (edgeSq Flab q) ∂campbell3 n :=
        lintegral_indicator (measurableSet_goodP0A n L δ M a) _
    _ ≤ ENNReal.ofReal (12 * alpha * L ^ 2) * (ENNReal.ofReal alpha * (ENNReal.ofReal (R0 L δ M) *
          (((K0 M + 3) ^ 2 : ℕ) * RHS))) := by
        refine hgood.trans ?_
        gcongr
    _ = ENNReal.ofReal (Cedge L δ M) * RHS := by
        have hm : (((K0 M + 3) ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((K0 M + 3 : ℕ) : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [hm]
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold Cedge
        ring

end

end Ginibre.Finite
