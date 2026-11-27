import Ginibre.Dirichlet.KernelRegularity
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.Continuity

/-! Rational-time hitting bounds and compact containment for the supplied Markov law. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm.PolarHitting

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

abbrev Path (Z : Type*) := ℚ≥0 → Z

local instance countableRatTime : Countable ℚ≥0 := Subtype.val_injective.countable

variable {Z D : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} (J : G.AnalyticKernels)

abbrev past (t : ℚ≥0) : MeasurableSpace (Path Z) :=
  ⨆ q : {q : ℚ≥0 // q ≤ t}, MeasurableSpace.comap (fun w : Path Z => w q.val) inferInstance

/-- The two rational-law fields used in the hitting argument. -/
structure IsRationalMarkovLaw (P : Kernel Z (Path Z)) : Prop where
  initial : ∀ x, ∀ᵐ w ∂P x, w 0 = x
  ordinary : ∀ x (t s : ℚ≥0) (H : Set (Path Z)), @MeasurableSet _ (past t) H →
    ∀ A : Set Z, MeasurableSet A →
      P x (H ∩ ((fun w : Path Z => w (t + s)) ⁻¹' A)) =
        ∫⁻ w in H, J.p (s : ℝ≥0) (w t) A ∂P x

omit [TopologicalSpace Z] in
private theorem eval_past {t q : ℚ≥0} (hq : q ≤ t) :
    @Measurable _ _ (past t) _ (fun w : Path Z => w q) :=
  Measurable.of_comap_le (le_iSup
    (fun r : {r : ℚ≥0 // r ≤ t} => MeasurableSpace.comap (fun w : Path Z => w r.val) inferInstance)
    ⟨q, hq⟩)

omit [TopologicalSpace Z] in
private theorem past_le (t : ℚ≥0) :
    (past t : MeasurableSpace (Path Z)) ≤ (inferInstance : MeasurableSpace (Path Z)) :=
  iSup_le fun q => (show Measurable (fun w : Path Z => w q.val) from measurable_pi_apply _).comap_le

private theorem markov_lintegral {P : Kernel Z (Path Z)} (hP : IsRationalMarkovLaw J P)
    (x : Z) (t s : ℚ≥0) {H : Set (Path Z)} (hH : @MeasurableSet _ (past t) H)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in H, f (w (t + s)) ∂P x) =
      ∫⁻ w in H, ∫⁻ y, f y ∂J.p (s : ℝ≥0) (w t) ∂P x := by
  let M := (P x).restrict H
  let κ (w : Path Z) := J.p (s : ℝ≥0) (w t)
  have hκ : Measurable κ := (J.p (s : ℝ≥0)).measurable.comp (measurable_pi_apply t)
  have heval : Measurable (fun w : Path Z => w (t + s)) := measurable_pi_apply _
  have hm : M.map (fun w : Path Z => w (t + s)) = M.bind κ := by
    ext A hA
    rw [Measure.map_apply heval hA, Measure.bind_apply hA hκ.aemeasurable,
      Measure.restrict_apply (heval hA)]
    rw [inter_comm]
    exact hP.ordinary x t s H hH A hA
  change (∫⁻ w, f (w (t + s)) ∂M) = ∫⁻ w, ∫⁻ y, f y ∂κ w ∂M
  rw [← lintegral_map hf heval, hm, Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]

private theorem ae_stays {P : Kernel Z (Path Z)} [IsMarkovKernel P]
    (hP : IsRationalMarkovLaw J P) {Y : Set Z} (hY : MeasurableSet Y)
    (hInv : ∀ x ∈ Y, ∀ q : PositiveRat, J.p (ratTime q) x Yᶜ = 0)
    {x : Z} (hx : x ∈ Y) : ∀ᵐ w ∂P x, ∀ q, w q ∈ Y := by
  apply ae_all_iff.mpr
  intro q
  by_cases hz : q = 0
  · subst q
    exact (hP.initial x).mono fun _ h => h.symm ▸ hx
  · apply ae_iff.mpr
    have h := hP.ordinary x 0 q univ MeasurableSet.univ Yᶜ hY.compl
    simp only [univ_inter, zero_add, Measure.restrict_univ] at h
    change P x ((fun w : Path Z => w q) ⁻¹' Yᶜ) = 0
    rw [h]
    have h0 : ∀ᵐ w ∂P x, J.p (q : ℝ≥0) (w 0) Yᶜ = 0 := by
      filter_upwards [hP.initial x] with w hw
      rw [hw]
      have hq : (0 : ℚ) < q.val := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
      exact hInv x hx ⟨q.val, hq⟩
    exact lintegral_congr_ae h0 |>.trans lintegral_zero

private def gridHit (A : Set Z) (s : Finset ℚ≥0) : Set (Path Z) :=
  ⋃ q ∈ (s : Set ℚ≥0), (fun w : Path Z => w q) ⁻¹' A

omit [TopologicalSpace Z] in
private theorem gridHit_past {A : Set Z} (hA : MeasurableSet A) (s : Finset ℚ≥0) :
    @MeasurableSet _ (past (s.sup id)) (gridHit A s) := by
  unfold gridHit
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    (eval_past (Finset.le_sup (f := id) hq)) hA

omit [TopologicalSpace Z] [MeasurableSpace Z] in
private theorem gridHit_insert {A : Set Z} (t : ℚ≥0) (s : Finset ℚ≥0) :
    gridHit A (insert t s) = gridHit A s ∪ (fun w : Path Z => w t) ⁻¹' A := by
  ext w
  simp only [gridHit, Finset.coe_insert, mem_iUnion, mem_preimage, mem_insert_iff, mem_union]
  constructor
  · rintro ⟨q, rfl | hq, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨q, hq, h⟩
  · rintro (⟨q, hq, hw⟩ | hw)
    · exact ⟨q, Or.inr hq, hw⟩
    · exact ⟨t, Or.inl rfl, hw⟩

/-- A visit at some nonnegative rational observation time at or before the horizon. -/
def hitBy (A : Set Z) (T : ℝ≥0) : Set (Path Z) :=
  ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, (fun w : Path Z => w q.val) ⁻¹' A

omit [TopologicalSpace Z] in
theorem measurableSet_hitBy {A : Set Z} (hA : MeasurableSet A) (T : ℝ≥0) :
    MeasurableSet (hitBy A T) :=
  MeasurableSet.iUnion fun q => (measurable_pi_apply q.val) hA

private def discount (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t : ℝ)))

private def discounted (e : Z → ℝ) (q : ℚ≥0) (w : Path Z) : ℝ≥0∞ :=
  discount (q : ℝ≥0) * ENNReal.ofReal (e (w q))

private theorem lintegral_discounted_le {P : Kernel Z (Path Z)}
    (hP : IsRationalMarkovLaw J P) {x : Z} {Y : Set Z}
    (hstay : ∀ᵐ w ∂P x, ∀ q, w q ∈ Y) {e : Z → ℝ}
    (he : Measurable e) (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (hex : ∀ y ∈ Y, ∀ q : PositiveRat,
      Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) e y ≤ e y)
    {s t : ℚ≥0} (hst : s ≤ t) {H : Set (Path Z)} (hH : @MeasurableSet _ (past s) H) :
    ∫⁻ w in H, discounted e t w ∂P x ≤ ∫⁻ w in H, discounted e s w ∂P x := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  let d := t - s
  have hsd : s + d = t := add_tsub_cancel_of_le hst
  let q : PositiveRat := ⟨d.val, by
    exact_mod_cast (tsub_pos_of_lt hlt : 0 < t - s)⟩
  have hq : (d : ℝ≥0) = ratTime q := rfl
  have hd : discount (t : ℝ≥0) = discount (s : ℝ≥0) * discount (d : ℝ≥0) := by
    rw [← hsd]
    simp only [discount, NNRat.cast_add, NNReal.coe_add, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hm (r : ℚ≥0) : Measurable (fun w : Path Z => ENNReal.ofReal (e (w r))) :=
    he.ennreal_ofReal.comp (measurable_pi_apply r)
  unfold discounted
  rw [lintegral_const_mul _ (hm t), ← hsd, markov_lintegral J hP x s d hH he.ennreal_ofReal,
    hsd, lintegral_const_mul _ (hm s), hd, mul_assoc]
  gcongr
  have hfin : discount (d : ℝ≥0) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono_ae
  filter_upwards [hstay.filter_mono ae_restrict_le] with w hw
  have hi : Integrable e (J.p (d : ℝ≥0) (w s)) :=
    Integrable.of_bound he.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hb y).1), discount,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hq]
  change Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) e (w s) ≤ e (w s)
  exact hex (w s) (hw s) q

private theorem gridHit_bound {P : Kernel Z (Path Z)} [IsMarkovKernel P]
    (hP : IsRationalMarkovLaw J P) {x : Z} {Y A : Set Z}
    (hstay : ∀ᵐ w ∂P x, ∀ q, w q ∈ Y) (hA : MeasurableSet A) {e : Z → ℝ}
    (he : Measurable e) (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (heq : ∀ y ∈ Y, y ∈ A → e y = 1)
    (hex : ∀ y ∈ Y, ∀ q : PositiveRat,
      Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) e y ≤ e y)
    (T : ℝ≥0) (s : Finset ℚ≥0) (hs : ∀ q ∈ s, (q : ℝ≥0) ≤ T) :
    discount T * P x (gridHit A s) ≤ ENNReal.ofReal (e x) := by
  classical
  have hgrid (l : Finset ℚ≥0) (hl : ∀ q ∈ l, (q : ℝ≥0) ≤ T) :
      discount T * P x (gridHit A l) +
        ∫⁻ w in (gridHit A l)ᶜ, discounted e (l.sup id) w ∂P x ≤ ENNReal.ofReal (e x) := by
    induction l using Finset.induction_on_max with
    | empty =>
      have h0 : gridHit A ∅ = ∅ := by simp [gridHit]
      rw [h0, measure_empty, mul_zero, zero_add, compl_empty, Measure.restrict_univ]
      change ∫⁻ w, discounted e 0 w ∂P x ≤ _
      have hinit : (fun w => discounted e 0 w) =ᵐ[P x] fun _ => ENNReal.ofReal (e x) :=
        (hP.initial x).mono fun w hw => by simp [discounted, discount, hw]
      rw [lintegral_congr_ae hinit, lintegral_const, measure_univ, mul_one]
    | insert t l hmax ih =>
      have hle : l.sup id ≤ t := Finset.sup_le fun q hq => (hmax q hq).le
      have hT := hl t (Finset.mem_insert_self _ _)
      have hLt (q : ℚ≥0) (hq : q ∈ l) := hl q (Finset.mem_insert_of_mem hq)
      let H := gridHit A l
      let W := (fun w : Path Z => w t) ⁻¹' A
      let B := W \ H
      let C := (H ∪ W)ᶜ
      have hHp : @MeasurableSet _ (past (l.sup id)) H := gridHit_past hA l
      have hH : MeasurableSet H := past_le _ H hHp
      have hW : MeasurableSet W := (measurable_pi_apply t) hA
      have hB : MeasurableSet B := hW.diff hH
      have hC : MeasurableSet C := (hH.union hW).compl
      have hHB : Disjoint H B := by
        apply Set.disjoint_left.mpr
        exact fun _ ha hb' => hb'.2 ha
      have hBC : Disjoint B C := by
        apply Set.disjoint_left.mpr
        exact fun _ hb' hc => hc (Or.inr hb'.1)
      have hsplit : H ∪ B = H ∪ W := by
        ext w
        change (w ∈ H ∨ w ∈ W ∧ w ∉ H) ↔ w ∈ H ∨ w ∈ W
        tauto
      have hsurv : B ∪ C = Hᶜ := by
        ext w
        change (w ∈ W ∧ w ∉ H ∨ ¬ (w ∈ H ∨ w ∈ W)) ↔ w ∉ H
        tauto
      have hstep := lintegral_discounted_le J hP hstay he hb hex hle hHp.compl
      have hcharge : discount T * P x B ≤ ∫⁻ w in B, discounted e t w ∂P x := by
        rw [← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB, hstay.filter_mono ae_restrict_le] with w hw hy
        have h1 := heq (w t) (hy t) hw.1
        rw [discounted, h1, ENNReal.ofReal_one, mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (neg_le_neg (NNReal.coe_le_coe.mpr hT)))
      rw [gridHit_insert, Finset.sup_insert, id, sup_eq_left.mpr hle]
      change discount T * P x (H ∪ W) + ∫⁻ w in C, discounted e t w ∂P x ≤ _
      calc
        _ = discount T * P x H +
            (discount T * P x B + ∫⁻ w in C, discounted e t w ∂P x) := by
          rw [← hsplit, measure_union hHB hB, mul_add, add_assoc]
        _ ≤ discount T * P x H +
            ((∫⁻ w in B, discounted e t w ∂P x) + ∫⁻ w in C, discounted e t w ∂P x) :=
          add_le_add_right (add_le_add_left hcharge _) _
        _ = discount T * P x H + ∫⁻ w in Hᶜ, discounted e t w ∂P x := by
          rw [← lintegral_union hC hBC, hsurv]
        _ ≤ discount T * P x H + ∫⁻ w in Hᶜ, discounted e (l.sup id) w ∂P x :=
          add_le_add_right hstep _
        _ ≤ _ := ih hLt
  exact le_self_add.trans (hgrid s hs)

/-- Finite-horizon hitting estimate with exact discount factor for a bounded
equilibrium representative on a rationally invariant set of starts. -/
theorem measure_hitBy_le {P : Kernel Z (Path Z)} [IsMarkovKernel P]
    (hP : IsRationalMarkovLaw J P) {Y A : Set Z} (hY : MeasurableSet Y)
    (hInv : ∀ x ∈ Y, ∀ q : PositiveRat, J.p (ratTime q) x Yᶜ = 0)
    (hA : MeasurableSet A) {e : Z → ℝ} (he : Measurable e)
    (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (heq : ∀ y ∈ Y, y ∈ A → e y = 1)
    (hex : ∀ y ∈ Y, ∀ q : PositiveRat,
      Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) e y ≤ e y)
    {x : Z} (hx : x ∈ Y) (T : ℝ≥0) :
    P x (hitBy A T) ≤ ENNReal.ofReal (Real.exp (T : ℝ) * e x) := by
  classical
  let E (s : Finset ℚ≥0) := gridHit A (s.filter fun q => (q : ℝ≥0) ≤ T)
  have hstay := ae_stays J hP hY hInv hx
  have hbound (s : Finset ℚ≥0) :
      discount T * P x (E s) ≤ ENNReal.ofReal (e x) :=
    gridHit_bound J hP hstay hA he hb heq hex T _ fun _ hq => (Finset.mem_filter.mp hq).2
  have hmono : Monotone E := by
    intro s t hst w hw
    obtain ⟨q, hq⟩ := mem_iUnion.mp hw
    obtain ⟨hs, hwq⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨Finset.filter_subset_filter _ hst hs, hwq⟩⟩
  have hdir : Directed (· ⊆ ·) E := fun s t =>
    ⟨s ∪ t, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have ht : hitBy A T = ⋃ s, E s := by
    ext w
    constructor
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨{q.val}, mem_iUnion.mpr
        ⟨q.val, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, q.2⟩, hq⟩⟩⟩
    · intro hw
      obtain ⟨s, hs⟩ := mem_iUnion.mp hw
      obtain ⟨q, hq'⟩ := mem_iUnion.mp hs
      obtain ⟨hq, hqw⟩ := mem_iUnion.mp hq'
      exact mem_iUnion.mpr ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, hqw⟩
  rw [ht, hdir.measure_iUnion]
  apply iSup_le
  intro s
  have hd : ENNReal.ofReal (Real.exp (T : ℝ)) * discount T = 1 := by
    rw [discount, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ← one_mul (P x (E s)), ← hd, mul_assoc]
  gcongr
  exact hbound s

/-- A basis window has its hitting bound at each start in the original good set. -/
theorem measure_hitBy_base_le [OpensMeasurableSpace Z] {P : Kernel Z (Path Z)} [IsMarkovKernel P]
    (hP : IsRationalMarkovLaw J P) {N : Set Z} (reg : KernelRegularity.Data G J N)
    {x : Z} (hx : x ∈ reg.safe) (i : ℕ) (T : ℝ≥0) :
    P x (hitBy (reg.base i) T) ≤ ENNReal.ofReal (Real.exp (T : ℝ) * reg.e i x) :=
  measure_hitBy_le J hP reg.borel (fun y hy q => (reg.invariant y hy).1 q)
    (reg.baseOpen i).measurableSet (reg.erep i).1 (reg.box i)
    (fun y hy hA => reg.eqOn i y hA (reg.safeSub hy))
    (fun y hy q => reg.excessive q i y (reg.safeSub hy)) hx T

/-- Some integer horizon contains a rational visit to every window. -/
def hitEnvelope (O : ℕ → Set Z) : Set (Path Z) :=
  ⋃ n : ℕ, ⋂ k : ℕ, hitBy (O k) (n : ℝ≥0)

omit [TopologicalSpace Z] in
theorem measurableSet_hitEnvelope {O : ℕ → Set Z} (hO : ∀ k, MeasurableSet (O k)) :
    MeasurableSet (hitEnvelope O) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k => measurableSet_hitBy (hO k) _

omit [MeasurableSpace Z] in
/-- Any limit of rational observations in a bounded horizon enters the envelope
when its limit point belongs to every open window. -/
theorem mem_hitEnvelope_of_tendsto {O : ℕ → Set Z} (hO : ∀ k, IsOpen (O k))
    {w : Path Z} {z : Z} (hz : ∀ k, z ∈ O k) {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → ℚ≥0} (n : ℕ) (hT : ∀ᶠ i in l, (q i : ℝ≥0) ≤ (n : ℝ≥0))
    (hlim : Tendsto (fun i => w (q i)) l (𝓝 z)) : w ∈ hitEnvelope O := by
  refine mem_iUnion.mpr ⟨n, mem_iInter.mpr fun k => ?_⟩
  have hmem : ∀ᶠ i in l, w (q i) ∈ O k := hlim ((hO k).mem_nhds (hz k))
  obtain ⟨i, hi, hw⟩ := (hT.and hmem).exists
  exact mem_iUnion.mpr ⟨⟨q i, hi⟩, hw⟩

section Regular

variable [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m]

/-- For a sequence of open windows of vanishing capacity, there is a single
Borel co-polar refinement of the start set on which every finite-horizon
intersection of hits, and hence the hit envelope, is null. -/
theorem exists_no_hitEnvelope (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    {P : Kernel Z (Path Z)} [IsMarkovKernel P] (hP : IsRationalMarkovLaw J P)
    {S : Set Z} (hS : G.cap Sᶜ = 0) (O : ℕ → Set Z)
    (hO : ∀ n, IsOpen (O n)) (hcap : Tendsto (fun n => G.cap (O n)) atTop (𝓝 0)) :
    ∃ Y : Set Z, MeasurableSet Y ∧ Y ⊆ S ∧ G.cap Yᶜ = 0 ∧
      (∀ x ∈ Y, ∀ q : PositiveRat, J.p (ratTime q) x Yᶜ = 0) ∧
      ∀ x ∈ Y, (∀ T : ℝ≥0, P x (⋂ k, hitBy (O k) T) = 0) ∧ P x (hitEnvelope O) = 0 := by
  classical
  choose u e hu he hb h1 using fun n => G.exists_equilibriumPotential_qrep hD hreg (hO n)
  have hnorm (n : ℕ) : ‖u n‖ = Real.sqrt ((G.cap (O n)).toReal) := by
    rw [(hu n).minimizes, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    have hr : Tendsto (fun n => (G.cap (O n)).toReal) atTop (𝓝 (0 : ℝ)) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hcap
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr
  have hz : G.incl (0 : D) =ᵐ[m] (fun _ : Z => (0 : ℝ)) := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨φ, _, hφ⟩ := G.exists_qe_tendsto_subseq hD hu0 (fun n => (he n).2.1)
    (QuasiContinuous.const G 0) (fun n => (he n).2.2) hz
  let B₁ := ⋃ n, {x | x ∈ O n ∧ e n x ≠ 1}
  let B₂ := ⋃ p : ℕ × PositiveRat,
    {x | e p.1 x < Real.exp (-(p.2.val : ℝ)) * act (J.p (ratTime p.2)) (e p.1) x}
  let B₃ := {x | ¬ Tendsto (fun n => e (φ n) x) atTop (𝓝 0)}
  have hB₁ : G.cap B₁ = 0 := by
    change (G.capacityOuterMeasure hD) B₁ = 0
    exact measure_iUnion_null h1
  have hB₂ : G.cap B₂ = 0 := by
    change (G.capacityOuterMeasure hD) B₂ = 0
    exact measure_iUnion_null fun p => (hu p.1).excessive_qe G hD J (he p.1) (hb p.1) p.2
  let B := Sᶜ ∪ (B₁ ∪ (B₂ ∪ B₃))
  have hB : G.cap B = 0 := by
    change (G.capacityOuterMeasure hD) B = 0
    exact measure_union_null hS (measure_union_null hB₁ (measure_union_null hB₂ hφ))
  obtain ⟨N, hN, hNcap, hsub, hInv⟩ := G.invariant_polar_hull hD
    (fun q : PositiveRat => J.p (ratTime q)) (fun q => G.semigroup (ratTime q))
    (fun q => J.p_rep _ (ratRate q).property) hB
  have hYS : Nᶜ ⊆ S := by
    intro x hx
    by_contra hs
    exact hx (hsub (Or.inl hs))
  refine ⟨Nᶜ, hN.compl, hYS, by simpa only [compl_compl] using hNcap,
    fun x hx q => by simpa only [compl_compl] using hInv x hx q, fun x hx => ?_⟩
  have hh (n : ℕ) (T : ℝ≥0) :
      P x (hitBy (O n) T) ≤ ENNReal.ofReal (Real.exp (T : ℝ) * e n x) := by
    refine measure_hitBy_le J hP hN.compl
      (fun y hy q => by simpa only [compl_compl] using hInv y hy q)
      (hO n).measurableSet (he n).1 (hb n) ?_ ?_ hx T
    · intro y hy hyO
      by_contra hbad
      exact hy (hsub (Or.inr (Or.inl (mem_iUnion.mpr ⟨n, hyO, hbad⟩))))
    · intro y hy q
      by_contra! hbad
      exact hy (hsub (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨(n, q), hbad⟩)))))
  have hfinite (T : ℝ≥0) : P x (⋂ k, hitBy (O k) T) = 0 := by
    have hxe : Tendsto (fun n => e (φ n) x) atTop (𝓝 0) :=
      not_not.mp fun hbad => hx (hsub (Or.inr (Or.inr (Or.inr hbad))))
    have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (T : ℝ) * e (φ n) x))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp (hxe.const_mul (Real.exp (T : ℝ)))
    exact le_antisymm (ge_of_tendsto' hlim fun n =>
      (measure_mono (iInter_subset _ (φ n))).trans (hh (φ n) T)) zero_le
  exact ⟨hfinite, measure_iUnion_null fun n => hfinite (n : ℝ≥0)⟩

/-- A polar set has open neighborhoods giving a measurable null envelope for
simultaneous rational visits, on a Borel co-polar refinement of the starts. -/
theorem exists_polar_hitEnvelope (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    {P : Kernel Z (Path Z)} [IsMarkovKernel P] (hP : IsRationalMarkovLaw J P)
    {S B : Set Z} (hS : G.cap Sᶜ = 0) (hB : G.cap B = 0) :
    ∃ (O : ℕ → Set Z) (Y : Set Z), Antitone O ∧ (∀ k, IsOpen (O k) ∧ B ⊆ O k) ∧
      Tendsto (fun k => G.cap (O k)) atTop (𝓝 0) ∧
      MeasurableSet (hitEnvelope O) ∧ MeasurableSet Y ∧ Y ⊆ S ∧ G.cap Yᶜ = 0 ∧
      ∀ x ∈ Y, P x (hitEnvelope O) = 0 := by
  obtain ⟨K, hK, hdisj⟩ := G.exists_capNest_of_null hB
  let O (k : ℕ) := (K k)ᶜ
  have hopen (k : ℕ) : IsOpen (O k) := (hK.2.1 k).isOpen_compl
  obtain ⟨Y, hY, hsub, hYcap, _, hh⟩ := exists_no_hitEnvelope J hD hreg hP hS O hopen hK.2.2
  exact ⟨O, Y, fun _ _ hk => compl_subset_compl.mpr (hK.1 hk),
    fun k => ⟨hopen k, fun x hx hk => Set.disjoint_left.mp hdisj hx (mem_iUnion.mpr ⟨k, hk⟩)⟩,
    hK.2.2, measurableSet_hitEnvelope (fun k => (hopen k).measurableSet), hY, hsub, hYcap,
    fun x hx => (hh x hx).2⟩

/-- The countable rational compact-containment event. -/
def containmentEvent (L : ℕ → Set Z) : Set (Path Z) :=
  {w | ∀ n : ℕ, ∃ k, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ (n : ℝ≥0) → w q ∈ L k}

omit [TopologicalSpace Z] [MeasurableSpace Z] [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m] in
theorem containmentEvent_eq (L : ℕ → Set Z) :
    containmentEvent L = (hitEnvelope fun k => (L k)ᶜ)ᶜ := by
  classical
  ext w
  simp [containmentEvent, hitEnvelope, hitBy]

/-- The compact blocks refine the supplied continuity nest and lie inside its
safe set. Almost surely every rational trace on a bounded horizon lies in one
such block, for all starts in a single Borel co-polar subset of the safe set. -/
theorem exists_compact_containment (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    {P : Kernel Z (Path Z)} [IsMarkovKernel P] (hP : IsRationalMarkovLaw J P)
    {N : Set Z} (reg : KernelRegularity.Data G J N) :
    ∃ (L : ℕ → Set Z) (Y : Set Z), G.IsCapNest L ∧
      (∀ k, IsCompact (L k) ∧ L k ⊆ reg.Fk k ∧ L k ⊆ reg.safe) ∧
      MeasurableSet Y ∧ Y ⊆ reg.safe ∧ G.cap Yᶜ = 0 ∧
      MeasurableSet (containmentEvent L) ∧
      ∀ x ∈ Y, ∀ᵐ w ∂P x, w ∈ containmentEvent L := by
  obtain ⟨K, hK, hdisj⟩ := G.exists_capNest_of_null reg.fullCap
  let L (k : ℕ) := reg.Fk k ∩ K k
  have hL : G.IsCapNest L := G.capNest_inter hD reg.capNest hK
  have hb (k : ℕ) : IsCompact (L k) ∧ L k ⊆ reg.Fk k ∧ L k ⊆ reg.safe := by
    refine ⟨(reg.compact k).inter_right (hK.2.1 k), inter_subset_left, ?_⟩
    intro x hx
    by_contra hx'
    exact Set.disjoint_left.mp hdisj hx' (mem_iUnion.mpr ⟨k, hx.2⟩)
  have hopen (k : ℕ) : IsOpen ((L k)ᶜ) := (hL.2.1 k).isOpen_compl
  obtain ⟨Y, hY, hsub, hYcap, _, hh⟩ :=
    exists_no_hitEnvelope J hD hreg hP reg.fullCap (fun k => (L k)ᶜ) hopen hL.2.2
  refine ⟨L, Y, hL, hb, hY, hsub, hYcap, ?_, fun x hx => ?_⟩
  · rw [containmentEvent_eq]
    exact (measurableSet_hitEnvelope (fun k => (hopen k).measurableSet)).compl
  · rw [containmentEvent_eq]
    exact ae_iff.mpr (by simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using (hh x hx).2)

end Regular
end Ginibre.Dirichlet.ClosedForm.PolarHitting
