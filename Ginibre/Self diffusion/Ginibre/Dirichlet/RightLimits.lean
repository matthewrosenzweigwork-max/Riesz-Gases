import Ginibre.Dirichlet.FormDomainSemigroup
import Ginibre.Dirichlet.RegularKernels

/-! A common rational subsequence for the two pointwise kernel limits. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

private theorem cap_abs_sub_le_of_norm_sub_le (hD : F.IsDirichlet)
    {u v : D} {g f : X → ℝ} (hg : F.IsQRep (F.incl v) g) (hf : F.IsQRep (F.incl u) f)
    {a : ℝ} (ha : 0 < a) (hsmall : ‖v - u‖ ≤ a ^ 2) :
    F.cap {x | a < |g x - f x|} ≤ ENNReal.ofReal (2 * a ^ 2) := by
  have heq : F.incl (v - u) =ᵐ[μ] (g - f) := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hg.2.2.sub hf.2.2)
  refine (F.cap_abs_gt_le_of_quasiContinuous hD _ (QuasiContinuous.sub F hD hg.2.1 hf.2.1)
    heq ha).trans (ENNReal.ofReal_le_ofReal ?_)
  have hdiv : ‖v - u‖ / a ≤ a :=
    (div_le_iff₀ ha).mpr (by simpa only [pow_two] using hsmall)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) ha.le) hdiv 2) (by norm_num)

/-- One subsequence works simultaneously for the whole countable family. The
exception is the actual joint failure set of the specified representatives. -/
theorem exists_countable_qe_tendsto_subseq (hD : F.IsDirichlet)
    {ι : Type*} [Countable ι] {u : ι → D} {v : ι → ℕ → D}
    {f : ι → X → ℝ} {g : ι → ℕ → X → ℝ}
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 (u i)))
    (hf : ∀ i, F.IsQRep (F.incl (u i)) (f i))
    (hg : ∀ i n, F.IsQRep (F.incl (v i n)) (g i n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      MeasurableSet {x | ∃ i, ¬ Tendsto (fun j => g i (k j) x) atTop (𝓝 (f i x))} ∧
      F.cap {x | ∃ i, ¬ Tendsto (fun j => g i (k j) x) atTop (𝓝 (f i x))} = 0 := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  let r (j : ℕ) := (1 / 2 : ℝ) ^ j
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsmall (j : ℕ) : ∀ᶠ n in atTop, ∀ i : ι, Encodable.encode i ≤ j →
      ‖v i n - u i‖ < (r j) ^ 2 := by
    have hfin : (Encodable.encode ⁻¹' Iic j : Set ι).Finite :=
      (finite_Iic j).preimage Encodable.encode_injective.injOn
    exact (eventually_all_finite hfin).mpr fun i _ =>
      (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 (hv i))).2 _
        (sq_pos_of_pos (hr j))
  obtain ⟨k, hk, hkerr⟩ := extraction_forall_of_eventually hsmall
  let bad (i : ι) (j : ℕ) : Set X := {x | r j < |g i (k j) x - f i x|}
  let b (j : ℕ) := ENNReal.ofReal (2 * (r j) ^ 2)
  have hbound (i : ι) (j : ℕ) (hij : Encodable.encode i ≤ j) : F.cap (bad i j) ≤ b j :=
    F.cap_abs_sub_le_of_norm_sub_le hD (hg i (k j)) (hf i) (hr j) (hkerr j i hij).le
  have hsum : (∑' j, b j) ≠ ⊤ := by
    have hreal : Summable (fun j => 2 * (r j) ^ 2) := by
      have he (j : ℕ) : (r j) ^ 2 = ((1 / 2 : ℝ) ^ 2) ^ j := by
        dsimp [r]
        rw [← pow_mul, mul_comm j 2, pow_mul]
      simp_rw [he]
      exact (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)^2) (by norm_num) (by norm_num)).mul_left 2
    rw [show (∑' j, b j) = ENNReal.ofReal (∑' j, 2 * (r j) ^ 2) from
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hreal).symm]
    exact ENNReal.ofReal_ne_top
  let failed (i : ι) : Set X := {x | ¬ Tendsto (fun j => g i (k j) x) atTop (𝓝 (f i x))}
  have htail (i : ι) (m : ℕ) : failed i ⊆ ⋃ j : ℕ, bad i (j + m) := by
    intro x hx
    by_contra hmiss
    apply hx
    have hd : ∀ᶠ j in atTop, dist (g i (k j) x) (f i x) ≤ r j := by
      filter_upwards [eventually_ge_atTop m] with j hj
      rw [Real.dist_eq]
      apply le_of_not_gt
      intro hbad
      apply hmiss
      exact mem_iUnion.mpr ⟨j - m, by simpa [Nat.sub_add_cancel hj] using
        (show x ∈ bad i j from hbad)⟩
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd hrs.tendsto_atTop_zero
  have hpolar (i : ι) : F.cap (failed i) = 0 := by
    apply le_antisymm ?_ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_sum_nat_add b hsum)
    filter_upwards [eventually_ge_atTop (Encodable.encode i)] with m hm
    exact (F.cap_mono (htail i m)).trans ((F.cap_iUnion_le hD _).trans
      (ENNReal.tsum_le_tsum fun j => hbound i (j + m) (hm.trans (Nat.le_add_left m j))))
  have hunion : {x | ∃ i, ¬ Tendsto (fun j => g i (k j) x) atTop (𝓝 (f i x))} =
      ⋃ i, failed i := by ext x; simp [failed]
  refine ⟨k, hk, ?_, ?_⟩ <;> rw [hunion]
  · exact MeasurableSet.iUnion fun i =>
      (measurableSet_tendsto_fun (l := atTop) (fun j => (hg i (k j)).1) (hf i).1).compl
  · apply le_antisymm ?_ bot_le
    change F.cap (⋃ i, failed i) ≤ (0 : ℝ≥0∞)
    simpa only [F.capacityOuterMeasure_apply, hpolar, tsum_zero] using
      (measure_iUnion_le (μ := F.capacityOuterMeasure hD) failed)

variable {F} in
/-- The pointwise discounted secant of the rate-one resolvent at a rational time. -/
noncomputable def rationalSecant (J : F.AnalyticKernels) (q : PositiveRat) (f : X → ℝ) (x : X) : ℝ :=
  let R := act (J.r (⟨1, one_pos⟩ : PositiveRate))
  (R f x - Real.exp (-(q.val : ℝ)) * R (act (J.p (ratTime q)) f) x) / (q.val : ℝ)

private noncomputable def rationalSecantVector (q : PositiveRat) (u : D) : D :=
  ((q.val : ℝ)⁻¹) • (F.solve 1 zero_lt_one (F.incl u) -
    Real.exp (-(q.val : ℝ)) • F.solve 1 zero_lt_one (F.semigroup (ratTime q) (F.incl u)))

private theorem ratTime_eq_toNNReal (q : PositiveRat) :
    ratTime q = (q.val : ℝ).toNNReal := by
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (ratRate q).property.le).symm

private theorem isQRep_act [IsFiniteMeasure μ] {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {L : Kernel X X} (hL : F.RepresentsQC T L) {v : Lp ℝ 2 μ} {f : X → ℝ}
    (hf : F.IsQRep v f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    F.IsQRep (T v) (act L f) := by
  obtain ⟨C, hC⟩ := hb
  have hLp : MemLp f 2 μ := MemLp.of_bound hf.1.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have heq : hLp.toLp f = v := Lp.ext (hLp.coeFn_toLp.trans hf.2.2.symm)
  rw [← heq]
  exact hL f hf.1 ⟨C, hC⟩ hLp

omit [TopologicalSpace X] in
private theorem exists_bound_act (L : Kernel X X) [IsFiniteKernel L] {f : X → ℝ}
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∃ C : ℝ, ∀ x, |act L f x| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨|C| * L.bound.toReal, fun x => ?_⟩
  have hrow := norm_integral_le_of_norm_le_const (μ := L x)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le ((hC y).trans (le_abs_self C)))
  exact (Real.norm_eq_abs _ ▸ hrow).trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono L.bound_ne_top (L.measure_le_bound x univ)) (abs_nonneg C))

private theorem isQRep_smul {v : Lp ℝ 2 μ} {f : X → ℝ}
    (hf : F.IsQRep v f) (c : ℝ) : F.IsQRep (c • v) (c • f) :=
  ⟨hf.1.const_smul c, QuasiContinuous.smul F hf.2.1 c,
    (Lp.coeFn_smul _ _).trans (hf.2.2.mono fun _ hx => congrArg (c • ·) hx)⟩

private theorem isQRep_sub (hD : F.IsDirichlet) {v w : Lp ℝ 2 μ} {f g : X → ℝ}
    (hf : F.IsQRep v f) (hg : F.IsQRep w g) : F.IsQRep (v - w) (f - g) :=
  ⟨hf.1.sub hg.1, QuasiContinuous.sub F hD hf.2.1 hg.2.1,
    (Lp.coeFn_sub _ _).trans (hf.2.2.sub hg.2.2)⟩

private theorem rationalSemigroup_isQRep [IsFiniteMeasure μ] (J : F.AnalyticKernels)
    (q : PositiveRat) {u : D} {f : X → ℝ} (hf : F.IsQRep (F.incl u) f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    F.IsQRep (F.incl (F.domainSemigroup (ratTime q) u)) (act (J.p (ratTime q)) f) := by
  rw [F.incl_domainSemigroup]
  exact F.isQRep_act (J.p_rep (ratTime q) (ratRate q).property) hf hb

private theorem rationalSecant_isQRep [IsFiniteMeasure μ] (hD : F.IsDirichlet)
    (J : F.AnalyticKernels) (q : PositiveRat) {u : D} {f : X → ℝ}
    (hf : F.IsQRep (F.incl u) f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    F.IsQRep (F.incl (F.rationalSecantVector q u)) (rationalSecant J q f) := by
  let a : PositiveRate := ⟨1, one_pos⟩
  have hP := F.rationalSemigroup_isQRep J q hf hb
  rw [F.incl_domainSemigroup] at hP
  have hR := F.isQRep_act (J.r_rep a) hf hb
  have hRP := F.isQRep_act (J.r_rep a) hP (exists_bound_act (J.p (ratTime q)) hb)
  have h := F.isQRep_smul
    (F.isQRep_sub hD hR (F.isQRep_smul hRP (Real.exp (-(q.val : ℝ))))) ((q.val : ℝ)⁻¹)
  have heq : rationalSecant J q f = ((q.val : ℝ)⁻¹) •
      (act (J.r a) f - Real.exp (-(q.val : ℝ)) • act (J.r a) (act (J.p (ratTime q)) f)) := by
    funext x
    simp only [rationalSecant, a, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm]
  rw [heq, rationalSecantVector, map_smul, map_sub, map_smul]
  exact h

variable {F} in
/-- The set where either limit fails for at least one test in the family. -/
def rightLimitException (J : F.AnalyticKernels) (S : Set (X → ℝ))
    (q : ℕ → PositiveRat) : Set X :=
  {x | ∃ f ∈ S, ¬
    (Tendsto (fun k => act (J.p (ratTime (q k))) f x) atTop (𝓝 (f x)) ∧
     Tendsto (fun k => rationalSecant J (q k) f x) atTop (𝓝 (f x)))}

/-- Choose the strictly decreasing rational times before the test and the
starting point. The exception records failure of either pointwise limit. -/
theorem AnalyticKernels.exists_shared_rational_right_limits [IsFiniteMeasure μ] [BorelSpace X]
    (J : F.AnalyticKernels) (hD : F.IsDirichlet) {S : Set (X → ℝ)} (hS : S.Countable)
    (hrep : ∀ f ∈ S, (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ ∃ u : D, F.IsQRep (F.incl u) f) :
    ∃ q : ℕ → PositiveRat, StrictAnti q ∧
      Tendsto (fun k => ((q k).val : ℝ)) atTop (𝓝 0) ∧
      MeasurableSet (rightLimitException J S q) ∧ F.cap (rightLimitException J S q) = 0 ∧
      ∀ f ∈ S, ∀ x ∉ rightLimitException J S q,
        Tendsto (fun k => act (J.p (ratTime (q k))) f x) atTop (𝓝 (f x)) ∧
        Tendsto (fun k => rationalSecant J (q k) f x) atTop (𝓝 (f x)) := by
  classical
  let _ : Countable S := hS.to_subtype
  have hdata (f : S) := hrep f.val f.property
  choose u hu using fun f => (hdata f).2
  let t (n : ℕ) : PositiveRat := ⟨1 / ((n : ℚ) + 1), by positivity⟩
  have htAnti : StrictAnti t := by
    intro n m hnm
    change (1 : ℚ) / ((m : ℚ) + 1) < 1 / ((n : ℚ) + 1)
    have hnm' : (n : ℚ) < (m : ℚ) := by exact_mod_cast hnm
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have ht : Tendsto (fun n => ((t n).val : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ratRate (t n)).property⟩
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let U : S ⊕ S → D := Sum.elim u u
  let V : S ⊕ S → ℕ → D := Sum.elim
    (fun f n => F.domainSemigroup (ratTime (t n)) (u f))
    (fun f n => F.rationalSecantVector (t n) (u f))
  let f : S ⊕ S → X → ℝ := Sum.elim Subtype.val Subtype.val
  let g : S ⊕ S → ℕ → X → ℝ := Sum.elim
    (fun f n => act (J.p (ratTime (t n))) f.val)
    (fun f n => rationalSecant J (t n) f.val)
  have hV (i : S ⊕ S) : Tendsto (V i) atTop (𝓝 (U i)) := by
    rcases i with i | i
    · simpa only [V, U, Sum.elim_inl, Function.comp_def, ratTime_eq_toNNReal] using
        (F.domainSemigroup_tendsto_zero (u i)).comp ht
    · simpa only [V, U, Sum.elim_inr, Function.comp_def, rationalSecantVector,
        ratTime_eq_toNNReal] using (F.form_secant_tendsto (u i)).comp ht
  have hf (i : S ⊕ S) : F.IsQRep (F.incl (U i)) (f i) := by
    rcases i with i | i <;> exact hu i
  have hg (i : S ⊕ S) (n : ℕ) : F.IsQRep (F.incl (V i n)) (g i n) := by
    rcases i with i | i
    · exact F.rationalSemigroup_isQRep J (t n) (hu i) (hdata i).1
    · exact F.rationalSecant_isQRep hD J (t n) (hu i) (hdata i).1
  obtain ⟨k, hk, hm, hcap⟩ := F.exists_countable_qe_tendsto_subseq hD hV hf hg
  have hex : rightLimitException J S (t ∘ k) =
      {x | ∃ i, ¬ Tendsto (fun j => g i (k j) x) atTop (𝓝 (f i x))} := by
    ext x
    constructor
    · rintro ⟨h, hh, hfail⟩
      rcases not_and_or.mp hfail with hp | hr
      · exact ⟨Sum.inl ⟨h, hh⟩, hp⟩
      · exact ⟨Sum.inr ⟨h, hh⟩, hr⟩
    · rintro ⟨i | i, hfail⟩
      · exact ⟨i.val, i.property, fun h => hfail h.1⟩
      · exact ⟨i.val, i.property, fun h => hfail h.2⟩
  refine ⟨t ∘ k, htAnti.comp_strictMono hk,
    (ht.mono_right nhdsWithin_le_nhds).comp hk.tendsto_atTop, hex ▸ hm, hex ▸ hcap, ?_⟩
  intro f hf x hx
  by_contra h
  exact hx ⟨f, hf, h⟩

end Ginibre.Dirichlet.ClosedForm
