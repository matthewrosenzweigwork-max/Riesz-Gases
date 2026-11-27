import Ginibre.Dirichlet.QuasiContResolvent

/-! Borel quasi-continuous representatives and convergence in form capacity. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

/-- A Borel quasi-continuous representative of an L² value. -/
def IsQRep (v : Lp ℝ 2 μ) (g : X → ℝ) : Prop :=
  Measurable g ∧ F.QuasiContinuous g ∧ (⇑v =ᵐ[μ] g)

/-- Modifying a quasi-continuous function on a polar set preserves quasi-continuity. -/
theorem QuasiContinuous.congr_of_cap_eq_zero (hD : F.IsDirichlet)
    {A : Set X} (hA : F.cap A = 0) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (heq : EqOn f g Aᶜ) : F.QuasiContinuous g := by
  obtain ⟨K, hK, hcont⟩ := hf
  obtain ⟨L, hL, hdisj⟩ := F.exists_capNest_of_null hA
  have hmem (n : ℕ) : L n ⊆ Aᶜ :=
    fun _ hx ha => Set.disjoint_left.mp hdisj ha (mem_iUnion.mpr ⟨n, hx⟩)
  exact ⟨fun n => K n ∩ L n, F.capNest_inter hD hK hL, fun n =>
    ((hcont n).mono inter_subset_left).congr fun x hx => (heq (hmem n hx.2)).symm⟩

/-- A measurable modification on a polar set represents the same L² value. -/
theorem IsQRep.congr_of_cap_eq_zero [OpensMeasurableSpace X] (hD : F.IsDirichlet)
    {A : Set X} (hA : F.cap A = 0) {v : Lp ℝ 2 μ} {f g : X → ℝ}
    (hf : F.IsQRep v f) (hg : Measurable g) (heq : EqOn f g Aᶜ) : F.IsQRep v g := by
  have hnull : μ A = 0 := le_antisymm ((F.measure_le_cap A).trans hA.le) bot_le
  have ha : ∀ᵐ x ∂μ, x ∈ Aᶜ := ae_iff.mpr (by simpa using hnull)
  exact ⟨hg, QuasiContinuous.congr_of_cap_eq_zero F hD hA hf.2.1 heq,
    hf.2.2.trans (ha.mono fun _ hx => heq hx)⟩

/-- Every polar set is contained in a Borel polar set. -/
theorem exists_borel_polar_superset [OpensMeasurableSpace X] {A : Set X}
    (hA : F.cap A = 0) : ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ F.cap B = 0 := by
  obtain ⟨K, hK, hdisj⟩ := F.exists_capNest_of_null hA
  exact ⟨(⋃ n, K n)ᶜ, (MeasurableSet.iUnion fun n => (hK.2.1 n).measurableSet).compl,
    Set.disjoint_left.mp hdisj, F.cap_compl_iUnion_eq_zero hK⟩

/-- A countable family of polar exceptions has a single Borel polar hull. -/
theorem exists_borel_polar_superset_iUnion [OpensMeasurableSpace X] (hD : F.IsDirichlet)
    (A : ℕ → Set X) (hA : ∀ n, F.cap (A n) = 0) :
    ∃ B : Set X, MeasurableSet B ∧ (⋃ n, A n) ⊆ B ∧ F.cap B = 0 := by
  apply F.exists_borel_polar_superset
  apply le_antisymm _ bot_le
  change F.cap (⋃ n, A n) ≤ 0
  simpa only [hA, tsum_zero] using F.cap_iUnion_le hD A

/-- Keep the continuous restrictions on a nest and put zero on its polar complement. -/
theorem QuasiContinuous.exists_borel_representative [OpensMeasurableSpace X]
    {f : X → ℝ} (hf : F.QuasiContinuous f) :
    ∃ g : X → ℝ, Measurable g ∧ F.QuasiContinuous g ∧ f =ᵐ[μ] g := by
  classical
  obtain ⟨K, hK, hcont⟩ := hf
  let S := ⋃ n, K n
  let g := S.indicator f
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n => (hK.2.1 n).measurableSet
  have hkeep : EqOn g f S := fun _ hx => indicator_of_mem hx f
  have hrestr : Measurable (S.domRestrict f) := by
    convert measurable_iUnionLift (t := K) (f := fun n => (K n).domRestrict f)
      (fun _ _ _ _ _ => rfl) (T := S) Subset.rfl
      (fun n => (hK.2.1 n).measurableSet) (fun n => (hcont n).domRestrict.measurable) using 1
    funext x
    obtain ⟨n, hn⟩ := mem_iUnion.mp x.2
    exact (iUnionLift_of_mem (f := fun n => (K n).domRestrict f) x hn).symm
  have hg : Measurable g := by
    apply measurable_of_restrict_of_restrict_compl hS
    · have he : S.domRestrict g = S.domRestrict f := funext fun x => hkeep x.2
      exact he.symm ▸ hrestr
    · have he : Sᶜ.domRestrict g = fun _ => 0 := funext fun x => indicator_of_notMem x.2 f
      rw [he]
      exact measurable_const
  have hzero := F.cap_compl_iUnion_eq_zero hK
  have hnull : μ Sᶜ = 0 := le_antisymm ((F.measure_le_cap _).trans hzero.le) bot_le
  refine ⟨g, hg, ⟨K, hK, fun n => (hcont n).congr fun x hx => hkeep (mem_iUnion.mpr ⟨n, hx⟩)⟩, ?_⟩
  exact (ae_iff.mpr hnull).mono fun _ hx => (hkeep hx).symm

/-- Borel quasi-continuous versions for all form-domain elements. -/
theorem exists_qrep [OpensMeasurableSpace X] (hD : F.IsDirichlet)
    (hd : Dense {v : D | ∃ g : C(X, ℝ), F.incl v =ᵐ[μ] g}) (u : D) :
    ∃ g : X → ℝ, F.IsQRep (F.incl u) g := by
  obtain ⟨f, hf, hval⟩ := F.exists_quasiContinuous_version hD hd u
  obtain ⟨g, hgm, hg, heq⟩ := QuasiContinuous.exists_borel_representative F hf
  exact ⟨g, hgm, hg, hval.trans heq⟩

/-- L154's resolvent version, with Borel measurability supplied by the nest patch. -/
theorem resolvent_qrep [CompactSpace X] [OpensMeasurableSpace X] (hD : F.IsDirichlet)
    (hreg : F.RegularOnCompact) (a : ℝ) (ha : 0 < a) (v : Lp ℝ 2 μ) :
    ∃ g : X → ℝ, F.IsQRep (F.resolvent a ha v) g ∧
      ∀ w : X → ℝ, F.IsQRep (F.resolvent a ha v) w → F.cap {x | g x ≠ w x} = 0 := by
  obtain ⟨f, hf, hval, _⟩ := F.exists_quasiContinuous_resolvent hD hreg a ha v
  obtain ⟨g, hgm, hg, heq⟩ := QuasiContinuous.exists_borel_representative F hf
  have hrep := hval.trans heq
  exact ⟨g, ⟨hgm, hg, hrep⟩, fun _ hw =>
    F.quasiContinuous_unique hD hg hw.2.1 (hrep.symm.trans hw.2.2)⟩

omit [MeasurableSpace X] in
private theorem exists_open_trace {f : X → ℝ} {K : Set X}
    (hcont : ContinuousOn f K) {V : Set ℝ} (hV : IsOpen V) :
    ∃ U : Set X, IsOpen U ∧ ∀ x ∈ K, x ∈ U ↔ f x ∈ V := by
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (hV.preimage hcont.domRestrict)
  exact ⟨U, hU, fun x hx => Set.ext_iff.mp he ⟨x, hx⟩⟩

private theorem cap_negative_on_open_le_compl [OpensMeasurableSpace X]
    {G K : Set X} (hG : IsOpen G) (hK : IsClosed K) {f : X → ℝ}
    (hcont : ContinuousOn f (G ∩ K)) (hae : ∀ᵐ x ∂μ.restrict G, 0 ≤ f x) :
    F.cap {x | x ∈ G ∧ f x < 0} ≤ F.cap Kᶜ := by
  have hp := (ae_restrict_iff' hG.measurableSet).mp hae
  obtain ⟨U, hU, he⟩ := exists_open_trace hcont (isOpen_Iio (a := (0 : ℝ)))
  have hnull : (U ∩ G) ∪ Kᶜ =ᵐ[μ] Kᶜ := by
    filter_upwards [hp] with x hx
    apply propext
    constructor
    · rintro (⟨hu, hg⟩ | hk)
      · exact fun h => (not_lt_of_ge (hx hg)) ((he x ⟨hg, h⟩).mp hu)
      · exact hk
    · exact Or.inr
  rw [F.cap_eq_capOpen hK.isOpen_compl, ← F.capOpen_congr hnull]
  apply F.cap_le_capOpen ((hU.inter hG).union hK.isOpen_compl)
  intro x hx
  by_cases hk : x ∈ K
  · exact Or.inl ⟨(he x ⟨hx.1, hk⟩).mpr hx.2, hx.1⟩
  · exact Or.inr hk

/-- FOT Lemma 2.1.4 on an open set, in the small-open-deletion formulation. -/
theorem nonneg_qe_of_continuousOn_open_off_small [OpensMeasurableSpace X]
    {G : Set X} (hG : IsOpen G) {f : X → ℝ}
    (hqc : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ O : Set X, IsOpen O ∧ F.cap O < ε ∧ ContinuousOn f (G ∩ Oᶜ))
    (hae : ∀ᵐ x ∂μ.restrict G, 0 ≤ f x) : F.cap {x | x ∈ G ∧ f x < 0} = 0 := by
  apply le_antisymm ?_ bot_le
  by_contra! hpos
  obtain ⟨O, hO, hcap, hcont⟩ := hqc _ hpos
  have hle := F.cap_negative_on_open_le_compl hG hO.isClosed_compl hcont hae
  rw [compl_compl] at hle
  exact (not_lt_of_ge hle) hcap

/-- Localized sign transfer using the restrictions of an ambient capacity nest. -/
theorem nonneg_qe_of_continuousOn_open_nest [OpensMeasurableSpace X]
    {G : Set X} (hG : IsOpen G) {f : X → ℝ} {K : ℕ → Set X}
    (hK : F.IsCapNest K) (hcont : ∀ n, ContinuousOn f (G ∩ K n))
    (hae : ∀ᵐ x ∂μ.restrict G, 0 ≤ f x) :
    F.cap {x | x ∈ G ∧ f x < 0} = 0 := by
  apply le_antisymm _ bot_le
  exact ge_of_tendsto' hK.2.2 fun n =>
    F.cap_negative_on_open_le_compl hG (hK.2.1 n) (hcont n) hae

/-- Localized sign transfer for a globally quasi-continuous function. -/
theorem quasiContinuous_nonneg_qe_on_open [OpensMeasurableSpace X]
    {G : Set X} (hG : IsOpen G) {f : X → ℝ} (hf : F.QuasiContinuous f)
    (hae : ∀ᵐ x ∂μ.restrict G, 0 ≤ f x) : F.cap {x | x ∈ G ∧ f x < 0} = 0 := by
  obtain ⟨K, hK, hcont⟩ := hf
  exact F.nonneg_qe_of_continuousOn_open_nest hG hK (fun n => (hcont n).mono inter_subset_right) hae

/-- The one-sided 1-capacity estimate for a quasi-continuous representative. -/
theorem cap_gt_le_of_quasiContinuous (hD : F.IsDirichlet) (u : D)
    {g : X → ℝ} (hg : F.QuasiContinuous g) (hrep : F.incl u =ᵐ[μ] g)
    {a : ℝ} (ha : 0 < a) :
    F.cap {x | a < g x} ≤ ENNReal.ofReal ((‖u‖ / a) ^ 2) := by
  obtain ⟨K, hK, hcont⟩ := hg
  let C := ENNReal.ofReal ((‖u‖ / a) ^ 2)
  have ht : Tendsto (fun n => C + F.cap (K n)ᶜ) atTop (𝓝 C) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).add hK.2.2
  apply ge_of_tendsto' ht
  intro n
  obtain ⟨U, hU, he⟩ := exists_open_trace (hcont n) (isOpen_Ioi (a := a))
  have hcover : {x | a < g x} ⊆ U ∪ (K n)ᶜ := by
    intro x hx
    by_cases hk : x ∈ K n
    · exact Or.inl ((he x hk).mpr hx)
    · exact Or.inr hk
  have hsplit : U ∪ (K n)ᶜ = (U ∩ K n) ∪ (K n)ᶜ := by
    ext x
    by_cases hk : x ∈ K n <;> simp [hk]
  have had : a⁻¹ • u ∈ F.admissible (U ∩ K n) := by
    change ∀ᵐ x ∂μ, x ∈ U ∩ K n → 1 ≤ F.incl (a⁻¹ • u) x
    rw [map_smul]
    filter_upwards [hrep, Lp.coeFn_smul a⁻¹ (F.incl u)] with x hx hs hm
    rw [hs, Pi.smul_apply, smul_eq_mul, hx, ← div_eq_inv_mul]
    exact (one_le_div ha).mpr ((he x hm.2).mp hm.1).le
  have hc : F.capOpen (U ∩ K n) ≤ C := by
    simpa only [C, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_inv_mul] using
      F.capOpen_le had
  calc
    F.cap {x | a < g x} ≤ F.capOpen (U ∪ (K n)ᶜ) :=
      F.cap_le_capOpen (hU.union (hK.2.1 n).isOpen_compl) hcover
    _ ≤ F.capOpen (U ∩ K n) + F.capOpen (K n)ᶜ :=
      hsplit ▸ F.capOpen_union_le hD (U ∩ K n) (K n)ᶜ
    _ ≤ C + F.cap (K n)ᶜ := by
      rw [F.cap_eq_capOpen (hK.2.1 n).isOpen_compl]
      exact add_le_add hc le_rfl

/-- Both tails of an arbitrary quasi-continuous representative are controlled
by the squared form norm, with the same constant as for continuous representatives. -/
theorem cap_abs_gt_le_of_quasiContinuous (hD : F.IsDirichlet) (u : D)
    {g : X → ℝ} (hg : F.QuasiContinuous g) (hrep : F.incl u =ᵐ[μ] g)
    {a : ℝ} (ha : 0 < a) :
    F.cap {x | a < |g x|} ≤ ENNReal.ofReal (2 * (‖u‖ / a) ^ 2) := by
  have hn : F.incl (-u) =ᵐ[μ] (-g) := by
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (hrep.mono fun _ hx => congrArg Neg.neg hx)
  have hqc : F.QuasiContinuous (-g) :=
    QuasiContinuous.comp_continuous F hg continuous_neg
  have hsub : {x | a < |g x|} ⊆ {x | a < g x} ∪ {x | a < (-g) x} := by
    intro x hx
    change a < |g x| at hx
    change a < g x ∨ a < -g x
    rcases le_or_gt 0 (g x) with h | h
    · exact Or.inl (by simpa only [abs_of_nonneg h] using hx)
    · exact Or.inr (by simpa only [abs_of_neg h] using hx)
  calc
    F.cap {x | a < |g x|} ≤ F.cap {x | a < g x} + F.cap {x | a < (-g) x} :=
      (F.cap_mono hsub).trans (F.cap_union_le hD _ _)
    _ ≤ ENNReal.ofReal ((‖u‖ / a) ^ 2) + ENNReal.ofReal ((‖-u‖ / a) ^ 2) :=
      add_le_add (F.cap_gt_le_of_quasiContinuous hD u hg hrep ha)
        (F.cap_gt_le_of_quasiContinuous hD (-u) hqc hn ha)
    _ = _ := by rw [norm_neg, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← two_mul]

/-- Two functions that are quasi-continuous are so on a common nest, and so is their difference. -/
theorem QuasiContinuous.sub (hD : F.IsDirichlet) {g f : X → ℝ}
    (hg : F.QuasiContinuous g) (hf : F.QuasiContinuous f) :
    F.QuasiContinuous (g - f) := by
  obtain ⟨K, hK, hg⟩ := hg
  obtain ⟨L, hL, hf⟩ := hf
  exact ⟨fun n => K n ∩ L n, F.capNest_inter hD hK hL, fun n =>
    ((hg n).mono inter_subset_left).sub ((hf n).mono inter_subset_right)⟩

/-- Form-norm convergence gives a strictly increasing subsequence converging
pointwise quasi-everywhere for any specified quasi-continuous versions. -/
theorem exists_qe_tendsto_subseq (hD : F.IsDirichlet)
    {u : ℕ → D} {v : D} (hu : Tendsto u atTop (𝓝 v))
    {g : ℕ → X → ℝ} {f : X → ℝ}
    (hg : ∀ n, F.QuasiContinuous (g n)) (hf : F.QuasiContinuous f)
    (hgu : ∀ n, F.incl (u n) =ᵐ[μ] g n) (hfv : F.incl v =ᵐ[μ] f) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      F.cap {x | ¬ Tendsto (fun j => g (k j) x) atTop (𝓝 (f x))} = 0 := by
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsmall (j : ℕ) : ∀ᶠ n in atTop, ‖u n - v‖ < (r j) ^ 2 :=
    (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hu)).2 _ (sq_pos_of_pos (hr j))
  obtain ⟨k, hmono, hk⟩ := extraction_forall_of_eventually hsmall
  let bad (j : ℕ) : Set X := {x | r j < |g (k j) x - f x|}
  have hbound (j : ℕ) : F.cap (bad j) ≤ ENNReal.ofReal (2 * r j) := by
    have heq : F.incl (u (k j) - v) =ᵐ[μ] (g (k j) - f) := by
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hgu (k j)).sub hfv)
    refine (F.cap_abs_gt_le_of_quasiContinuous hD _ (QuasiContinuous.sub F hD (hg _) hf)
      heq (hr j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : ‖u (k j) - v‖ / r j ≤ r j :=
      (div_le_iff₀ (hr j)).mpr (by simpa only [pow_two] using (hk j).le)
    have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hr j).le) hdiv 2
    have hr₂ : r j ^ 2 ≤ r j := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right (hr₁ j) (hr j).le
    exact mul_le_mul_of_nonneg_left (hsq.trans hr₂) (by norm_num)
  let B (j : ℕ) := ENNReal.ofReal (2 * r j)
  have hfin : (∑' j, B j) ≠ ⊤ := by
    rw [show (∑' j, B j) = ENNReal.ofReal (∑' j, 2 * r j) from
      (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity [hr j]) (hrs.mul_left 2)).symm]
    exact ENNReal.ofReal_ne_top
  have hlimsup : {x | ¬ Tendsto (fun j => g (k j) x) atTop (𝓝 (f x))} ⊆
      ⋂ m : ℕ, ⋃ j : ℕ, bad (j + m) := by
    intro x hx
    by_contra hmiss
    apply hx
    have hm : ∃ m : ℕ, x ∉ ⋃ j : ℕ, bad (j + m) := by
      by_contra! hall
      exact hmiss (mem_iInter.mpr hall)
    obtain ⟨m, hm⟩ := hm
    have hd : ∀ᶠ j : ℕ in atTop, dist (g (k j) x) (f x) ≤ r j := by
      filter_upwards [eventually_ge_atTop m] with j hj
      rw [Real.dist_eq]
      apply le_of_not_gt
      intro hbad
      exact hm (mem_iUnion.mpr ⟨j - m, by
        change r (j - m + m) < |g (k (j - m + m)) x - f x|
        rwa [Nat.sub_add_cancel hj]⟩)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd hrs.tendsto_atTop_zero
  refine ⟨k, hmono, le_antisymm ?_ bot_le⟩
  apply ge_of_tendsto' (ENNReal.tendsto_sum_nat_add B hfin)
  intro m
  exact (F.cap_mono (hlimsup.trans (iInter_subset _ m))).trans
    ((F.cap_iUnion_le hD _).trans (ENNReal.tsum_le_tsum fun j => hbound (j + m)))

end Ginibre.Dirichlet.ClosedForm
