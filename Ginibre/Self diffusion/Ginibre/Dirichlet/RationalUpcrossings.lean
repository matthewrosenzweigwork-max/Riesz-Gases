import Ginibre.Dirichlet.KernelRegularity
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Topology.Order.LiminfLimsup

/-! Doob's upcrossing argument on rational observation times. -/

noncomputable section

namespace Ginibre.Dirichlet.RationalUpcrossings

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MeasureTheory

local instance : Countable ℚ≥0 := NNRat.coe_injective.countable

/-- A strict right (respectively left) approach through nonnegative rational observations. -/
def right (t : ℝ≥0) : Filter ℚ≥0 := comap (fun q : ℚ≥0 => (q : ℝ≥0)) (𝓝[>] t)
def left (t : ℝ≥0) : Filter ℚ≥0 := comap (fun q : ℚ≥0 => (q : ℝ≥0)) (𝓝[<] t)

/-- A chronological chain of completed upcrossings, ending no later than the deadline.
A band of positive width makes all consecutive observation times in a chain distinct. -/
def Crosses {ι : Type*} [LE ι] (s : Set ι) (u : ι → ℝ) (a b : ℝ) : ℕ → ι → Prop
  | 0, _ => True
  | k + 1, t => ∃ l ∈ s, ∃ h ∈ s,
      l ≤ h ∧ h ≤ t ∧ u l ≤ a ∧ b ≤ u h ∧ Crosses s u a b k l

private theorem crosses_mono {ι : Type*} [Preorder ι] {s s' : Set ι}
    {u : ι → ℝ} {a b : ℝ} (hs : s ⊆ s') {k : ℕ} {t t' : ι}
    (ht : t ≤ t') (hc : Crosses s u a b k t) : Crosses s' u a b k t' := by
  induction k generalizing t t' with
  | zero => trivial
  | succ k ih =>
    obtain ⟨l, hl, h, hh, hlh, hht, hla, hbh, hc⟩ := hc
    exact ⟨l, hs hl, h, hs hh, hlh, hht.trans ht, hla, hbh, ih le_rfl hc⟩

private theorem crosses_measurable {Ω ι : Type*} [MeasurableSpace Ω] [LE ι] [Countable ι]
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (s : Set ι) (a b : ℝ) (k : ℕ) (t : ι) :
    MeasurableSet {ω | Crosses s (fun i => f i ω) a b k t} := by
  classical
  induction k generalizing t with
  | zero => simp [Crosses]
  | succ k ih =>
    have he : {ω | Crosses s (fun i => f i ω) a b (k + 1) t} =
        ⋃ (l : ι) (h : ι), (if l ∈ s ∧ h ∈ s ∧ l ≤ h ∧ h ≤ t then
          {ω | f l ω ≤ a} ∩ {ω | b ≤ f h ω} ∩ {ω | Crosses s (fun i => f i ω) a b k l}
          else ∅) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Crosses]
      constructor
      · rintro ⟨l, hl, h, hh, hlh, hht, hla, hbh, hc⟩
        exact ⟨l, h, by simp [hl, hh, hlh, hht, hla, hbh, hc]⟩
      · rintro ⟨l, h, hw⟩
        split at hw
        · rename_i hs
          exact ⟨l, hs.1, h, hs.2.1, hs.2.2.1, hs.2.2.2, hw.1.1, hw.1.2, hw.2⟩
        · exact False.elim hw
    rw [he]
    refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun h => ?_
    split
    · exact ((measurableSet_le (hf l) measurable_const).inter
        (measurableSet_le measurable_const (hf h))).inter (ih l)
    · exact MeasurableSet.empty

private theorem exists_rat_between {t t' : ℝ≥0} (h : t < t') :
    ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < t' := by
  obtain ⟨r, hl, hr⟩ := exists_rat_btwn (K := ℝ) (show (t : ℝ) < t' from h)
  have hr0 : 0 ≤ r := by exact_mod_cast t.property.trans hl.le
  use ⟨r, hr0⟩
  exact ⟨hl, hr⟩

/-- Strict approaches are nontrivial. This rules out convergence along the empty filter. -/
theorem right_neBot (t : ℝ≥0) : (right t).NeBot := by
  refine ((nhdsGT_basis t).comap _).neBot_iff.mpr ?_
  intro b hb
  obtain ⟨q, hq⟩ := exists_rat_between hb
  exact ⟨q, hq⟩

theorem left_neBot {t : ℝ≥0} (ht : 0 < t) : (left t).NeBot := by
  refine ((nhdsLT_basis_of_exists_lt ⟨0, ht⟩).comap _).neBot_iff.mpr ?_
  intro b hb
  obtain ⟨q, hq⟩ := exists_rat_between hb
  exact ⟨q, hq⟩

private theorem right_interval {t b : ℝ≥0} (hb : t < b) :
    ∀ᶠ q : ℚ≥0 in right t, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < b :=
  ((nhdsGT_basis t).comap _).mem_of_mem hb

private theorem left_interval {t b : ℝ≥0} (ht : 0 < t) (hb : b < t) :
    ∀ᶠ q : ℚ≥0 in left t, b < (q : ℝ≥0) ∧ (q : ℝ≥0) < t :=
  ((nhdsLT_basis_of_exists_lt ⟨0, ht⟩).comap _).mem_of_mem hb

/-- Bounded traces with only finitely many upcrossings of every rational band have both
one-sided limits simultaneously. No ordering of the rationals by a single sequence is used. -/
theorem limits_of_finite_crossings {u : ℚ≥0 → ℝ} {C : ℝ} (hu : ∀ q, |u q| ≤ C)
    (hc : ∀ a b : ℚ, a < b → ∃ k : ℕ, ∀ t, ¬ Crosses univ u a b k t) :
    (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto u (right t) (𝓝 L)) ∧
      (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto u (left t) (𝓝 L)) := by
  have limit_of_no_oscillation (p : Filter ℚ≥0) [p.NeBot]
      (h : ∀ a b : ℚ, a < b → (∃ᶠ q in p, u q < (a : ℝ)) →
        (∃ᶠ q in p, (b : ℝ) < u q) → False) :
      ∃ L : ℝ, Tendsto u p (𝓝 L) := by
    have hu₁ : IsBoundedUnder (· ≤ ·) p u := ⟨C, by
      exact eventually_map.mpr (Eventually.of_forall fun q => (abs_le.mp (hu q)).2)⟩
    have hu₂ : IsBoundedUnder (· ≥ ·) p u := ⟨-C, by
      exact eventually_map.mpr (Eventually.of_forall fun q => (abs_le.mp (hu q)).1)⟩
    have heq : liminf u p = limsup u p := by
      apply (liminf_le_limsup hu₁ hu₂).antisymm
      by_contra! hgap
      obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hgap
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
      exact h a b (by exact_mod_cast hb)
        (frequently_lt_of_liminf_lt (IsBounded.isCobounded_ge hu₁) ha)
        (frequently_lt_of_lt_limsup (IsBounded.isCobounded_le hu₂) hb')
    exact ⟨limsup u p, tendsto_of_liminf_eq_limsup heq rfl hu₁ hu₂⟩
  constructor
  · intro t
    let := right_neBot t
    apply limit_of_no_oscillation (right t)
    intro a b hab hlo hhi
    obtain ⟨k, hk⟩ := hc a b hab
    have chain (j : ℕ) : ∀ r : ℚ≥0, t < (r : ℝ≥0) → Crosses univ u a b j r := by
      induction j with
      | zero => intro r hr; trivial
      | succ j ih =>
        intro r hr
        obtain ⟨h, hh, hth, hhr⟩ := (hhi.and_eventually (right_interval hr)).exists
        obtain ⟨l, hl, htl, hlh⟩ := (hlo.and_eventually (right_interval hth)).exists
        exact ⟨l, mem_univ _, h, mem_univ _, NNRat.cast_lt.mp hlh |>.le,
          NNRat.cast_lt.mp hhr |>.le, hl.le, hh.le, ih l htl⟩
    obtain ⟨r, _, hr, _⟩ := (hhi.and_eventually (right_interval (lt_add_one t))).exists
    exact hk r (chain k r hr)
  · intro t ht
    let := left_neBot ht
    apply limit_of_no_oscillation (left t)
    intro a b hab hlo hhi
    obtain ⟨k, hk⟩ := hc a b hab
    have chain (j : ℕ) : ∃ r : ℚ≥0, (r : ℝ≥0) < t ∧ Crosses univ u a b j r := by
      induction j with
      | zero => exact ⟨0, by simpa using ht, trivial⟩
      | succ j ih =>
        obtain ⟨r, hr, hchain⟩ := ih
        obtain ⟨l, hl, hrl, hlt⟩ := (hlo.and_eventually (left_interval ht hr)).exists
        obtain ⟨h, hh, hlh, hht⟩ := (hhi.and_eventually (left_interval ht hlt)).exists
        exact ⟨h, hht, l, mem_univ _, h, mem_univ _, NNRat.cast_lt.mp hlh |>.le, le_rfl,
          hl.le, hh.le, crosses_mono Subset.rfl (NNRat.cast_lt.mp hrl).le hchain⟩
    obtain ⟨r, _, hchain⟩ := chain k
    exact hk r hchain

private def crossingEvent {Ω ι : Type*} [LE ι] (s : Set ι) (f : ι → Ω → ℝ)
    (a b : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ t, Crosses s (fun i => f i ω) a b k t}

private theorem crossingEvent_measurable {Ω ι : Type*} [MeasurableSpace Ω] [LE ι]
    [Countable ι] {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (s : Set ι) (a b : ℝ) (k : ℕ) :
    MeasurableSet (crossingEvent s f a b k) := by
  rw [show crossingEvent s f a b k = ⋃ t, {ω | Crosses s (fun i => f i ω) a b k t} by
    ext ω
    simp [crossingEvent]]
  exact MeasurableSet.iUnion (crosses_measurable hf s a b k)

/-- Any finite witness is seen on some finite grid. -/
private theorem crossingEvent_univ {Ω ι : Type*} [Preorder ι] (f : ι → Ω → ℝ)
    (a b : ℝ) (k : ℕ) :
    crossingEvent univ f a b k = ⋃ s : Finset ι, crossingEvent (↑s) f a b k := by
  classical
  have capture (ω : Ω) (n : ℕ) (t : ι) (hc : Crosses univ (fun i => f i ω) a b n t) :
      ∃ s : Finset ι, Crosses (↑s) (fun i => f i ω) a b n t := by
    induction n generalizing t with
    | zero => exact ⟨∅, trivial⟩
    | succ n ih =>
      obtain ⟨l, _, h, _, hlh, hht, hla, hbh, hrest⟩ := hc
      obtain ⟨s, hs⟩ := ih l hrest
      exact ⟨insert l (insert h s), l, by simp, h, by simp, hlh, hht, hla, hbh,
        crosses_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) le_rfl hs⟩
  ext ω
  simp only [crossingEvent, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := capture ω k t ht
    exact ⟨s, t, hs⟩
  · rintro ⟨s, t, ht⟩
    exact ⟨t, crosses_mono (subset_univ _) le_rfl ht⟩

/-- The greedy upper crossing time is no later than the last high point of any witness. -/
private theorem upperCrossingTime_le_of_crosses {Ω : Type*} {f : ℕ → Ω → ℝ} {ω : Ω}
    {a b : ℝ} {N k t : ℕ} (ht : t < N) (hc : Crosses univ (fun i => f i ω) a b k t) :
    upperCrossingTime a b f N k ω ≤ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    obtain ⟨l, _, h, _, hlh, hht, hla, hbh, hrest⟩ := hc
    have hl : lowerCrossingTimeAux a f (upperCrossingTime a b f N k ω) N ω ≤ l :=
      hittingBtwn_le_of_mem (ih ((hlh.trans hht).trans_lt ht) hrest)
        ((hlh.trans hht).trans ht.le) hla
    rw [upperCrossingTime_succ]
    exact (hittingBtwn_le_of_mem (hl.trans hlh) (hht.trans ht.le) hbh).trans hht

private theorem grid_estimate {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℚ≥0 → Ω → ℝ} {ℱ : Filtration ℚ≥0 mΩ}
    (hf : Submartingale f ℱ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∀ q, |f q ω| ≤ C) {a b : ℝ} (hab : a < b)
    {k : ℕ} (hk : 0 < k) (s : Finset ℚ≥0) :
    μ (crossingEvent (↑s) f a b k) ≤ ENNReal.ofReal ((C + |a|) / ((b - a) * k)) := by
  classical
  let d := insert 0 s
  let N := d.card
  have hN : 0 < N := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let iso := d.orderIsoOfFin rfl
  let q (i : ℕ) : ℚ≥0 := (iso ⟨min i (N - 1), by omega⟩).val
  have hq : Monotone q := by
    intro i j hij
    exact iso.monotone (show min i (N - 1) ≤ min j (N - 1) by omega)
  let v := f ∘ q
  let ℱ' : Filtration ℕ mΩ := ⟨fun i => ℱ (q i), fun _ _ hij => ℱ.mono (hq hij), fun i => ℱ.le (q i)⟩
  have hv : Submartingale v ℱ' μ :=
    ⟨fun i => hf.stronglyAdapted (q i), fun i j hij => hf.2.1 _ _ (hq hij),
      fun i => hf.integrable (q i)⟩
  have transfer (ω : Ω) (j : ℕ) (t : ℚ≥0) (ht : t ∈ d)
      (hc : Crosses (↑s) (fun i => f i ω) a b j t) :
      Crosses univ (fun i => v i ω) a b j (iso.symm ⟨t, ht⟩).val := by
    have lookup (x : ℚ≥0) (hx : x ∈ d) : q (iso.symm ⟨x, hx⟩).val = x := by
      have hidx := (iso.symm ⟨x, hx⟩).isLt
      change (iso ⟨min (iso.symm ⟨x, hx⟩).val (N - 1), _⟩).val = x
      have he : (⟨min (iso.symm ⟨x, hx⟩).val (N - 1), by omega⟩ : Fin N) =
          iso.symm ⟨x, hx⟩ := Fin.ext (by change min _ _ = _; omega)
      exact (congrArg (fun j : Fin N => (iso j).val) he).trans
        (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩))
    induction j generalizing t with
    | zero => trivial
    | succ j ih =>
      obtain ⟨l, hl, h, hh, hlh, hht, hla, hbh, hrest⟩ := hc
      have hld : l ∈ d := Finset.mem_insert_of_mem hl
      have hhd : h ∈ d := Finset.mem_insert_of_mem hh
      refine ⟨(iso.symm ⟨l, hld⟩).val, mem_univ _, (iso.symm ⟨h, hhd⟩).val, mem_univ _,
        iso.symm.monotone hlh, iso.symm.monotone hht, ?_, ?_, ih l hld hrest⟩
      · simpa [v, lookup l hld] using hla
      · simpa [v, lookup h hhd] using hbh
  let A := crossingEvent (↑s) f a b k
  have hA : MeasurableSet A :=
    crossingEvent_measurable (fun i => (hf.stronglyAdapted i).measurable.mono (ℱ.le i) le_rfl) _ _ _ _
  have hcross (ω : Ω) (hω : ω ∈ A) : k ≤ upcrossingsBefore a b v N ω := by
    obtain ⟨t, ht⟩ := hω
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨l, hl, h, hh, hlh, _, hla, hbh, hrest⟩ := ht
    have hhd : h ∈ d := Finset.mem_insert_of_mem hh
    have ht' : Crosses (↑s) (fun i => f i ω) a b (j + 1) h :=
      ⟨l, hl, h, hh, hlh, le_rfl, hla, hbh, hrest⟩
    have htime := upperCrossingTime_le_of_crosses (iso.symm ⟨h, hhd⟩).isLt
      (transfer ω (j + 1) h hhd ht')
    exact le_csSup (upperCrossingTime_lt_bddAbove hab)
      (htime.trans_lt (iso.symm ⟨h, hhd⟩).isLt)
  have hUp := hv.stronglyAdapted.integrable_upcrossingsBefore (μ := μ) (a := a) (b := b) (N := N) hab
  have hlow : (k : ℝ) * μ.real A ≤ ∫ ω, (upcrossingsBefore a b v N ω : ℝ) ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hA]
    apply integral_mono ((integrable_const _).indicator hA) hUp
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      change (k : ℝ) ≤ (upcrossingsBefore a b v N ω : ℝ)
      exact_mod_cast hcross ω hω
    · rw [indicator_of_notMem hω]
      positivity
  have hupp : (∫ ω, (v N ω - a)⁺ ∂μ) ≤ C + |a| := by
    have hm := ((hv.integrable N).sub (integrable_const a)).pos_part
    calc
      _ ≤ ∫ _ : Ω, C + |a| ∂μ := by
        refine integral_mono_ae hm (integrable_const _) ?_
        filter_upwards [hbdd] with ω hω
        have hvle := (abs_le.mp (hω (q N))).2
        change v N ω ≤ C at hvle
        exact max_le (by linarith [neg_abs_le a]) (add_nonneg hC (abs_nonneg _))
      _ = C + |a| := by simp
  have hreal : μ.real A ≤ (C + |a|) / ((b - a) * k) := by
    apply (le_div_iff₀ (mul_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hk))).mpr
    calc
      _ = (b - a) * ((k : ℝ) * μ.real A) := by ring
      _ ≤ (b - a) * ∫ ω, (upcrossingsBefore a b v N ω : ℝ) ∂μ :=
        mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hab.le)
      _ ≤ _ := (hv.mul_integral_upcrossingsBefore_le_integral_pos_part a b N).trans hupp
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ A)] using
    ENNReal.ofReal_le_ofReal hreal

private theorem ae_bounded_crossings {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℚ≥0 → Ω → ℝ} {ℱ : Filtration ℚ≥0 mΩ}
    (hf : Submartingale f ℱ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∀ q, |f q ω| ≤ C) (a b : ℝ) (hab : a < b) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ t, ¬ Crosses univ (fun i => f i ω) a b k t := by
  classical
  have hdir (k : ℕ) :
      Directed (· ⊆ ·) (fun s : Finset ℚ≥0 => crossingEvent (↑s) f a b k) := by
    intro s t
    exact ⟨s ∪ t,
      fun _ ⟨r, hr⟩ => ⟨r, crosses_mono (fun _ hx => Finset.mem_union_left _ hx) le_rfl hr⟩,
      fun _ ⟨r, hr⟩ => ⟨r, crosses_mono (fun _ hx => Finset.mem_union_right _ hx) le_rfl hr⟩⟩
  have hbound (k : ℕ) (hk : 0 < k) :
      μ (crossingEvent univ f a b k) ≤ ENNReal.ofReal ((C + |a|) / ((b - a) * k)) := by
    rw [crossingEvent_univ, (hdir k).measure_iUnion]
    exact iSup_le (grid_estimate hf hC hbdd hab hk)
  let bad := ⋂ k : ℕ, crossingEvent univ f a b k
  have hbad : μ bad = 0 := by
    apply (measureReal_eq_zero_iff (μ := μ) (s := bad)).mp
    by_contra! hn
    have hp : 0 < μ.real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    have hden : 0 < μ.real bad * (b - a) := mul_pos hp (sub_pos.mpr hab)
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + |a|) / (μ.real bad * (b - a)))
    have hk' : 0 < k := by
      exact_mod_cast (div_nonneg (add_nonneg hC (abs_nonneg _)) hden.le).trans_lt hk
    have hle := (measure_mono (iInter_subset _ k : bad ⊆ crossingEvent univ f a b k)).trans
      (hbound k hk')
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hcontra := (le_div_iff₀ (mul_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hk'))).mp hreal
    have hstrict := (div_lt_iff₀ hden).mp hk
    change μ.real bad * ((b - a) * k) ≤ C + |a| at hcontra
    rw [← mul_assoc] at hcontra
    linarith [show (k : ℝ) * (μ.real bad * (b - a)) =
      μ.real bad * (b - a) * k by ring]
  have hae : ∀ᵐ ω ∂μ, ω ∉ bad := compl_mem_ae_iff.mpr hbad
  filter_upwards [hae] with ω hω
  simpa [bad, crossingEvent] using hω

/-- The countable crossing criterion used to choose a common event independently of the law. -/
def regularEvent {Ω : Type*} (f : ℚ≥0 → Ω → ℝ) (C : ℝ) : Set Ω :=
  {ω | ∀ q, |f q ω| ≤ C} ∩
    (⋂ a : ℚ, ⋂ b : ℚ, if a < b then (⋂ k : ℕ, crossingEvent univ f a b k)ᶜ else univ)

theorem measurableSet_regularEvent {Ω : Type*} [MeasurableSpace Ω] {f : ℚ≥0 → Ω → ℝ}
    (hf : ∀ q, Measurable (f q)) (C : ℝ) : MeasurableSet (regularEvent f C) := by
  apply MeasurableSet.inter
  · rw [show {ω | ∀ q, |f q ω| ≤ C} = ⋂ q : ℚ≥0, {ω | |f q ω| ≤ C} by ext ω; simp]
    exact MeasurableSet.iInter fun q =>
      measurableSet_le (continuous_abs.measurable.comp (hf q)) measurable_const
  · refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    split
    · exact (MeasurableSet.iInter (crossingEvent_measurable hf univ a b)).compl
    · exact MeasurableSet.univ

theorem ae_regularEvent_of_submartingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℚ≥0 → Ω → ℝ} {ℱ : Filtration ℚ≥0 mΩ}
    (hf : Submartingale f ℱ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∀ q, |f q ω| ≤ C) :
    ∀ᵐ ω ∂μ, ω ∈ regularEvent f C := by
  have h : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      ∃ k : ℕ, ∀ t, ¬ Crosses univ (fun q => f q ω) a b k t := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : a < b
    · simpa only [hab, true_implies] using
        ae_bounded_crossings hf hC hbdd a b (by exact_mod_cast hab)
    · exact Eventually.of_forall fun _ h => (hab h).elim
  filter_upwards [hbdd, h] with ω hw ho
  refine ⟨hw, mem_iInter.mpr fun a => mem_iInter.mpr fun b => ?_⟩
  by_cases hab : a < b
  · simpa [hab, crossingEvent] using ho a b hab
  · simp [hab]

theorem limits_of_mem_regularEvent {Ω : Type*} {f : ℚ≥0 → Ω → ℝ} {C : ℝ}
    {ω : Ω} (hω : ω ∈ regularEvent f C) :
    (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto (fun q => f q ω) (right t) (𝓝 L)) ∧
      (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto (fun q => f q ω) (left t) (𝓝 L)) := by
  apply limits_of_finite_crossings hω.1
  intro a b hab
  have := mem_iInter.mp (mem_iInter.mp hω.2 a) b
  simpa [hab, crossingEvent] using this

/-- A single measurable conull event carries both strict one-sided limits at every time. The
uniform bound may hold almost surely, simultaneously on the countable time set. -/
theorem exists_event_of_submartingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℚ≥0 → Ω → ℝ} {ℱ : Filtration ℚ≥0 mΩ}
    (hf : Submartingale f ℱ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∀ q, |f q ω| ≤ C) :
    ∃ A : Set Ω, MeasurableSet A ∧ (∀ᵐ ω ∂μ, ω ∈ A) ∧
      ∀ ω ∈ A, (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto (fun q => f q ω) (right t) (𝓝 L)) ∧
        (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto (fun q => f q ω) (left t) (𝓝 L)) :=
  ⟨regularEvent f C,
    measurableSet_regularEvent (fun q => (hf.stronglyAdapted q).measurable.mono (ℱ.le q) le_rfl) C,
    ae_regularEvent_of_submartingale hf hC hbdd, fun _ => limits_of_mem_regularEvent⟩

section Kernels

variable {Z : Type*} [MeasurableSpace Z]

/-- Natural history of the rational coordinate process, including the coordinate at time zero. -/
def pastFiltration : Filtration ℚ≥0 (inferInstance : MeasurableSpace (ℚ≥0 → Z)) where
  seq t := ⨆ s : {s : ℚ≥0 // s ≤ t},
    MeasurableSpace.comap (fun w : ℚ≥0 → Z => w s.val) inferInstance
  mono' := by
    intro s t hst
    exact iSup_le fun q => le_iSup_of_le ⟨q.val, q.property.trans hst⟩ le_rfl
  le' t := iSup_le fun q => measurable_iff_comap_le.mp (measurable_pi_apply q.val)

/-- The raw Markov identity on sets, with the same past as the rational skeleton contract. -/
def RawMarkov (K : ℚ≥0 → Kernel Z Z) (μ : Measure (ℚ≥0 → Z)) : Prop :=
  ∀ t s (A : Set (ℚ≥0 → Z)), MeasurableSet[pastFiltration t] A →
    ∀ B : Set Z, MeasurableSet B →
      μ (A ∩ ((fun w : ℚ≥0 → Z => w (t + s)) ⁻¹' B)) =
        ∫⁻ w in A, K s (w t) B ∂μ

open ClosedForm ClosedForm.TestAlgebra

private theorem setIntegral_of_rawMarkov {K : ℚ≥0 → Kernel Z Z}
    [∀ q, IsFiniteKernel (K q)] {μ : Measure (ℚ≥0 → Z)}
    (hM : RawMarkov K μ) {g : Z → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgB : ∃ C : ℝ, ∀ z, |g z| ≤ C) (t s : ℚ≥0)
    {A : Set (ℚ≥0 → Z)} (hA : MeasurableSet[pastFiltration t] A) :
    ∫ w in A, g (w (t + s)) ∂μ = ∫ w in A, act (K s) g (w t) ∂μ := by
  have hL : Measurable (fun w : ℚ≥0 → Z => K s (w t)) :=
    (K s).measurable.comp (measurable_pi_apply t)
  have hEq : (μ.restrict A).map (fun w => w (t + s)) =
      (μ.restrict A).bind (fun w => K s (w t)) := by
    ext B hB
    rw [Measure.map_apply (measurable_pi_apply (t + s)) hB,
      Measure.bind_apply hB hL.aemeasurable,
      Measure.restrict_apply ((measurable_pi_apply (t + s)) hB), inter_comm]
    exact hM t s A hA B hB
  have hgn : ∀ z, 0 ≤ act (K s) g z :=
    fun _ => integral_nonneg hg0
  rw [integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict A)
      (f := fun w : ℚ≥0 → Z => g (w (t + s))) (Eventually.of_forall fun w => hg0 (w (t + s)))
      (hg.comp (measurable_pi_apply (t + s))).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict A)
      (f := fun w : ℚ≥0 → Z => act (K s) g (w t)) (Eventually.of_forall fun w => hgn (w t))
      ((measurable_act (K s) hg).comp (measurable_pi_apply t)).aestronglyMeasurable]
  congr 1
  rw [← lintegral_map hg.ennreal_ofReal (measurable_pi_apply (t + s)), hEq,
    Measure.lintegral_bind hL.aemeasurable hg.ennreal_ofReal.aemeasurable]
  obtain ⟨C, hC⟩ := hgB
  refine lintegral_congr fun w => ?_
  exact (ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hC z)) (Eventually.of_forall hg0)).symm

/-- A nonnegative bounded test with the rational discounted excessive inequality yields a
bounded supermartingale under a rational Markov law supported on paths in the good set. -/
theorem discounted_supermartingale {K : ℚ≥0 → Kernel Z Z} [∀ q, IsFiniteKernel (K q)]
    {μ : Measure (ℚ≥0 → Z)} [IsProbabilityMeasure μ] (hM : RawMarkov K μ)
    {Y : Set Z} (hY : ∀ᵐ w ∂μ, ∀ q, w q ∈ Y) {g : Z → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) {C : ℝ} (hgC : ∀ z, |g z| ≤ C)
    (hdiscount : ∀ q : ℚ≥0, 0 < q → ∀ z ∈ Y, Real.exp (-(q : ℝ)) * act (K q) g z ≤ g z) :
    Supermartingale (fun (q : ℚ≥0) w => Real.exp (-(q : ℝ)) * g (w q)) pastFiltration μ := by
  let u (q : ℚ≥0) (w : ℚ≥0 → Z) := Real.exp (-(q : ℝ)) * g (w q)
  have hu (q : ℚ≥0) : StronglyMeasurable[pastFiltration q] (u q) :=
    (measurable_const.mul (hg.comp (measurable_iff_comap_le.mpr
      (le_iSup_of_le ⟨q, le_rfl⟩ le_rfl)))).stronglyMeasurable
  have huC (q : ℚ≥0) (w : ℚ≥0 → Z) : |u q w| ≤ C := by
    rw [show u q w = Real.exp (-(q : ℝ)) * g (w q) from rfl, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    have he : Real.exp (-(q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg q))
    linarith [mul_le_mul_of_nonneg_right he (abs_nonneg (g (w q))), hgC (w q)]
  have hint (q : ℚ≥0) : Integrable (u q) μ := Integrable.of_bound
    ((hu q).mono (pastFiltration.le q)).aestronglyMeasurable C
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using huC q w)
  have hneg : Submartingale (-u) pastFiltration μ := by
    refine submartingale_of_setIntegral_le (fun q => (hu q).neg) (fun q => (hint q).neg) ?_
    intro t r htr A hA
    change (∫ w in A, -(u t w) ∂μ) ≤ ∫ w in A, -(u r w) ∂μ
    simp only [integral_neg, neg_le_neg_iff]
    rcases htr.eq_or_lt with rfl | hlt
    · exact le_rfl
    let s := r - t
    have hs : t + s = r := add_tsub_cancel_of_le htr
    have hs0 : 0 < s := tsub_pos_of_lt hlt
    have hset := setIntegral_of_rawMarkov hM hg hg0 ⟨C, hgC⟩ t s hA
    rw [hs] at hset
    change (∫ w in A, Real.exp (-(r : ℝ)) * g (w r) ∂μ) ≤
      ∫ w in A, Real.exp (-(t : ℝ)) * g (w t) ∂μ
    rw [integral_const_mul, integral_const_mul, hset, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ?_ (hint t).integrableOn ?_
    · have hrow (w : ℚ≥0 → Z) :
          |act (K s) g (w t)| ≤ (K s).bound.toReal * C := by
        rw [← Real.norm_eq_abs, act]
        calc
          _ ≤ C * ((K s) (w t)).real univ := norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hgC z)
          _ ≤ C * (K s).bound.toReal := mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (K s).bound_lt_top.ne ((K s).measure_le_bound (w t) univ))
            (le_trans (abs_nonneg _) (hgC (w t)))
          _ = _ := mul_comm _ _
      refine (Integrable.of_bound
        (((measurable_act (K s) hg).comp (measurable_pi_apply t)).aestronglyMeasurable)
          ((K s).bound.toReal * C) (Eventually.of_forall fun w => ?_)).const_mul _ |>.integrableOn
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hrow w
    · filter_upwards [ae_restrict_le hY] with w hw
      have he : Real.exp (-(r : ℝ)) = Real.exp (-(t : ℝ)) * Real.exp (-(s : ℝ)) := by
        rw [← Real.exp_add, ← hs, NNRat.cast_add, neg_add]
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdiscount s hs0 (w t) (hw t)) (Real.exp_nonneg _)
  simpa using hneg.neg

/-- The one-sided limits needed of a real test on a rational path. -/
def HasLimits (u : ℚ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto u (right t) (𝓝 L)) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto u (left t) (𝓝 L))

private theorem HasLimits.sub {u v : ℚ≥0 → ℝ} (hu : HasLimits u) (hv : HasLimits v) :
    HasLimits (fun q => u q - v q) := by
  constructor
  · intro t
    obtain ⟨U, hU⟩ := hu.1 t
    obtain ⟨V, hV⟩ := hv.1 t
    exact ⟨U - V, hU.sub hV⟩
  · intro t ht
    obtain ⟨U, hU⟩ := hu.2 t ht
    obtain ⟨V, hV⟩ := hv.2 t ht
    exact ⟨U - V, hU.sub hV⟩

private theorem HasLimits.undiscount {u : ℚ≥0 → ℝ}
    (hu : HasLimits (fun q => Real.exp (-(q : ℝ)) * u q)) : HasLimits u := by
  have remove (p : Filter ℚ≥0) (t : ℝ≥0)
      (hp : Tendsto (fun q : ℚ≥0 => (q : ℝ≥0)) p (𝓝 t))
      (h : ∃ L : ℝ, Tendsto (fun q : ℚ≥0 => Real.exp (-(q : ℝ)) * u q) p (𝓝 L)) :
      ∃ L : ℝ, Tendsto u p (𝓝 L) := by
    obtain ⟨L, hL⟩ := h
    refine ⟨Real.exp (t : ℝ) * L, ?_⟩
    have he : Tendsto (fun q : ℚ≥0 => Real.exp (q : ℝ)) p (𝓝 (Real.exp (t : ℝ))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (NNReal.continuous_coe.continuousAt.tendsto.comp hp)
    convert he.mul hL using 1
    ext q
    simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact ⟨fun t => remove _ t (tendsto_comap.mono_right nhdsWithin_le_nhds) (hu.1 t),
    fun t ht => remove _ t (tendsto_comap.mono_right nhdsWithin_le_nhds) (hu.2 t ht)⟩

variable [TopologicalSpace Z] {D : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} (reg : KernelRegularity.Data G J N)



theorem discounted_resolvent_supermartingale {μ : Measure (ℚ≥0 → Z)} [IsProbabilityMeasure μ]
    (hM : RawMarkov (fun q => J.p (q : ℝ≥0)) μ)
    (hY : ∀ᵐ w ∂μ, ∀ q, w q ∈ reg.safe) {b : Z → ℝ}
    (hb : b ∈ reg.H) (hb0 : ∀ z, 0 ≤ b z) :
    Supermartingale (fun (q : ℚ≥0) w => Real.exp (-(q : ℝ)) * R G J b (w q))
      pastFiltration μ := by
  obtain ⟨hB, v, hv⟩ := reg.energy b hb
  obtain ⟨⟨C, hC⟩, _⟩ := reg.energy (R G J b) (reg.alg.2.2.2.2.2 b hb)
  apply discounted_supermartingale hM hY (measurable_act _ hv.1)
    (fun _ => integral_nonneg hb0) hC
  intro q hq z hz
  let p : PositiveRat := ⟨q.val, NNRat.coe_pos.mpr hq⟩
  exact reg.discountOn p b hb hb0 z (reg.safeSub hz)

/-- A common measurable set works simultaneously for all starts in the given safe set and
all tests in the countable algebra, for the original and discounted rate-one resolvent traces. -/
theorem exists_resolvent_event (laws : Z → Measure (ℚ≥0 → Z))
    (hprob : ∀ x ∈ reg.safe, IsProbabilityMeasure (laws x))
    (hM : ∀ x ∈ reg.safe, RawMarkov (fun q => J.p (q : ℝ≥0)) (laws x))
    (hY : ∀ x ∈ reg.safe, ∀ᵐ w ∂laws x, ∀ q, w q ∈ reg.safe) :
    ∃ A : Set (ℚ≥0 → Z), MeasurableSet A ∧ (∀ x ∈ reg.safe, ∀ᵐ w ∂laws x, w ∈ A) ∧
      ∀ w ∈ A, ∀ b ∈ reg.H,
        HasLimits (fun q => R G J b (w q)) ∧
          HasLimits (fun q => Real.exp (-(q : ℝ)) * R G J b (w q)) := by
  classical
  let Tests := {b : Z → ℝ // b ∈ reg.H ∧ ∀ z, 0 ≤ b z}
  have hTests : Countable Tests :=
    (reg.count.mono (show {b : Z → ℝ | b ∈ reg.H ∧ ∀ z, 0 ≤ b z} ⊆ reg.H from
      fun _ hb => hb.1)).to_subtype
  let C (b : Tests) : ℝ :=
    (reg.energy (R G J b.val) (reg.alg.2.2.2.2.2 b.val b.property.1)).1.choose
  have hC (b : Tests) (x : Z) : |R G J b.val x| ≤ C b :=
    (reg.energy (R G J b.val) (reg.alg.2.2.2.2.2 b.val b.property.1)).1.choose_spec x
  let v (b : Tests) (q : ℚ≥0) (w : ℚ≥0 → Z) :=
    -(Real.exp (-(q : ℝ)) * R G J b.val (w q))
  have hvC (b : Tests) (q : ℚ≥0) (w : ℚ≥0 → Z) : |v b q w| ≤ C b := by
    rw [show v b q w = - (Real.exp (-(q : ℝ)) * R G J b.val (w q)) from rfl,
      abs_neg, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ 1 * |R G J b.val (w q)| := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg q))) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hC b (w q)
  let A := ⋂ b : Tests, regularEvent (v b) (C b)
  refine ⟨A, ?_, ?_, ?_⟩
  · refine MeasurableSet.iInter fun b => measurableSet_regularEvent (fun q => ?_) _
    obtain ⟨_, u, hu⟩ := reg.energy b.val b.property.1
    exact (measurable_const.mul ((measurable_act (J.r (oneRate)) hu.1).comp
      (measurable_pi_apply q))).neg
  · intro x hx
    let := hprob x hx
    have hevents : ∀ᵐ w ∂laws x, ∀ b : Tests, w ∈ regularEvent (v b) (C b) := by
      refine ae_all_iff.mpr fun b => ?_
      have hV := (discounted_resolvent_supermartingale reg (hM x hx) (hY x hx)
        b.property.1 b.property.2).neg
      exact ae_regularEvent_of_submartingale hV ((abs_nonneg _).trans (hC b x))
        (Eventually.of_forall fun w q => hvC b q w)
    exact hevents.mono fun w hw => mem_iInter.mpr (hw : ∀ b : Tests, w ∈ _)
  · intro w hw
    have positive (b : Z → ℝ) (hb : b ∈ reg.H) (hb0 : ∀ z, 0 ≤ b z) :
        HasLimits (fun q => Real.exp (-(q : ℝ)) * R G J b (w q)) := by
      have h := limits_of_mem_regularEvent (mem_iInter.mp hw (⟨b, hb, hb0⟩ : Tests))
      constructor
      · intro t
        obtain ⟨L, hL⟩ := h.1 t
        exact ⟨-L, by simpa only [v, neg_neg] using hL.neg⟩
      · intro t ht
        obtain ⟨L, hL⟩ := h.2 t ht
        exact ⟨-L, by simpa only [v, neg_neg] using hL.neg⟩
    intro b hb
    obtain ⟨⟨B, hB⟩, _⟩ := reg.energy b hb
    obtain ⟨c, hBc⟩ := exists_rat_btwn (lt_add_one (max B 0))
    let d : Z → ℝ := fun _ => c
    have hd : d ∈ reg.H := by
      have h1 := reg.alg.1 1 reg.Bone
      convert reg.alg.2.2.2.1 c _ h1 using 1
      ext z
      simp [d]
    have hbd : b + d ∈ reg.H := (reg.alg.2.2.1 b hb d hd).1
    have hnonneg : ∀ z, 0 ≤ (b + d) z := by
      intro z
      have := (abs_le.mp (hB z)).1
      change 0 ≤ b z + (c : ℝ)
      linarith [le_max_left B 0]
    have hd0 : ∀ z, 0 ≤ d z := fun _ => (le_max_right B 0).trans hBc.1.le
    have hs := (positive (b + d) hbd hnonneg).sub (positive d hd hd0)
    have hsub (z : Z) : R G J (b + d) z - R G J d z = R G J b z := by
      have hint {a : Z → ℝ} (ha : a ∈ reg.H) : Integrable a (J.r oneRate z) := by
        obtain ⟨⟨M, hM⟩, u, hu⟩ := reg.energy a ha
        exact Integrable.of_bound hu.1.aestronglyMeasurable M
          (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)
      simp only [R, act, Pi.add_apply, integral_add (hint hb) (hint hd), add_sub_cancel_right]
    have e (q : ℚ≥0) : Real.exp (-(q : ℝ)) * R G J (b + d) (w q) -
        Real.exp (-(q : ℝ)) * R G J d (w q) =
        Real.exp (-(q : ℝ)) * R G J b (w q) := by
      rw [← mul_sub, hsub]
    have h : HasLimits (fun q => Real.exp (-(q : ℝ)) * R G J b (w q)) :=
      (funext e) ▸ hs
    exact ⟨h.undiscount, h⟩

end Kernels

end Ginibre.Dirichlet.RationalUpcrossings
