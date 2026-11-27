import Ginibre.Conf.Matching
import Ginibre.Conf.CompactCaps

































namespace Ginibre.ConfSpace.Campbell

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-! ## Multiplicities and occurrences -/

lemma singleton_count (ξ : Conf) (z : ℂ) : ∃ n : ℕ, ξ.toMeasure {z} = n :=
  ξ.count_nat _ (measurableSet_singleton z) Bornology.isBounded_singleton

/-- The multiplicity of `z` in `ξ` (the natural number `ξ({z})`). -/
def mult (ξ : Conf) (z : ℂ) : ℕ := Classical.choose (singleton_count ξ z)

lemma mult_cast (ξ : Conf) (z : ℂ) : (mult ξ z : ℝ≥0∞) = ξ.toMeasure {z} :=
  (Classical.choose_spec (singleton_count ξ z)).symm

/-- Occurrences of `ξ`: an atom of multiplicity `m` gives `m` distinct occurrences. -/
abbrev Occ (ξ : Conf) : Type := Σ z : ℂ, Fin (mult ξ z)

lemma countable_atoms (ξ : Conf) : {z : ℂ | 0 < ξ.toMeasure {z}}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (μ := ξ.toMeasure)
    (As := fun z : ℂ => ({z} : Set ℂ)) (fun _ => measurableSet_singleton _)
    (fun _ _ hab => Set.disjoint_singleton.2 hab)

lemma measure_compl_atoms (ξ : Conf) :
    ξ.toMeasure {z : ℂ | 0 < ξ.toMeasure {z}}ᶜ = 0 := by
  refine measure_mono_null ?_ Measure.measure_compl_support
  intro z hz hsupp
  have h1 := CompactCaps.one_le_singleton_of_mem_support ξ hsupp
  exact hz (lt_of_lt_of_le zero_lt_one h1)

/-- Pure atomicity: `ξ(s) = Σ_z 1_s(z) ξ({z})`. -/
lemma measure_eq_tsum (ξ : Conf) (s : Set ℂ) :
    ξ.toMeasure s = ∑' z, s.indicator (fun z => ξ.toMeasure {z}) z := by
  set A := {z : ℂ | 0 < ξ.toMeasure {z}} with hAdef
  have hA : A.Countable := countable_atoms ξ
  rw [← measure_inter_conull (s := s) (measure_compl_atoms ξ)]
  have hU : s ∩ A = ⋃ z ∈ s ∩ A, ({z} : Set ℂ) := (Set.biUnion_of_singleton _).symm
  rw [hU, measure_biUnion (hA.mono inter_subset_right)
    (fun a _ b _ hab => Set.disjoint_singleton.2 hab) (fun _ _ => measurableSet_singleton _),
    tsum_subtype (s ∩ A) (fun z => ξ.toMeasure {z})]
  congr 1
  funext z
  by_cases hz : z ∈ s
  · by_cases hzA : z ∈ A
    · simp [indicator_of_mem hz, indicator_of_mem (show z ∈ s ∩ A from ⟨hz, hzA⟩)]
    · have h0 : ξ.toMeasure {z} = 0 := by
        simpa [hAdef, pos_iff_ne_zero] using hzA
      simp [indicator_of_mem hz, h0]
  · simp [indicator_of_notMem hz, indicator_of_notMem (fun h : z ∈ s ∩ A => hz h.1)]

/-- `ξ = Σ_{u : Occ ξ} δ_{u.1}`. -/
theorem toMeasure_eq_sum (ξ : Conf) :
    ξ.toMeasure = Measure.sum (fun u : Occ ξ => Measure.dirac u.1) := by
  ext s hs
  rw [Measure.sum_apply _ hs, ENNReal.tsum_sigma', measure_eq_tsum ξ s]
  congr 1
  funext z
  simp only [Measure.dirac_apply' _ hs, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases hz : z ∈ s
  · simp [hz, mult_cast]
  · simp [hz]

/-- Integration against `ξ` is summation over occurrences. -/
theorem lintegral_eq_tsum_occ (ξ : Conf) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂ξ.toMeasure = ∑' u : Occ ξ, g u.1 := by
  conv_lhs => rw [toMeasure_eq_sum ξ]
  rw [lintegral_sum_measure]
  simp [lintegral_dirac]

/-! ## Ordered tuples of distinct occurrences and the erased remainder -/

/-- The marks of an injection of occurrences. -/
def tuple {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) : Fin k → ℂ := fun j => (ι j).1

/-- The remainder measure `Σ_{u ∉ range ι} δ_{u.1}`. -/
def restMeasure {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) : Measure ℂ :=
  Measure.sum (fun u : ↥(Set.range ι)ᶜ => Measure.dirac u.1.1)

theorem toMeasure_eq_rest_add {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) :
    ξ.toMeasure = restMeasure ξ ι + Ginibre.Finite.conf (tuple ξ ι) := by
  rw [toMeasure_eq_sum, ← Measure.sum_add_sum_compl (Set.range ι), add_comm, restMeasure]
  congr 1
  rw [Ginibre.Finite.conf, ← Measure.sum_fintype,
    ← Measure.sum_comp_equiv (Equiv.ofInjective ι ι.injective)]
  rfl

/-- The erased remainder `ξ − Σ_j δ_{(ι j).1}`, as the existing `eraseConf` (Conf/Matching). -/
def erase {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) : Conf :=
  eraseConf ξ (restMeasure ξ ι) (tuple ξ ι) (toMeasure_eq_rest_add ξ ι)

lemma erase_eq_eraseConf {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) :
    erase ξ ι = eraseConf ξ (restMeasure ξ ι) (tuple ξ ι) (toMeasure_eq_rest_add ξ ι) := rfl

lemma erase_toMeasure {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) :
    (erase ξ ι).toMeasure = restMeasure ξ ι := rfl

theorem erase_add_conf {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) :
    ξ.toMeasure = (erase ξ ι).toMeasure + Ginibre.Finite.conf (tuple ξ ι) :=
  toMeasure_eq_rest_add ξ ι

/-- Cancellation: a configuration is determined by `ξ` and the removed finite tuple. -/
lemma eq_of_add_conf {k : ℕ} {ξ η η' : Conf} (x : Fin k → ℂ)
    (h : ξ.toMeasure = η.toMeasure + Ginibre.Finite.conf x)
    (h' : ξ.toMeasure = η'.toMeasure + Ginibre.Finite.conf x) : η = η' := by
  refine Conf.ext (Measure.ext fun s hs => ?_)
  have hfin : Ginibre.Finite.conf x s ≠ ⊤ := by
    rw [conf_apply_eq_card x hs]; exact ENNReal.natCast_ne_top _
  have h2 := congrArg (fun μ : Measure ℂ => μ s) (h.symm.trans h')
  simp only [Measure.add_apply] at h2
  exact (ENNReal.add_left_inj hfin).1 h2

/-- Agreement: any remainder of `ξ` after removing the tuple of `ι` is `erase ξ ι`. -/
theorem erase_eq_of_add {k : ℕ} {ξ : Conf} (ι : Fin k ↪ Occ ξ) {η : Conf}
    (h : ξ.toMeasure = η.toMeasure + Ginibre.Finite.conf (tuple ξ ι)) : erase ξ ι = η :=
  eq_of_add_conf (tuple ξ ι) (erase_add_conf ξ ι) h

/-- Agreement with `eraseConf` (Conf/Matching) for any presentation of the remainder. -/
theorem eraseConf_eq_erase {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) (η : Measure ℂ)
    (h : ξ.toMeasure = η + Ginibre.Finite.conf (tuple ξ ι)) :
    eraseConf ξ η (tuple ξ ι) h = erase ξ ι :=
  (erase_eq_of_add ι h).symm

/-- Erased statistics (re-export of `stat_erase`). -/
theorem stat_erase' {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) (f : CompactlySupportedContinuousMap ℂ ℝ) :
    (erase ξ ι).stat f = ξ.stat f - ∑ j, f (tuple ξ ι j) :=
  stat_erase ξ _ _ _ f

/-! ## Erasing one occurrence: joint measurability -/

open Classical in
/-- Remove one occurrence of `z` if `z` is an atom (`CompactCaps.eraseOne`); otherwise `ξ`. -/
def eraseAt (ξ : Conf) (z : ℂ) : Conf :=
  if h : 1 ≤ ξ.toMeasure {z} then
    CompactCaps.eraseOne ξ z (CompactCaps.dirac_le_of_one_le_singleton ξ z h)
  else ξ

lemma eraseAt_of_atom (ξ : Conf) (z : ℂ) (h : 1 ≤ ξ.toMeasure {z}) :
    eraseAt ξ z = CompactCaps.eraseOne ξ z (CompactCaps.dirac_le_of_one_le_singleton ξ z h) := by
  rw [eraseAt, dif_pos h]

lemma eraseAt_add (ξ : Conf) (z : ℂ) (h : 1 ≤ ξ.toMeasure {z}) :
    ξ.toMeasure = (eraseAt ξ z).toMeasure + Measure.dirac z := by
  rw [eraseAt_of_atom ξ z h]
  exact (Measure.sub_add_cancel_of_le (CompactCaps.dirac_le_of_one_le_singleton ξ z h)).symm

open Classical in
lemma eraseAt_apply (ξ : Conf) (z : ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    (eraseAt ξ z).toMeasure s =
      if 1 ≤ ξ.toMeasure {z} then ξ.toMeasure s - s.indicator 1 z else ξ.toMeasure s := by
  by_cases h : 1 ≤ ξ.toMeasure {z}
  · rw [if_pos h, eraseAt_of_atom ξ z h, ← Measure.dirac_apply' z hs]
    exact Measure.sub_apply hs (CompactCaps.dirac_le_of_one_le_singleton ξ z h)
  · rw [if_neg h, eraseAt, dif_neg h]

/-- `{(z, ξ) | ξ(B(z, r)) > 0}` is measurable. -/
lemma measurableSet_pos_ball (r : ℝ) :
    MeasurableSet {p : ℂ × Conf | 0 < p.2.toMeasure (Metric.ball p.1 r)} := by
  set d := TopologicalSpace.denseSeq ℂ
  have hd := TopologicalSpace.denseRange_denseSeq ℂ
  have heq : {p : ℂ × Conf | 0 < p.2.toMeasure (Metric.ball p.1 r)} =
      ⋃ q : ℕ, ⋃ n : ℕ, ({p : ℂ × Conf | dist (d q) p.1 + 1 / ((n : ℝ) + 1) < r} ∩
        {p : ℂ × Conf | 0 < p.2.toMeasure (Metric.ball (d q) (1 / ((n : ℝ) + 1)))}) := by
    ext ⟨z, ξ⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hpos
      by_contra hne
      push Not at hne
      have hsub : Metric.ball z r ⊆ ⋃ q : ℕ, ⋃ n : ℕ,
          ⋃ (_ : dist (d q) z + 1 / ((n : ℝ) + 1) < r), Metric.ball (d q) (1 / ((n : ℝ) + 1)) := by
        intro w hw
        rw [Metric.mem_ball] at hw
        have hε : 0 < (r - dist w z) / 3 := by linarith
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨q, hq⟩ := hd.exists_dist_lt w hn0
        simp only [mem_iUnion]
        refine ⟨q, n, ?_, ?_⟩
        · have := dist_triangle (d q) w z
          rw [dist_comm] at hq
          linarith
        · rw [Metric.mem_ball]; exact hq
      have h0 : ξ.toMeasure (Metric.ball z r) = 0 :=
        measure_mono_null hsub (measure_iUnion_null fun q => measure_iUnion_null fun n =>
          measure_iUnion_null fun h => nonpos_iff_eq_zero.1 (hne q n h))
      exact hpos.ne' h0
    · rintro ⟨q, n, hdq, hpos⟩
      refine hpos.trans_le (measure_mono (Metric.ball_subset_ball' ?_))
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (((continuous_const.dist continuous_id).measurable.comp
      measurable_fst).add_const _) measurable_const
  · exact measurableSet_lt measurable_const
      ((measurable_count measurableSet_ball).comp measurable_snd)

/-- The atom set `{(z, ξ) | ξ({z}) ≥ 1}`. -/
def atomSet : Set (ℂ × Conf) := {p | 1 ≤ p.2.toMeasure {p.1}}

lemma atomSet_eq : atomSet =
    ⋂ n : ℕ, {p : ℂ × Conf | 0 < p.2.toMeasure (Metric.ball p.1 (1 / ((n : ℝ) + 1)))} := by
  ext ⟨z, ξ⟩
  simp only [atomSet, mem_setOf_eq, mem_iInter]
  constructor
  · intro h n
    exact lt_of_lt_of_le zero_lt_one (h.trans (measure_mono
      (singleton_subset_iff.2 (Metric.mem_ball_self (by positivity)))))
  · intro h
    refine CompactCaps.one_le_singleton_of_mem_support ξ ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).trans_le (measure_mono ((Metric.ball_subset_ball hn.le).trans hεU))

lemma measurableSet_atomSet : MeasurableSet atomSet := by
  rw [atomSet_eq]
  exact MeasurableSet.iInter fun n => measurableSet_pos_ball _

/-- **Joint measurability of single-occurrence erasure.** -/
theorem measurable_eraseAt : Measurable fun p : ℂ × Conf => eraseAt p.2 p.1 := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  classical
  have hfun : (fun p : ℂ × Conf => (eraseAt p.2 p.1).toMeasure s) =
      atomSet.piecewise (fun p => p.2.toMeasure s - s.indicator 1 p.1)
        (fun p => p.2.toMeasure s) := by
    funext p
    rw [eraseAt_apply _ _ hs]
    simp only [Set.piecewise, atomSet, mem_setOf_eq]
  rw [hfun]
  refine Measurable.piecewise measurableSet_atomSet ?_ ?_
  · exact ((measurable_count hs).comp measurable_snd).sub
      ((measurable_const.indicator hs).comp measurable_fst)
  · exact (measurable_count hs).comp measurable_snd

/-! ## The configuration kernel is s-finite -/

/-- `ξ ↦ ξ` as a kernel from `Conf` to `ℂ`. -/
def confKernel : Kernel Conf ℂ := ⟨fun ξ => ξ.toMeasure, measurable_toMeasure⟩

@[simp] lemma confKernel_apply (ξ : Conf) : confKernel ξ = ξ.toMeasure := rfl

open Classical in
/-- Finite pieces: `ξ|_{ringPart n}` on `{ξ(ringPart n) = m}`. -/
def pieceKernel (n m : ℕ) : Kernel Conf ℂ :=
  Kernel.piecewise
    (s := (fun ξ : Conf => ξ.toMeasure (CompactCaps.ringPart n)) ⁻¹' {(m : ℝ≥0∞)})
    (measurable_count (CompactCaps.measurableSet_ringPart n) (measurableSet_singleton _))
    (confKernel.restrict (CompactCaps.measurableSet_ringPart n)) 0

instance (n m : ℕ) : IsFiniteKernel (pieceKernel n m) := by
  refine ⟨⟨m, ENNReal.natCast_lt_top m, fun ξ => ?_⟩⟩
  classical
  rw [pieceKernel, Kernel.piecewise_apply]
  split_ifs with h
  · rw [mem_preimage, mem_singleton_iff] at h
    rw [Kernel.restrict_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      confKernel_apply]
    exact le_of_eq h
  · simp

lemma confKernel_eq_sum : confKernel = Kernel.sum (fun p : ℕ × ℕ => pieceKernel p.1 p.2) := by
  classical
  ext ξ s hs
  rw [Kernel.sum_apply, Measure.sum_apply _ hs,
    ENNReal.tsum_prod (f := fun a b => pieceKernel a b ξ s)]
  have hring : ∀ n, ∑' m : ℕ, pieceKernel n m ξ s = ξ.toMeasure (s ∩ CompactCaps.ringPart n) := by
    intro n
    obtain ⟨m0, hm0⟩ := ξ.count_nat _ (CompactCaps.measurableSet_ringPart n)
      (Metric.isBounded_ball.subset (CompactCaps.ringPart_subset_capBall n))
    have : ∀ m : ℕ, pieceKernel n m ξ s =
        if m = m0 then ξ.toMeasure (s ∩ CompactCaps.ringPart n) else 0 := by
      intro m
      rw [pieceKernel, Kernel.piecewise_apply]
      by_cases hm : m = m0
      · subst hm
        rw [if_pos (show ξ ∈ (fun ξ : Conf => ξ.toMeasure (CompactCaps.ringPart n)) ⁻¹'
            {((m : ℕ) : ℝ≥0∞)} from hm0),
          if_pos rfl, Kernel.restrict_apply, Measure.restrict_apply hs, confKernel_apply]
      · have hne : ξ ∉ (fun ξ : Conf => ξ.toMeasure (CompactCaps.ringPart n)) ⁻¹'
            {((m : ℕ) : ℝ≥0∞)} := by
          intro h
          rw [mem_preimage, mem_singleton_iff] at h
          exact hm (by exact_mod_cast (h.symm.trans hm0))
        rw [if_neg hne, if_neg hm]
        simp
    simp_rw [this]
    exact tsum_ite_eq m0 _
  simp_rw [hring]
  rw [confKernel_apply, ← measure_iUnion]
  · congr 1
    rw [← inter_iUnion, CompactCaps.iUnion_ringPart, inter_univ]
  · exact fun i j hij => (CompactCaps.pairwise_disjoint_ringPart hij).mono
      inter_subset_right inter_subset_right
  · exact fun n => hs.inter (CompactCaps.measurableSet_ringPart n)

instance : IsSFiniteKernel confKernel := by
  rw [confKernel_eq_sum]
  infer_instance

instance (ξ : Conf) : SFinite ξ.toMeasure := inferInstance

/-! ## The ordered Campbell kernels -/

/-- One step: prepend an occurrence `z` of the current remainder and erase it. -/
def stepMap (k : ℕ) (q : ((Fin k → ℂ) × Conf) × ℂ) : (Fin (k + 1) → ℂ) × Conf :=
  (Fin.cons q.2 q.1.1, eraseAt q.1.2 q.2)

lemma measurable_stepMap (k : ℕ) : Measurable (stepMap k) := by
  refine Measurable.prodMk ?_ (measurable_eraseAt.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [Fin.cons_zero] using measurable_snd
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

/-- The step kernel `(x, η) ↦ ∫ δ_{(z :: x, η − δ_z)} dη(z)`. -/
def stepKernel (k : ℕ) : Kernel ((Fin k → ℂ) × Conf) ((Fin (k + 1) → ℂ) × Conf) :=
  ((Kernel.deterministic id measurable_id) ×ₖ (confKernel.comap Prod.snd measurable_snd)).map
    (stepMap k)

instance (k : ℕ) : IsSFiniteKernel (stepKernel k) := by
  unfold stepKernel; infer_instance

lemma lintegral_stepKernel (k : ℕ) (p : (Fin k → ℂ) × Conf)
    {F : (Fin (k + 1) → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂stepKernel k p = ∫⁻ z, F (Fin.cons z p.1, eraseAt p.2 z) ∂p.2.toMeasure := by
  rw [stepKernel, Kernel.lintegral_map _ (measurable_stepMap k) _ hF,
    Kernel.lintegral_prod _ _ _ (g := fun c => F (stepMap k c)) (hF.comp (measurable_stepMap k)),
    Kernel.lintegral_deterministic, Kernel.lintegral_comap]
  rfl

/-- The ordered `k`-th Campbell kernel `ξ ↦ Σ_ι δ_{(tuple ξ ι, erase ξ ι)}`. -/
def campbellKernel : (k : ℕ) → Kernel Conf ((Fin k → ℂ) × Conf)
  | 0 => Kernel.deterministic (fun ξ => ((Fin.elim0 : Fin 0 → ℂ), ξ))
      (measurable_const.prodMk measurable_id)
  | k + 1 => stepKernel k ∘ₖ campbellKernel k

instance (k : ℕ) : IsSFiniteKernel (campbellKernel k) := by
  induction k with
  | zero => unfold campbellKernel; infer_instance
  | succ k ih => unfold campbellKernel; infer_instance

/-! ## The occurrence-sum identity -/

lemma tuple_embeddingFinSucc_symm {k : ℕ} (ξ : Conf) (e : Fin k ↪ Occ ξ)
    (i : {i // i ∉ Set.range e}) :
    tuple ξ ((Equiv.embeddingFinSucc k (Occ ξ)).symm ⟨e, i⟩) = Fin.cons i.1.1 (tuple ξ e) := by
  funext j
  simp only [tuple, Equiv.coe_embeddingFinSucc_symm]
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simp [tuple]

lemma one_le_erase_singleton {k : ℕ} (ξ : Conf) (e : Fin k ↪ Occ ξ) (i : ↥(Set.range e)ᶜ) :
    1 ≤ (erase ξ e).toMeasure {i.1.1} := by
  rw [erase_toMeasure, restMeasure]
  have h := Measure.le_sum (fun u : ↥(Set.range e)ᶜ => Measure.dirac u.1.1) i {i.1.1}
  simpa using h

lemma erase_embeddingFinSucc_symm {k : ℕ} (ξ : Conf) (e : Fin k ↪ Occ ξ)
    (i : ↥(Set.range e)ᶜ) :
    erase ξ ((Equiv.embeddingFinSucc k (Occ ξ)).symm ⟨e, i⟩) = eraseAt (erase ξ e) i.1.1 := by
  refine erase_eq_of_add _ ?_
  rw [tuple_embeddingFinSucc_symm]
  have h1 := erase_add_conf ξ e
  have h2 := eraseAt_add (erase ξ e) i.1.1 (one_le_erase_singleton ξ e i)
  have h3 : Ginibre.Finite.conf (Fin.cons i.1.1 (tuple ξ e) : Fin (k + 1) → ℂ) =
      Measure.dirac i.1.1 + Ginibre.Finite.conf (tuple ξ e) := by
    simp [Ginibre.Finite.conf, Fin.sum_univ_succ]
  rw [h3, ← add_assoc, ← h2, ← h1]

/-- **Occurrence-sum identity** for the Campbell kernel, for every `ξ` and measurable `F ≥ 0`. -/
theorem lintegral_campbellKernel (k : ℕ) (ξ : Conf) {F : (Fin k → ℂ) × Conf → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F y ∂campbellKernel k ξ = ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι, erase ξ ι) := by
  induction k with
  | zero =>
    rw [campbellKernel, Kernel.lintegral_deterministic]
    rw [tsum_eq_single default (fun b hb => absurd (Subsingleton.elim b default) hb)]
    congr 1
    refine Prod.ext (funext fun j => j.elim0) ?_
    refine (erase_eq_of_add _ ?_).symm
    simp [Ginibre.Finite.conf]
  | succ k ih =>
    rw [campbellKernel, Kernel.lintegral_comp _ _ _ hF,
      ih (Measurable.lintegral_kernel hF)]
    rw [← (Equiv.embeddingFinSucc k (Occ ξ)).symm.tsum_eq, ENNReal.tsum_sigma']
    congr 1
    funext e
    rw [lintegral_stepKernel k _ hF, erase_toMeasure, restMeasure, lintegral_sum_measure]
    simp only [lintegral_dirac]
    congr 1
    funext i
    rw [tuple_embeddingFinSucc_symm, erase_embeddingFinSucc_symm]

/-! ## The ordered Campbell measure -/

/-- **The ordered (reduced, unnormalised) `k`-th Campbell measure of `P`.** -/
def Gamma (P : Measure Conf) (k : ℕ) : Measure ((Fin k → ℂ) × Conf) :=
  P.bind (campbellKernel k)

theorem lintegral_Gamma_kernel (P : Measure Conf) (k : ℕ) {F : (Fin k → ℂ) × Conf → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F y ∂Gamma P k = ∫⁻ ξ, ∫⁻ y, F y ∂campbellKernel k ξ ∂P :=
  Measure.lintegral_bind (campbellKernel k).measurable.aemeasurable hF.aemeasurable

/-- **Measurability of the integrand**: `ξ ↦ Σ_ι F (tuple ξ ι, erase ξ ι)`. -/
theorem measurable_occSum (k : ℕ) {F : (Fin k → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ξ : Conf => ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι, erase ξ ι) := by
  have h : (fun ξ : Conf => ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι, erase ξ ι)) =
      fun ξ => ∫⁻ y, F y ∂campbellKernel k ξ :=
    funext fun ξ => (lintegral_campbellKernel k ξ hF).symm
  rw [h]
  exact hF.lintegral_kernel

/-- **Defining identity of `Γ P k`** (spec §2 `lintegral_Gamma`). -/
theorem lintegral_Gamma (P : Measure Conf) (k : ℕ) (F : (Fin k → ℂ) × Conf → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ y, F y ∂Gamma P k = ∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι, erase ξ ι) ∂P := by
  rw [lintegral_Gamma_kernel P k hF]
  simp_rw [lintegral_campbellKernel k _ hF]

/-! ## Bounded-window masses -/

/-- All `k` marks in `D`. -/
def marksIn (k : ℕ) (D : Set ℂ) : Set ((Fin k → ℂ) × Conf) := {y | ∀ j, y.1 j ∈ D}

lemma measurableSet_marksIn (k : ℕ) {D : Set ℂ} (hD : MeasurableSet D) :
    MeasurableSet (marksIn k D) := by
  have : marksIn k D = ⋂ j : Fin k, (fun y : (Fin k → ℂ) × Conf => y.1 j) ⁻¹' D := by
    ext y; simp [marksIn]
  rw [this]
  exact MeasurableSet.iInter fun j => hD.preimage ((measurable_pi_apply j).comp measurable_fst)

lemma erase_apply_of_marksIn {k : ℕ} (ξ : Conf) (ι : Fin k ↪ Occ ξ) {D : Set ℂ}
    (hD : MeasurableSet D) (h : ∀ j, tuple ξ ι j ∈ D) :
    (erase ξ ι).toMeasure D = ξ.toMeasure D - k := by
  classical
  have h1 := congrArg (fun μ : Measure ℂ => μ D) (erase_add_conf ξ ι)
  simp only [Measure.add_apply, conf_apply_eq_card _ hD] at h1
  have hcard : (Finset.univ.filter fun j => tuple ξ ι j ∈ D).card = k := by
    rw [Finset.filter_true_of_mem (fun j _ => h j), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at h1
  exact ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top _) h1.symm

/-- The kernel mass of `marksIn k D` is the falling product `Π_{j<k} (ξ(D) − j)`. -/
theorem campbellKernel_marksIn (k : ℕ) (ξ : Conf) {D : Set ℂ} (hD : MeasurableSet D) :
    campbellKernel k ξ (marksIn k D) = ∏ j : Fin k, (ξ.toMeasure D - (j : ℕ)) := by
  induction k generalizing ξ with
  | zero =>
    rw [campbellKernel, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurableSet_marksIn 0 hD)]
    simp [marksIn]
  | succ k ih =>
    rw [campbellKernel, Kernel.comp_apply' _ _ _ (measurableSet_marksIn (k + 1) hD)]
    have hstep : ∀ p : (Fin k → ℂ) × Conf, stepKernel k p (marksIn (k + 1) D) =
        (marksIn k D).indicator (fun p => p.2.toMeasure D) p := by
      intro p
      rw [← lintegral_indicator_one (measurableSet_marksIn (k + 1) hD),
        lintegral_stepKernel k p (F := (marksIn (k + 1) D).indicator 1)
          (measurable_one.indicator (measurableSet_marksIn (k + 1) hD))]
      by_cases hp : p ∈ marksIn k D
      · rw [indicator_of_mem hp, ← lintegral_indicator_one hD]
        congr 1
        funext z
        by_cases hz : z ∈ D
        · have hm : ((Fin.cons z p.1 : Fin (k + 1) → ℂ), eraseAt p.2 z) ∈ marksIn (k + 1) D := by
            intro j
            refine Fin.cases ?_ (fun l => ?_) j
            · simpa using hz
            · simpa using hp l
          rw [indicator_of_mem hz, indicator_of_mem hm]
          rfl
        · have hm : ((Fin.cons z p.1 : Fin (k + 1) → ℂ), eraseAt p.2 z) ∉ marksIn (k + 1) D :=
            fun hmem => hz (by simpa using hmem 0)
          rw [indicator_of_notMem hz, indicator_of_notMem hm]
      · rw [indicator_of_notMem hp]
        have h0 : ∀ z, (marksIn (k + 1) D).indicator 1 ((Fin.cons z p.1 : Fin (k + 1) → ℂ),
            eraseAt p.2 z) = (0 : ℝ≥0∞) := fun z =>
          indicator_of_notMem (fun hmem => hp (fun l => by simpa using hmem l.succ)) _
        simp [h0]
    simp_rw [hstep]
    rw [lintegral_campbellKernel k ξ (F := (marksIn k D).indicator (fun p => p.2.toMeasure D))
      (((measurable_count hD).comp measurable_snd).indicator (measurableSet_marksIn k hD))]
    have hterm : ∀ e : Fin k ↪ Occ ξ,
        (marksIn k D).indicator (fun p : (Fin k → ℂ) × Conf => p.2.toMeasure D)
          (tuple ξ e, erase ξ e) =
        (ξ.toMeasure D - k) * (marksIn k D).indicator 1 (tuple ξ e, erase ξ e) := by
      intro e
      by_cases he : (tuple ξ e, erase ξ e) ∈ marksIn k D
      · rw [indicator_of_mem he, indicator_of_mem he, Pi.one_apply, mul_one]
        exact erase_apply_of_marksIn ξ e hD he
      · simp [indicator_of_notMem he]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ← lintegral_campbellKernel k ξ (F := (marksIn k D).indicator 1)
      (measurable_one.indicator (measurableSet_marksIn k hD)),
      lintegral_indicator_one (measurableSet_marksIn k hD), ih, Fin.prod_univ_castSucc, mul_comm]
    simp

/-- **Window mass of `Γ P k`**: `Γ P k {all marks in D} = ∫ Π_{j<k} (ξ(D) − j) dP`. -/
theorem Gamma_marksIn (P : Measure Conf) (k : ℕ) {D : Set ℂ} (hD : MeasurableSet D) :
    Gamma P k (marksIn k D) = ∫⁻ ξ, ∏ j : Fin k, (ξ.toMeasure D - (j : ℕ)) ∂P := by
  rw [Gamma, Measure.bind_apply (measurableSet_marksIn k hD)
    (campbellKernel k).measurable.aemeasurable]
  simp_rw [campbellKernel_marksIn k _ hD]

/-- The same, as the total mass of the restriction. -/
theorem Gamma_window (P : Measure Conf) (k : ℕ) {D : Set ℂ} (hD : MeasurableSet D) :
    ((Gamma P k).restrict {y | ∀ j, y.1 j ∈ D}) univ =
      ∫⁻ ξ, ∏ j : Fin k, (ξ.toMeasure D - (j : ℕ)) ∂P := by
  rw [Measure.restrict_apply_univ]
  exact Gamma_marksIn P k hD

/-- **Bounded-window mass identity (spec §2, `β κ a r`)**: the mass of `Γ P 3` restricted to all
three marks in `D = ball a r` is `∫ ξ(D)(ξ(D) − 1)(ξ(D) − 2) dP` (truncated subtraction in `ℝ≥0∞`,
i.e. the third falling factorial, zero below three). -/
theorem Gamma_window_three (P : Measure Conf) (a : ℂ) (r : ℝ) :
    ((Gamma P 3).restrict {y | ∀ j, y.1 j ∈ Metric.ball a r}) univ =
      ∫⁻ ξ, ξ.toMeasure (Metric.ball a r) * (ξ.toMeasure (Metric.ball a r) - 1) *
        (ξ.toMeasure (Metric.ball a r) - 2) ∂P := by
  rw [Gamma_window P 3 measurableSet_ball]
  congr 1
  funext ξ
  simp [Fin.prod_univ_three]

/-- Finiteness of the restricted measure from a finite falling-factorial moment. -/
theorem isFiniteMeasure_Gamma_window (P : Measure Conf) (k : ℕ) {D : Set ℂ}
    (hD : MeasurableSet D) (h : ∫⁻ ξ, ∏ j : Fin k, (ξ.toMeasure D - (j : ℕ)) ∂P < ⊤) :
    IsFiniteMeasure ((Gamma P k).restrict {y | ∀ j, y.1 j ∈ D}) :=
  ⟨by rw [Gamma_window P k hD]; exact h⟩

end

end Ginibre.ConfSpace.Campbell
