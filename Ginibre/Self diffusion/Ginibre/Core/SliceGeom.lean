import Ginibre.Core.Defs
import Ginibre.Finite.Edge
import Ginibre.Rotation.SliceExtend
import Ginibre.Rotation.B5Strict















namespace Ginibre.Core.SliceGeom

open MeasureTheory Set Filter Topology Ginibre.Finite Ginibre.Rotation Ginibre.Rotation.SliceExtend
open Ginibre.ConfSpace GinibrePalm
open scoped ENNReal ContDiff

noncomputable section

/-! ## The null set `J^c` -/

lemma volume_diag_null (n : ℕ) {k k' : Fin n} (h : k ≠ k') :
    volume {ζ : Fin n → ℂ | ζ k = ζ k'} = 0 := by
  let S : Submodule ℝ (Fin n → ℂ) :=
    LinearMap.ker ((LinearMap.proj k : (Fin n → ℂ) →ₗ[ℝ] ℂ) - LinearMap.proj k')
  have hS : (S : Set (Fin n → ℂ)) = {ζ | ζ k = ζ k'} := by
    ext ζ
    simp [S, sub_eq_zero]
  rw [← hS]
  refine Measure.addHaar_submodule volume S ?_
  intro htop
  have : (Pi.single k (1 : ℂ) : Fin n → ℂ) ∈ S := by rw [htop]; trivial
  simp [S, h] at this

/-- The non-injective remainders form a `campbell3`-null set. -/
theorem campbell3_injective_compl (n : ℕ) :
    campbell3 n {q | ¬ Function.Injective q.2} = 0 := by
  have hB : volume {ζ : Fin n → ℂ | ¬ Function.Injective ζ} = 0 := by
    refine measure_mono_null (t := ⋃ k : Fin n, ⋃ k' : Fin n, ⋃ _ : k ≠ k',
      {ζ : Fin n → ℂ | ζ k = ζ k'}) ?_ ?_
    · intro ζ hζ
      simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hζ
      obtain ⟨k, k', h, hne⟩ := hζ
      simp only [mem_iUnion]
      exact ⟨k, k', hne, h⟩
    · refine (measure_iUnion_null fun k => (measure_iUnion_null fun k' =>
        (measure_iUnion_null fun hk => volume_diag_null n hk)))
  have hv : volume {q : P3 n | ¬ Function.Injective q.2} = 0 := by
    have : {q : P3 n | ¬ Function.Injective q.2} =
        (Set.univ : Set (Fin 3 → ℂ)) ×ˢ {ζ : Fin n → ℂ | ¬ Function.Injective ζ} := by
      ext q; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, hB, mul_zero]
  exact withDensity_absolutelyContinuous _ _ hv

/-! ## The open phase set and orbit geometry -/

/-- The open set `U` of moving positions: the exterior tuple `ζ` followed by the two moving
marks `y 1, y 2` is injective.  The tag `y 0` does not enter. -/
def slicePhaseSet {n : ℕ} (ζ : Fin n → ℂ) : Set (Fin 3 → ℂ) :=
  {y | Function.Injective (Fin.append ζ ![y 1, y 2])}

lemma continuous_appendMarks {n : ℕ} (ζ : Fin n → ℂ) :
    Continuous fun y : Fin 3 → ℂ => (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact continuous_const
  · simp only [Fin.append_right]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact continuous_apply 1
    · simp only [Fin.mk_one, Matrix.cons_val_one]; exact continuous_apply 2

theorem isOpen_slicePhaseSet {n : ℕ} (ζ : Fin n → ℂ) : IsOpen (slicePhaseSet ζ) :=
  (isOpen_injective (n + 2)).preimage (continuous_appendMarks ζ)

/-- **Orbit geometry.**  For a good labelled triple with injective remainder the whole exchange
orbit `{O_s p : s ∈ [0, α]}` lies in `U = slicePhaseSet q.2`. -/
theorem orbit_mem_slicePhaseSet {n : ℕ} {L δ M : ℝ} {a : ℂ} (hδ : 0 ≤ δ) {q : P3 n}
    (hq : q ∈ goodP0A n L δ M a) (hJ : Function.Injective q.2) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) alpha) : rot s q.1 ∈ slicePhaseSet q.2 := by
  have hp : ∀ j, ‖q.1 j - a‖ < 2 * L := hq.1.1.1
  have hL : 0 < L := by linarith [norm_nonneg (q.1 0 - a), hp 0]
  have hsep := hq.2 (Fin.castAddEmb n) (by
    intro j
    have : Fin.append q.1 q.2 ((Fin.castAddEmb n) j) = q.1 j := Fin.append_left _ _ j
    rw [this]; exact hp j) s hs
  have hι : Fin.append q.1 q.2 ∘ ⇑(Fin.castAddEmb n) = q.1 := by
    funext j; exact Fin.append_left _ _ j
  rw [hι] at hsep
  obtain ⟨h1, h2⟩ := hsep
  have h12 : rot s q.1 1 ≠ rot s q.1 2 := by
    intro h
    have := h1 1 2 (by decide)
    rw [h, sub_self, norm_zero] at this
    linarith
  have hne : ∀ (k : Fin n) (j : Fin 3), q.2 k ≠ rot s q.1 j := by
    intro k j hkj
    by_cases hk : ‖q.2 k - a‖ < 12 * L
    · have hm : Fin.natAdd 3 k ∉ Set.range ⇑(Fin.castAddEmb n) := by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp at this
        omega
      have h3 := h2 (Fin.natAdd 3 k) hm (by
        have : Fin.append q.1 q.2 (Fin.natAdd 3 k) = q.2 k := Fin.append_right _ _ k
        rw [this]; exact hk) j
      have : Fin.append q.1 q.2 (Fin.natAdd 3 k) = q.2 k := Fin.append_right _ _ k
      rw [this, hkj, sub_self, norm_zero] at h3
      linarith
    · have h4 := Ginibre.Rotation.B5Strict.rot_dist_lt_four L a q.1 hp s j
      rw [← hkj] at h4
      linarith [not_lt.1 hk]
  intro i j hij
  induction i using Fin.addCases with
  | left k =>
    induction j using Fin.addCases with
    | left k' =>
      simp only [Fin.append_left] at hij
      exact congrArg (Fin.castAdd 2) (hJ hij)
    | right u' =>
      exfalso
      simp only [Fin.append_left, Fin.append_right] at hij
      fin_cases u'
      · exact hne k 1 (by simpa using hij)
      · exact hne k 2 (by simpa using hij)
  | right u =>
    induction j using Fin.addCases with
    | left k' =>
      exfalso
      simp only [Fin.append_left, Fin.append_right] at hij
      fin_cases u
      · exact hne k' 1 (by simpa using hij.symm)
      · exact hne k' 2 (by simpa using hij.symm)
    | right u' =>
      simp only [Fin.append_right] at hij
      fin_cases u <;> fin_cases u'
      · rfl
      · exfalso; exact h12 (by simpa using hij)
      · exfalso; exact h12 (by simpa using hij.symm)
      · rfl

/-! ## The a.e. slice certificate -/

/-- The set `J` of labelled triples with injective remainder. -/
def InjRem (n : ℕ) : Set (P3 n) := {q | Function.Injective q.2}

/-- **`EdgeSliceCert`**: the body of `EdgeSlice` for a single labelled triple `q`
(all `s ∈ [0, α]` inside). -/
def EdgeSliceCert (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) (q : P3 n) : Prop :=
  ∃ Φ : (Fin 3 → ℂ) → ℝ, ContDiff ℝ 1 Φ ∧
    Φ q.1 = Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
    Φ (rot alpha q.1) = Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradSq Φ (rot s q.1)) ≤ G (markView (toConf n (Phi n s q)))

/-- **`EdgeSliceAE`**: the certificate holds `campbell3`-a.e. on the good event. -/
def EdgeSliceAE (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) : Prop :=
  ∀ᵐ q ∂(campbell3 n).restrict (goodP0A n L δ M a), EdgeSliceCert n L δ M a Flab G q

/-- The old (stronger) `EdgeSlice` implies the a.e. form. -/
theorem _root_.Ginibre.Finite.EdgeSlice.ae {n : ℕ} {L δ M : ℝ} {a : ℂ}
    {Flab : ℂ → Measure ℂ → ℝ} {G : ℂ × Measure ℂ → ℝ≥0∞}
    (hE : EdgeSlice n L δ M a Flab G) : EdgeSliceAE n L δ M a Flab G :=
  ae_restrict_of_forall_mem (measurableSet_goodP0A n L δ M a) fun q hq => hE q hq

/-- Per-triple chain-rule bound from a single certificate (`edgeSq_le` with `EdgeSliceCert`). -/
theorem edgeSq_le_cert {n : ℕ} {L δ M : ℝ} (hL : 0 < L) {a : ℂ} {Flab : ℂ → Measure ℂ → ℝ}
    {G : ℂ × Measure ℂ → ℝ≥0∞} {q : P3 n} (hq : q ∈ goodP0A n L δ M a)
    (hE : EdgeSliceCert n L δ M a Flab G q) :
    ENNReal.ofReal (edgeSq Flab q) ≤ ENNReal.ofReal (12 * alpha * L ^ 2) *
      ∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q))) := by
  obtain ⟨Φ, hΦ, h0, hα, hdom⟩ := hE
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

/-- `good_step` with the a.e. certificate (same inequality). -/
lemma good_step_ae {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (a : ℂ)
    {Flab : ℂ → Measure ℂ → ℝ} {G : ℂ × Measure ℂ → ℝ≥0∞}
    (hE : EdgeSliceAE n L δ M a Flab G) :
    ∫⁻ q in goodP0A n L δ M a, ENNReal.ofReal (edgeSq Flab q) ∂campbell3 n ≤
      ENNReal.ofReal (12 * alpha * L ^ 2) * ∫⁻ q in goodP0A n L δ M a,
        (∫⁻ s in Set.Icc (0 : ℝ) alpha, G (markView (toConf n (Phi n s q)))) ∂campbell3 n := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' (measurableSet_goodP0A n L δ M a) ?_
  have h := (ae_restrict_iff' (measurableSet_goodP0A n L δ M a)).1 hE
  filter_upwards [h] with q hq hqg using edgeSq_le_cert hL hqg (hq hqg)

/-- `lintegral_good_le` with the a.e. certificate. -/
theorem lintegral_good_le_ae {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ)
    {Flab : ℂ → Measure ℂ → ℝ} {G : ℂ × Measure ℂ → ℝ≥0∞} (hG : Measurable G)
    (hE : EdgeSliceAE n L δ M a Flab G) :
    ∫⁻ q in goodP0A n L δ M a, ENNReal.ofReal (edgeSq Flab q) ∂campbell3 n ≤
      ENNReal.ofReal (12 * alpha * L ^ 2) * (ENNReal.ofReal alpha * (ENNReal.ofReal (R0 L δ M) *
        ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n)) := by
  refine (good_step_ae hL a hE).trans ?_
  rw [swap_step L δ M a hG]
  gcongr
  calc ∫⁻ s in Set.Icc (0 : ℝ) alpha,
        (∫⁻ q in goodP0A n L δ M a, G (markView (toConf n (Phi n s q))) ∂campbell3 n)
      ≤ ∫⁻ _s in Set.Icc (0 : ℝ) alpha, ENNReal.ofReal (R0 L δ M) *
          ∫⁻ q in retSet n L M a, G (markView (toConf n q)) ∂campbell3 n :=
        lintegral_mono fun s => transport_step hL hδ a hG s
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- **`edge_fin_ae`**: `edge_fin` with `hE : EdgeSliceAE`; same conclusion, same `Cedge`. -/
theorem edge_fin_ae (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ)
    (Flab : ℂ → Measure ℂ → ℝ) (G : ℂ × Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hE : EdgeSliceAE n L δ M a Flab G)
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
  have hgood := lintegral_good_le_ae hL hδ a hG hE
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

/-! ## The `J`-restricted SliceExtend adapter -/

/-- `EdgeSliceLocal` (SliceExtend) restricted to good triples with injective remainder. -/
def EdgeSliceLocalJ (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) : Prop :=
  ∀ q ∈ goodP0A n L δ M a, Function.Injective q.2 →
    ∃ (U : Set (Fin 3 → ℂ)) (Φ₀ : (Fin 3 → ℂ) → ℝ),
      IsOpen U ∧ ContDiffOn ℝ 1 Φ₀ U ∧ (∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ U) ∧
      Φ₀ q.1 = Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
      Φ₀ (rot alpha q.1) =
        Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) alpha,
        ENNReal.ofReal (gradSq Φ₀ (rot s q.1)) ≤ G (markView (toConf n (Phi n s q)))

/-- Per-triple local slice ⇒ certificate (the proof of `edgeSlice_of_local`, one `q`). -/
theorem edgeSliceCert_of_local {n : ℕ} {L δ M : ℝ} {a : ℂ} {Flab : ℂ → Measure ℂ → ℝ}
    {G : ℂ × Measure ℂ → ℝ≥0∞} {q : P3 n}
    (h : ∃ (U : Set (Fin 3 → ℂ)) (Φ₀ : (Fin 3 → ℂ) → ℝ),
      IsOpen U ∧ ContDiffOn ℝ 1 Φ₀ U ∧ (∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ U) ∧
      Φ₀ q.1 = Flab (q.1 0) (conf q.2 + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
      Φ₀ (rot alpha q.1) =
        Flab (q.1 1) (conf q.2 + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) alpha,
        ENNReal.ofReal (gradSq Φ₀ (rot s q.1)) ≤ G (markView (toConf n (Phi n s q)))) :
    EdgeSliceCert n L δ M a Flab G q := by
  obtain ⟨U, Φ₀, hU, hΦ₀, horb, h0, h1, hG⟩ := h
  have hKU : (fun s : ℝ => rot s q.1) '' Icc 0 alpha ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩; exact horb s hs
  obtain ⟨Φ, hΦ, hE⟩ := exists_contDiff_eq_on (n := 1) hU hΦ₀ (isCompact_orbit q.1) hKU
  have hmem : ∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ (fun s : ℝ => rot s q.1) '' Icc 0 alpha :=
    fun s hs => ⟨s, hs, rfl⟩
  have hα : alpha ∈ Icc (0 : ℝ) alpha :=
    ⟨by unfold alpha; positivity, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) alpha := ⟨le_rfl, hα.1⟩
  refine ⟨Φ, hΦ, ?_, ?_, fun s hs => ?_⟩
  · have := (hE _ (hmem 0 hz)).1
    rw [rot_zero] at this
    rw [this, h0]
  · rw [(hE _ (hmem alpha hα)).1, h1]
  · have hd := (hE _ (hmem s hs)).2
    have : gradSq Φ (rot s q.1) = gradSq Φ₀ (rot s q.1) := by
      unfold gradSq; rw [hd]
    rw [this]; exact hG s hs

/-- **`edgeSliceAE_of_local`**: a local `C¹` slice on good triples with injective remainder gives
`EdgeSliceAE` (the exceptional set `J^c` is `campbell3`-null). -/
theorem edgeSliceAE_of_local (n : ℕ) (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) (h : EdgeSliceLocalJ n L δ M a Flab G) :
    EdgeSliceAE n L δ M a Flab G := by
  have hJ : ∀ᵐ q ∂campbell3 n, Function.Injective q.2 := by
    have := (measure_eq_zero_iff_ae_notMem).1 (campbell3_injective_compl n)
    filter_upwards [this] with q hq
    by_contra hc
    exact hq hc
  filter_upwards [ae_restrict_mem (μ := campbell3 n) (measurableSet_goodP0A n L δ M a),
    ae_restrict_of_ae hJ] with q hq hqJ
  exact edgeSliceCert_of_local (h q hq hqJ)

/-- Concrete form (the `edgeSlice_of_local_C1Moving` analogue): the laboratory slice
`liftF (sliceF Flab) (conf ζ)` is `C¹` on an open set containing the orbit, with gradient energy
dominated by `G`, on good triples with injective remainder. -/
theorem edgeSliceAE_of_local_C1Moving (n : ℕ) (L δ M : ℝ) (a : ℂ)
    (Flab : ℂ → Measure ℂ → ℝ) (G : ℂ × Measure ℂ → ℝ≥0∞)
    (hloc : ∀ q ∈ goodP0A n L δ M a, Function.Injective q.2 → ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧
      ContDiffOn ℝ 1 (liftF (sliceF Flab) (conf q.2)) U ∧
      ∀ s ∈ Icc (0 : ℝ) alpha, rot s q.1 ∈ U)
    (hdom : ∀ q ∈ goodP0A n L δ M a, Function.Injective q.2 → ∀ s ∈ Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradEnergy (sliceF Flab) (conf q.2) (rot s q.1)) ≤
        G (markView (toConf n (Phi n s q)))) :
    EdgeSliceAE n L δ M a Flab G := by
  refine edgeSliceAE_of_local n L δ M a Flab G fun q hq hqJ => ?_
  obtain ⟨U, hU, hC, horb⟩ := hloc q hq hqJ
  refine ⟨U, liftF (sliceF Flab) (conf q.2), hU, hC, horb, ?_, ?_, hdom q hq hqJ⟩
  · simp [liftF, sliceF]
  · rw [(endpoint_identity (sliceF Flab) (conf q.2) q.1).1]
    simp [sliceF]

/-! ## `C^∞` laboratory slice of a `DistSmooth` function on `U` -/

/-- The configuration `ofTuple (ζ ⧺ (u, v))` has measure `conf ζ + δ_u + δ_v`. -/
lemma ofTuple_append_toMeasure {n : ℕ} (ζ : Fin n → ℂ) (u v : ℂ) :
    (ofTuple (Fin.append ζ ![u, v] : Fin (n + 2) → ℂ)).toMeasure =
      conf ζ + Measure.dirac u + Measure.dirac v := by
  rw [ofTuple_toMeasure]
  simp only [conf, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_assoc]

/-- The laboratory slice of a Conf-level `g` along the moving marks: tag `y 0`, marks `y 1, y 2`,
exterior `ζ`, i.e. `⟪e, y 0⟫ + g (T_{-y 0} (ζ + δ_{y 1} + δ_{y 2}))`. -/
def labSlice {n : ℕ} (e : ℂ) (g : Conf → ℝ) (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) : ℝ :=
  inner ℝ e (y 0) + g (shift (-y 0) (ofTuple (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ)))

lemma contDiff_tupleAffine {n : ℕ} (ζ : Fin n → ℂ) :
    ContDiff ℝ ∞ fun y : Fin 3 → ℂ =>
      (fun i : Fin (n + 2) => (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ) i + -y 0) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact contDiff_const.add (contDiff_apply ℝ ℂ 0).neg
  · simp only [Fin.append_right]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (contDiff_apply ℝ ℂ 1).add (contDiff_apply ℝ ℂ 0).neg
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      exact (contDiff_apply ℝ ℂ 2).add (contDiff_apply ℝ ℂ 0).neg

/-- **Slice smoothness.** For `g` with `DistSmooth g`, the laboratory slice is `C^∞` on the open
set `U = slicePhaseSet ζ` (`DistSmooth ∘ affine` plus a linear term).  No locality is used. -/
theorem contDiffOn_labSlice {g : Conf → ℝ} (hg : DistSmooth g) (e : ℂ) {n : ℕ} (ζ : Fin n → ℂ) :
    ContDiffOn ℝ ∞ (labSlice e g ζ) (slicePhaseSet ζ) := by
  have hA := contDiff_tupleAffine ζ
  have hmaps : MapsTo (fun y : Fin 3 → ℂ =>
      (fun i : Fin (n + 2) => (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ) i + -y 0))
      (slicePhaseSet ζ) {x : Fin (n + 2) → ℂ | Function.Injective x} := by
    intro y hy i j hij
    exact hy (add_right_cancel hij)
  have h1 : ContDiffOn ℝ ∞ (fun y : Fin 3 → ℂ => g (ofTuple
      (fun i : Fin (n + 2) => (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ) i + -y 0)))
      (slicePhaseSet ζ) :=
    (hg (n + 2)).comp hA.contDiffOn hmaps
  have h2 : ContDiff ℝ ∞ fun y : Fin 3 → ℂ => (inner ℝ e (y 0) : ℝ) :=
    (innerSL ℝ e).contDiff.comp (contDiff_apply ℝ ℂ 0)
  refine h2.contDiffOn.add (h1.congr fun y _ => ?_)
  simp only [shift_ofTuple]

end

end Ginibre.Core.SliceGeom
