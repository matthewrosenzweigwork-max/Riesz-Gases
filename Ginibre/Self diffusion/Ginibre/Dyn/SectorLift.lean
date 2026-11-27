import Ginibre.Dyn.UnmarkedCore
import Mathlib.Probability.Kernel.Disintegration.StandardBorel























namespace Ginibre.Dyn.SectorLift

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Dyn.UnmarkedCore
open scoped ENNReal

noncomputable section

/-! ## Definitions -/

/-- The sector `A_{B,m} = {ξ : ξ(B) = m}`. -/
def sectorSet (B : Set ℂ) (m : ℕ) : Set Conf := {ξ | ξ.toMeasure B = m}

/-- The exterior `Ext_B ξ = ξ|_{Bᶜ}`. -/
def exterior (B : Set ℂ) (hB : MeasurableSet B) (ξ : Conf) : Conf :=
  CompactCaps.restrict ξ Bᶜ hB.compl

/-- The window event in Campbell coordinates (tuple first). -/
def windowSet (B : Set ℂ) (m : ℕ) : Set ((Fin m → ℂ) × Conf) :=
  {y | (∀ i, y.1 i ∈ B) ∧ y.2.toMeasure B = 0}

/-- The normalized ordered Campbell lift (spec M10.4, verbatim). -/
def windowJoint (P : Measure Conf) (B : Set ℂ) (m : ℕ) :
    Measure (Conf × (Fin m → ℂ)) :=
  ((m.factorial : ℝ≥0∞)⁻¹) •
    ((Gamma P m).restrict {y | (∀ i, y.1 i ∈ B) ∧ y.2.toMeasure B = 0}).map Prod.swap

/-- Reinsertion of the interior tuple into the exterior (spec M10.4, verbatim). -/
def reinsert {m : ℕ} (y : Conf × (Fin m → ℂ)) : Conf :=
  Dict.addConf y.1 (ofTuple y.2)

/-- The interior-only energy `E_B(P; f, g)` on `T_B = {(ξ, z) : z ∈ B}`. -/
def interiorEnergy (P : Measure Conf) (B : Set ℂ) (f g : Conf → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q in {q : Conf × ℂ | q.2 ∈ B},
    inner ℝ (particleGrad f q) (particleGrad g q) ∂particleMeasure P

/-! ## Measurability -/

theorem measurableSet_sectorSet {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet (sectorSet B m) :=
  measurable_count hB (measurableSet_singleton _)

theorem measurableSet_windowSet {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet (windowSet B m) := by
  have this : {y : (Fin m → ℂ) × Conf | ∀ i, y.1 i ∈ B} =
      ⋂ i : Fin m, (fun y : (Fin m → ℂ) × Conf => y.1 i) ⁻¹' B := by
    ext y; simp
  have h1 : MeasurableSet {y : (Fin m → ℂ) × Conf | ∀ i, y.1 i ∈ B} := by
    rw [this]
    exact MeasurableSet.iInter fun i => hB.preimage ((measurable_pi_apply i).comp measurable_fst)
  have h2 : MeasurableSet {y : (Fin m → ℂ) × Conf | y.2.toMeasure B = 0} :=
    (measurable_count hB).comp measurable_snd (measurableSet_singleton _)
  exact h1.inter h2

theorem measurable_exterior {B : Set ℂ} (hB : MeasurableSet B) : Measurable (exterior B hB) := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have : ∀ ξ : Conf, (exterior B hB ξ).toMeasure s = ξ.toMeasure (s ∩ Bᶜ) := fun ξ => by
    change ξ.toMeasure.restrict Bᶜ s = _
    rw [Measure.restrict_apply hs]
  simp only [this]
  exact measurable_count (hs.inter hB.compl)

theorem measurable_addConf : Measurable fun p : Conf × Conf => Dict.addConf p.1 p.2 := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Dict.addConf_toMeasure, Measure.add_apply]
  exact ((measurable_count hs).comp measurable_fst).add ((measurable_count hs).comp measurable_snd)

theorem measurable_reinsert (m : ℕ) : Measurable (reinsert (m := m)) :=
  measurable_addConf.comp (measurable_fst.prodMk ((measurable_ofTuple m).comp measurable_snd))

/-- The slot gradient of the lifted chart is `particleGrad` at the reinserted configuration. -/
theorem gradient_chart_slot_eq {m : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (ζ : Conf)
    (x : Fin m → ℂ) (i : Fin m) :
    gradient (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0 =
      particleGrad f (reinsert (ζ, x), x i) :=
  (hasGradientAt_chart_slot hf ζ x i).gradient

/-- The slot vector is jointly measurable in (exterior, tuple). -/
theorem measurable_slotGrad {m : ℕ} {f : Conf → ℝ} (hf : f ∈ unmarkedCore) (i : Fin m) :
    Measurable fun y : Conf × (Fin m → ℂ) =>
      gradient (fun h : ℂ => chart f y.1 (y.2 + Pi.single i h)) 0 := by
  simp_rw [gradient_chart_slot_eq hf]
  exact (particleGrad_measurable hf).comp
    ((measurable_reinsert m).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-! ## Pointwise combinatorics of the window -/

theorem reinsert_erase {m : ℕ} (ξ : Conf) (ι : Fin m ↪ Occ ξ) :
    reinsert (erase ξ ι, tuple ξ ι) = ξ := by
  apply Conf.ext
  change (erase ξ ι).toMeasure + (ofTuple (tuple ξ ι)).toMeasure = ξ.toMeasure
  rw [ofTuple_toMeasure, ← erase_add_conf]

theorem erase_apply_eq_zero_iff {m : ℕ} (ξ : Conf) (ι : Fin m ↪ Occ ξ) {B : Set ℂ}
    (hB : MeasurableSet B) :
    (erase ξ ι).toMeasure B = 0 ↔ ∀ u : Occ ξ, u ∉ Set.range ι → u.1 ∉ B := by
  rw [erase_toMeasure, restMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero]
  constructor
  · intro h u hu huB
    have := h ⟨u, hu⟩
    rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem huB] at this
    exact one_ne_zero this
  · intro h u
    rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem (h u.1 u.2)]

theorem mem_windowSet_iff {m : ℕ} (ξ : Conf) (ι : Fin m ↪ Occ ξ) {B : Set ℂ}
    (hB : MeasurableSet B) :
    (tuple ξ ι, erase ξ ι) ∈ windowSet B m ↔ Set.range ι = {u : Occ ξ | u.1 ∈ B} := by
  change ((∀ j, tuple ξ ι j ∈ B) ∧ (erase ξ ι).toMeasure B = 0) ↔ _
  rw [erase_apply_eq_zero_iff ξ ι hB]
  constructor
  · rintro ⟨h1, h2⟩
    ext u
    constructor
    · rintro ⟨j, rfl⟩
      exact h1 j
    · intro hu
      by_contra hn
      exact h2 u hn hu
  · intro h
    refine ⟨fun j => ?_, fun u hu huB => hu ?_⟩
    · have : ι j ∈ Set.range ι := ⟨j, rfl⟩
      rw [h] at this
      exact this
    · rw [h]; exact huB

theorem toMeasure_eq_of_mem_windowSet {m : ℕ} (ξ : Conf) (ι : Fin m ↪ Occ ξ) {B : Set ℂ}
    (hB : MeasurableSet B) (h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m) :
    ξ.toMeasure B = m := by
  classical
  have h1 := congrArg (fun μ : Measure ℂ => μ B) (erase_add_conf ξ ι)
  simp only [Measure.add_apply, conf_apply_eq_card _ hB] at h1
  rw [h1, h.2, zero_add, Finset.filter_true_of_mem (fun j _ => h.1 j), Finset.card_univ,
    Fintype.card_fin]

theorem erase_eq_exterior_of_mem_windowSet {m : ℕ} (ξ : Conf) (ι : Fin m ↪ Occ ξ) {B : Set ℂ}
    (hB : MeasurableSet B) (h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m) :
    erase ξ ι = exterior B hB ξ := by
  apply Conf.ext
  change (erase ξ ι).toMeasure = ξ.toMeasure.restrict Bᶜ
  have hc : Ginibre.Finite.conf (tuple ξ ι) Bᶜ = 0 := by
    classical
    rw [conf_apply_eq_card _ hB.compl]
    simp [h.1]
  rw [erase_add_conf ξ ι, Measure.restrict_add, Measure.restrict_eq_zero.2 hc, add_zero]
  exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (by
    show (erase ξ ι).toMeasure Bᶜᶜ = 0
    rw [compl_compl]; exact h.2))).symm

theorem tsum_indicator_one_eq_encard {α : Type*} (s : Set α) :
    ∑' a, s.indicator (1 : α → ℝ≥0∞) a = ((s.encard : ℕ∞) : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, ← tsum_subtype]
  rfl

theorem toMeasure_eq_encard (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B) :
    ξ.toMeasure B = (({u : Occ ξ | u.1 ∈ B}.encard : ℕ∞) : ℝ≥0∞) := by
  rw [← lintegral_indicator_one hB, lintegral_eq_tsum_occ, ← tsum_indicator_one_eq_encard]
  rfl

/-- Range-`O` injections `Fin m ↪ Occ ξ` are the bijections `Fin m ≃ O`. -/
def rangeEquiv {m : ℕ} {α : Type*} (O : Set α) :
    {ι : Fin m ↪ α // Set.range ι = O} ≃ (Fin m ≃ O) where
  toFun ι := (Equiv.ofInjective ι.1 ι.1.injective).trans (Equiv.subtypeEquivRight (fun u => by rw [ι.2]))
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    ext u
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hu
      exact ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
  left_inv ι := by
    apply Subtype.ext
    ext j
    simp
  right_inv e := by
    ext j
    rfl

/-- The number of window-compatible enumerations of a sector configuration is `m!`. -/
theorem tsum_windowSet_indicator {m : ℕ} (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B)
    (hξ : ξ.toMeasure B = m) :
    ∑' ι : Fin m ↪ Occ ξ, (windowSet B m).indicator 1 (tuple ξ ι, erase ξ ι) =
      (m.factorial : ℝ≥0∞) := by
  set O : Set (Occ ξ) := {u : Occ ξ | u.1 ∈ B} with hOdef
  have hcongr : ∀ ι : Fin m ↪ Occ ξ, (windowSet B m).indicator 1 (tuple ξ ι, erase ξ ι) =
      {ι : Fin m ↪ Occ ξ | Set.range ι = O}.indicator (1 : (Fin m ↪ Occ ξ) → ℝ≥0∞) ι := by
    intro ι
    have hiff : (tuple ξ ι, erase ξ ι) ∈ windowSet B m ↔
        ι ∈ {ι : Fin m ↪ Occ ξ | Set.range ι = O} := mem_windowSet_iff ξ ι hB
    by_cases h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
  simp_rw [hcongr]
  rw [tsum_indicator_one_eq_encard]
  have hO : O.encard = m := by
    have h := (toMeasure_eq_encard ξ hB).symm.trans hξ
    rw [← ENat.toENNReal_coe] at h
    exact ENat.toENNReal_inj.1 h
  have hfin : O.Finite := Set.finite_of_encard_eq_coe hO
  have : Fintype O := hfin.fintype
  have hcardF : Fintype.card O = m := by
    have h := Set.encard_eq_coe_toFinset_card O
    rw [hO, Set.toFinset_card] at h
    exact_mod_cast h.symm
  have e0 : Fin m ≃ O := (Fintype.equivFinOfCardEq hcardF).symm
  have hT : {ι : Fin m ↪ Occ ξ | Set.range ι = O}.encard = (m.factorial : ℕ∞) := by
    have hc : ENat.card ↑{ι : Fin m ↪ Occ ξ | Set.range ι = O} = ENat.card (Fin m ≃ O) :=
      ENat.card_congr (rangeEquiv O)
    rw [Set.encard, hc]
    classical
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_equiv e0, Fintype.card_fin]
  rw [hT]
  rfl

/-! ## The lift identities -/

theorem lintegral_windowJoint (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂windowJoint P B m = (m.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ ξ, ∑' ι : Fin m ↪ Occ ξ,
        (windowSet B m).indicator (fun y => F y.swap) (tuple ξ ι, erase ξ ι) ∂P := by
  have hS := measurableSet_windowSet hB m
  rw [windowJoint, lintegral_smul_measure, lintegral_map hF measurable_swap, smul_eq_mul]
  congr 1
  change ∫⁻ y in windowSet B m, F y.swap ∂Gamma P m = _
  rw [← lintegral_indicator hS,
    lintegral_Gamma P m ((windowSet B m).indicator (fun y => F y.swap))
      ((hF.comp measurable_swap).indicator hS)]

theorem lintegral_windowJoint_of_invariant (P : Measure Conf) {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F)
    {G : Conf → ℝ≥0∞}
    (hFG : ∀ ξ (ι : Fin m ↪ Occ ξ), (tuple ξ ι, erase ξ ι) ∈ windowSet B m →
      F (erase ξ ι, tuple ξ ι) = G ξ) :
    ∫⁻ y, F y ∂windowJoint P B m = ∫⁻ ξ in sectorSet B m, G ξ ∂P := by
  rw [lintegral_windowJoint P hB m hF, ← lintegral_indicator (measurableSet_sectorSet hB m),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast m.factorial_ne_zero))]
  refine lintegral_congr fun ξ => ?_
  have hsum : ∑' ι : Fin m ↪ Occ ξ,
      (windowSet B m).indicator (fun y => F y.swap) (tuple ξ ι, erase ξ ι) =
      (∑' ι : Fin m ↪ Occ ξ, (windowSet B m).indicator 1 (tuple ξ ι, erase ξ ι)) * G ξ := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun ι => ?_
    by_cases h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      exact hFG ξ ι h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [hsum]
  by_cases hξ : ξ ∈ sectorSet B m
  · rw [tsum_windowSet_indicator ξ hB hξ, Set.indicator_of_mem hξ,
      ENNReal.inv_mul_cancel_left (by exact_mod_cast m.factorial_ne_zero)
        (ENNReal.natCast_ne_top _)]
  · have h0 : ∀ ι : Fin m ↪ Occ ξ, (windowSet B m).indicator 1 (tuple ξ ι, erase ξ ι) =
        (0 : ℝ≥0∞) := fun ι =>
      Set.indicator_of_notMem (fun h => hξ (toMeasure_eq_of_mem_windowSet ξ ι hB h)) _
    simp [h0, Set.indicator_of_notMem hξ]

/-- `J.map reinsert = P|_{A_{B,m}}`. -/
theorem windowJoint_map_reinsert (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    (windowJoint P B m).map reinsert = P.restrict (sectorSet B m) := by
  ext s hs
  rw [Measure.map_apply (measurable_reinsert m) hs,
    ← lintegral_indicator_one (measurable_reinsert m hs), ← lintegral_indicator_one hs]
  rw [lintegral_windowJoint_of_invariant P hB m
    (measurable_one.indicator (measurable_reinsert m hs)) (G := s.indicator 1)]
  intro ξ ι _
  show s.indicator 1 (reinsert (erase ξ ι, tuple ξ ι)) = s.indicator 1 ξ
  rw [reinsert_erase]

/-- `J.fst = (P|_{A_{B,m}}).map Ext_B`. -/
theorem windowJoint_fst (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    (windowJoint P B m).fst = (P.restrict (sectorSet B m)).map (exterior B hB) := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.map_apply (measurable_exterior hB) hs,
    ← lintegral_indicator_one (measurable_fst hs),
    ← lintegral_indicator_one (measurable_exterior hB hs)]
  rw [lintegral_windowJoint_of_invariant P hB m
    (measurable_one.indicator (measurable_fst hs)) (G := (exterior B hB ⁻¹' s).indicator 1)]
  intro ξ ι h
  change s.indicator 1 (erase ξ ι) = s.indicator 1 (exterior B hB ξ)
  rw [erase_eq_exterior_of_mem_windowSet ξ ι hB h]

/-- `J(univ) = P(A_{B,m})`. -/
theorem windowJoint_univ (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    windowJoint P B m univ = P (sectorSet B m) := by
  have h := congrArg (fun ν : Measure Conf => ν univ) (windowJoint_map_reinsert P hB m)
  simpa [Measure.map_apply (measurable_reinsert m) MeasurableSet.univ] using h

/-- Disks (the spec windows) are measurable; other windows supply the `Fact` by hand. -/
instance fact_measurableSet_ball (R : ℝ) : Fact (MeasurableSet (Metric.ball (0 : ℂ) R)) :=
  ⟨measurableSet_ball⟩

instance isFiniteMeasure_windowJoint (P : Measure Conf) [IsFiniteMeasure P] (B : Set ℂ)
    [hB : Fact (MeasurableSet B)] (m : ℕ) : IsFiniteMeasure (windowJoint P B m) :=
  ⟨by rw [windowJoint_univ P hB.out m]; exact measure_lt_top _ _⟩

/-- The disintegration `λ ⊗ₘ κ = J` on the standard Borel spaces. -/
theorem windowJoint_disintegrate (P : Measure Conf) [IsFiniteMeasure P] (B : Set ℂ)
    [Fact (MeasurableSet B)] (m : ℕ) :
    (windowJoint P B m).fst ⊗ₘ (windowJoint P B m).condKernel = windowJoint P B m :=
  Measure.disintegrate _ _

/-! ### Supported versions (`P` carried by the sector) -/

theorem restrict_sectorSet_eq {P : Measure Conf} {B : Set ℂ} {m : ℕ}
    (hP : P (sectorSet B m)ᶜ = 0) : P.restrict (sectorSet B m) = P :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hP)

theorem windowJoint_map_reinsert_of_supported {P : Measure Conf} {B : Set ℂ}
    (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0) :
    (windowJoint P B m).map reinsert = P := by
  rw [windowJoint_map_reinsert P hB m, restrict_sectorSet_eq hP]

theorem windowJoint_fst_of_supported {P : Measure Conf} {B : Set ℂ}
    (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0) :
    (windowJoint P B m).fst = P.map (exterior B hB) := by
  rw [windowJoint_fst P hB m, restrict_sectorSet_eq hP]

theorem windowJoint_univ_of_supported {P : Measure Conf} {B : Set ℂ}
    (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0) :
    windowJoint P B m univ = P univ := by
  rw [windowJoint_univ P hB m, ← Measure.restrict_apply_univ, restrict_sectorSet_eq hP]

/-- `J`-almost every point is an exterior with no mass in `B` and a tuple in `B^m`. -/
theorem ae_windowJoint (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    ∀ᵐ y ∂windowJoint P B m, (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0 := by
  have hS := measurableSet_windowSet hB m
  refine Measure.ae_smul_measure ?_ _
  exact (ae_map_iff measurable_swap.aemeasurable
    (p := fun y : Conf × (Fin m → ℂ) => (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0)
    (measurable_swap hS)).2 (ae_restrict_mem hS)

/-! ## Lifted value and energy identities -/

/-- Nonnegative integrals lift through `λ ⊗ₘ κ` after reinsertion. -/
theorem lintegral_eq_lift {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [hB' : Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {G : Conf → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂P = ∫⁻ ζ, ∫⁻ x, G (reinsert (ζ, x))
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst := by
  have hB := hB'.out
  have h := Measure.lintegral_compProd (μ := (windowJoint P B m).fst)
    (κ := (windowJoint P B m).condKernel) (hG.comp (measurable_reinsert m))
  rw [windowJoint_disintegrate] at h
  conv_lhs => rw [← windowJoint_map_reinsert_of_supported hB hP]
  rw [lintegral_map hG (measurable_reinsert m)]
  exact h

/-- The value identity `‖f‖²_{2,P} = ∫∫ |χ_f(ζ, x)|² κ_ζ(dx) λ(dζ)`. -/
theorem lintegral_sq_eq_lift {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [hB' : Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {f : Conf → ℝ} (hf : Measurable f) :
    ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ∂P = ∫⁻ ζ, ∫⁻ x, ‖chart f ζ x‖ₑ ^ 2
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst :=
  lintegral_eq_lift hP (hf.enorm.pow_const 2)

/-- Bochner integrals lift through `λ ⊗ₘ κ`, with a `J`-a.e. change of integrand. -/
theorem integral_eq_lift_of_ae {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [hB' : Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {h : Conf → ℝ} (hh : Integrable h P) {k : Conf × (Fin m → ℂ) → ℝ}
    (hk : ∀ᵐ y ∂windowJoint P B m, h (reinsert y) = k y) :
    ∫ ξ, h ξ ∂P = ∫ ζ, ∫ x, k (ζ, x)
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst := by
  have hB := hB'.out
  have hmap := windowJoint_map_reinsert_of_supported hB hP
  have hh' : Integrable h ((windowJoint P B m).map reinsert) := by rwa [hmap]
  have hJ : Integrable (h ∘ reinsert) (windowJoint P B m) :=
    (integrable_map_measure hh'.aestronglyMeasurable
      (measurable_reinsert m).aemeasurable).1 hh'
  have hkJ : Integrable k (windowJoint P B m) := hJ.congr hk
  have h2 := Measure.integral_compProd (μ := (windowJoint P B m).fst)
    (κ := (windowJoint P B m).condKernel) (f := k) (by rwa [windowJoint_disintegrate])
  rw [windowJoint_disintegrate] at h2
  calc ∫ ξ, h ξ ∂P = ∫ ξ, h ξ ∂(windowJoint P B m).map reinsert := by rw [hmap]
    _ = ∫ y, h (reinsert y) ∂windowJoint P B m :=
      integral_map (measurable_reinsert m).aemeasurable hh'.aestronglyMeasurable
    _ = ∫ y, k y ∂windowJoint P B m := integral_congr_ae hk
    _ = _ := h2

theorem particleMeasure_mono {P Q : Measure Conf} [SFinite P] [SFinite Q] (h : P ≤ Q) :
    particleMeasure P ≤ particleMeasure Q := by
  rw [Measure.le_iff]
  intro s hs
  simp only [particleMeasure, Measure.compProd_apply hs]
  exact lintegral_mono' h le_rfl

theorem D0_mono {P Q : Measure Conf} [SFinite P] [SFinite Q] (h : P ≤ Q) {f : Conf → ℝ}
    (hf : f ∈ D0 Q) : f ∈ D0 P :=
  ⟨hf.1, hf.2.1.mono_measure h, hf.2.2.mono_measure (particleMeasure_mono h)⟩

private theorem restrict_reinsert_eq {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (ζ : Conf)
    (x : Fin m → ℂ) (hx : ∀ i, x i ∈ B) (hζ : ζ.toMeasure B = 0) :
    (Dict.addConf ζ (ofTuple x)).toMeasure.restrict B = (ofTuple x).toMeasure := by
  classical
  rw [Dict.addConf_toMeasure, Measure.restrict_add, Measure.restrict_eq_zero.2 hζ, zero_add]
  refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_)
  show (ofTuple x).toMeasure Bᶜ = 0
  rw [ofTuple_toMeasure, conf_apply_eq_card _ hB.compl]
  simp [hx]

/-- **Interior-only energy, lifted (F3).** -/
theorem interiorEnergy_eq_lift {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [hB' : Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0) (f g : D0Subtype P) :
    interiorEnergy P B f.1 g.1 = (1 / 2 : ℝ) * ∫ ζ, ∫ x, ∑ i : Fin m,
      inner ℝ (gradient (fun h : ℂ => chart f.1 ζ (x + Pi.single i h)) 0)
        (gradient (fun h : ℂ => chart g.1 ζ (x + Pi.single i h)) 0)
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst := by
  have hB := hB'.out
  have hT : MeasurableSet {q : Conf × ℂ | q.2 ∈ B} := measurable_snd hB
  have hFm : Measurable ({q : Conf × ℂ | q.2 ∈ B}.indicator
      fun q => inner ℝ (particleGrad f.1 q) (particleGrad g.1 q)) :=
    (measurable_particlePair f.2.1 g.2.1).indicator hT
  have hFi : Integrable ({q : Conf × ℂ | q.2 ∈ B}.indicator
      fun q => inner ℝ (particleGrad f.1 q) (particleGrad g.1 q)) (P ⊗ₘ confKernel) :=
    (integrable_particlePair f g).indicator hT
  have hint : Integrable (fun ξ => ∫ z, {q : Conf × ℂ | q.2 ∈ B}.indicator
      (fun q => inner ℝ (particleGrad f.1 q) (particleGrad g.1 q)) (ξ, z) ∂confKernel ξ) P := by
    have h1 := ((Measure.integrable_compProd_iff hFi.aestronglyMeasurable).1 hFi).2
    refine h1.mono' (StronglyMeasurable.integral_kernel_prod_right' (κ := confKernel)
      hFm.stronglyMeasurable).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    exact norm_integral_le_integral_norm _
  have hE : interiorEnergy P B f.1 g.1 = (1 / 2 : ℝ) * ∫ ξ, (∫ z, {q : Conf × ℂ | q.2 ∈ B}.indicator
      (fun q => inner ℝ (particleGrad f.1 q) (particleGrad g.1 q)) (ξ, z) ∂confKernel ξ) ∂P := by
    rw [interiorEnergy, ← integral_indicator hT]
    congr 1
    exact Measure.integral_compProd hFi
  rw [hE]
  congr 1
  have hk : ∀ᵐ y ∂windowJoint P B m, (∫ z, {q : Conf × ℂ | q.2 ∈ B}.indicator
      (fun q => inner ℝ (particleGrad f.1 q) (particleGrad g.1 q)) (reinsert y, z)
        ∂confKernel (reinsert y)) = ∑ i : Fin m,
      inner ℝ (gradient (fun h : ℂ => chart f.1 y.1 (y.2 + Pi.single i h)) 0)
        (gradient (fun h : ℂ => chart g.1 y.1 (y.2 + Pi.single i h)) 0) := by
    filter_upwards [ae_windowJoint P hB m] with y hy
    obtain ⟨ζ, x⟩ := y
    have hres := restrict_reinsert_eq hB ζ x hy.1 hy.2
    have hc := restricted_carré_eq_chart_sum f.2.1 g.2.1 ζ x B hres
    have hc' := mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) hc
    refine Eq.trans ?_ hc'
    rw [show reinsert (ζ, x) = Dict.addConf ζ (ofTuple x) from rfl, confKernel_apply,
      ← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem (show (Dict.addConf ζ (ofTuple x), z) ∈
        {q : Conf × ℂ | q.2 ∈ B} from hz), Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (show (Dict.addConf ζ (ofTuple x), z) ∉
        {q : Conf × ℂ | q.2 ∈ B} from hz), Set.indicator_of_notMem hz]
  exact integral_eq_lift_of_ae hP hint hk

/-- The same identity for inputs of the finite-energy core of a dominating measure, e.g. `P ≤ mu`. -/
theorem interiorEnergy_eq_lift_of_le {P Q : Measure Conf} [IsFiniteMeasure P] [SFinite Q]
    (hPQ : P ≤ Q) {B : Set ℂ} [Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {f g : Conf → ℝ} (hf : f ∈ D0 Q) (hg : g ∈ D0 Q) :
    interiorEnergy P B f g = (1 / 2 : ℝ) * ∫ ζ, ∫ x, ∑ i : Fin m,
      inner ℝ (gradient (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0)
        (gradient (fun h : ℂ => chart g ζ (x + Pi.single i h)) 0)
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst :=
  interiorEnergy_eq_lift hP ⟨f, D0_mono hPQ hf⟩ ⟨g, D0_mono hPQ hg⟩

/-- Spec form: `P ≤ mu`, `f, g ∈ D0 mu`. -/
theorem interiorEnergy_eq_lift_mu {P : Measure Conf} [IsFiniteMeasure P] (hPμ : P ≤ mu)
    {B : Set ℂ} [Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {f g : Conf → ℝ} (hf : f ∈ D0 mu) (hg : g ∈ D0 mu) :
    interiorEnergy P B f g = (1 / 2 : ℝ) * ∫ ζ, ∫ x, ∑ i : Fin m,
      inner ℝ (gradient (fun h : ℂ => chart f ζ (x + Pi.single i h)) 0)
        (gradient (fun h : ℂ => chart g ζ (x + Pi.single i h)) 0)
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst :=
  interiorEnergy_eq_lift_of_le hPμ hP hf hg

/-- The value identity in the spec form `P ≤ mu`, `f ∈ D0 mu`. -/
theorem lintegral_sq_eq_lift_mu {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [hB' : Fact (MeasurableSet B)] {m : ℕ} (hP : P (sectorSet B m)ᶜ = 0)
    {f : Conf → ℝ} (hf : f ∈ D0 mu) :
    ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ∂P = ∫⁻ ζ, ∫⁻ x, ‖chart f ζ x‖ₑ ^ 2
      ∂(windowJoint P B m).condKernel ζ ∂(windowJoint P B m).fst :=
  lintegral_sq_eq_lift hP hf.1.1

/-- N3: the zero-count sector is built uniformly and its interior energy vanishes. -/
theorem interiorEnergy_eq_zero_of_sector_zero {P : Measure Conf} [IsFiniteMeasure P] {B : Set ℂ}
    [Fact (MeasurableSet B)] (hP : P (sectorSet B 0)ᶜ = 0) (f g : D0Subtype P) :
    interiorEnergy P B f.1 g.1 = 0 := by
  rw [interiorEnergy_eq_lift hP f g]
  simp

end

end Ginibre.Dyn.SectorLift
