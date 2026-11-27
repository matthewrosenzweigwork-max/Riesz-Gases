import Ginibre.Limit.Invariance
import Ginibre.Limit.IsGin

/-! # Palm product formula for the infinite Ginibre law (B3, part 2)

First (reduced) Campbell measure of `ginInf`, seen from the marked point (translated by `-x`):
`Λ := (x, ξ) ↦ (x, T_{-x}(ξ - δ_x))` pushed forward from `Gamma ginInf 1`.
By translation invariance of `ginInf`, `Λ = (π⁻¹ volume) ⊗ ν`, where `ν` is the law of the
configuration seen from a typical point of the unit disk with that point removed.
-/

namespace GinibrePalm

open MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit GinibreLimit.Invariance
open scoped ENNReal NNReal

noncomputable section

/-- Translate a configuration by `a`. -/
def shift (a : ℂ) (ξ : Conf) : Conf := mapConf (IsometryEquiv.addRight a) ξ

lemma shift_toMeasure (a : ℂ) (ξ : Conf) :
    (shift a ξ).toMeasure = Measure.map (· + a) ξ.toMeasure := rfl

lemma shift_apply (a : ℂ) (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B) :
    (shift a ξ).toMeasure B = ξ.toMeasure ((· + a) ⁻¹' B) :=
  mapConf_apply (IsometryEquiv.addRight a) ξ hB

lemma shift_shift (a b : ℂ) (ξ : Conf) : shift b (shift a ξ) = shift (a + b) ξ := by
  refine Conf.ext ?_
  rw [shift_toMeasure, shift_toMeasure, shift_toMeasure,
    Measure.map_map (measurable_add_const b) (measurable_add_const a)]
  congr 1
  funext z
  simp [add_assoc]

lemma shift_zero (ξ : Conf) : shift 0 ξ = ξ := by
  refine Conf.ext ?_
  rw [shift_toMeasure]
  simp

theorem measurable_shift (a : ℂ) : Measurable (shift a) := measurable_mapConf _

theorem measurable_shiftPair : Measurable fun p : ℂ × Conf => shift p.1 p.2 := by
  apply measurable_iff_toMeasure.2
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h : (fun p : ℂ × Conf => (shift p.1 p.2).toMeasure B) =
      fun p => ∫⁻ z, B.indicator 1 (z + p.1) ∂p.2.toMeasure := by
    funext p
    rw [shift_apply _ _ hB, ← lintegral_indicator_one ((measurable_add_const _) hB)]
    rfl
  rw [h]
  exact Measurable.lintegral_kernel_prod_right
    (κ := Kernel.comap confKernel (Prod.snd : ℂ × Conf → Conf) measurable_snd)
    (f := fun (p : ℂ × Conf) (z : ℂ) => B.indicator (1 : ℂ → ℝ≥0∞) (z + p.1))
    ((measurable_one.indicator hB).comp (measurable_snd.add (measurable_fst.comp measurable_fst)))

/-! ## One-point Campbell formula by atoms -/

/-- One-occurrence embeddings are occurrences. -/
def embOneEquiv (ξ : Conf) : (Fin 1 ↪ Occ ξ) ≃ Occ ξ where
  toFun ι := ι 0
  invFun u := ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv ι := by
    apply Function.Embedding.ext
    intro j
    rw [Subsingleton.elim j 0]
    rfl
  right_inv _ := rfl

lemma one_le_of_occ (ξ : Conf) (u : Occ ξ) : 1 ≤ ξ.toMeasure {u.1} := by
  have h : 0 < mult ξ u.1 := Fin.pos u.2
  rw [← mult_cast]
  exact_mod_cast h

lemma erase_one (ξ : Conf) (ι : Fin 1 ↪ Occ ξ) : erase ξ ι = eraseAt ξ (ι 0).1 := by
  refine erase_eq_of_add ι ?_
  have hc : Ginibre.Finite.conf (tuple ξ ι) = Measure.dirac (ι 0).1 := by
    simp [Ginibre.Finite.conf, tuple]
  rw [hc]
  exact eraseAt_add ξ _ (one_le_of_occ ξ (ι 0))

theorem lintegral_Gamma_one (P : Measure Conf) {F : (Fin 1 → ℂ) × Conf → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F y ∂Gamma P 1 = ∫⁻ ξ, ∫⁻ z, F (fun _ => z, eraseAt ξ z) ∂ξ.toMeasure ∂P := by
  rw [lintegral_Gamma P 1 F hF]
  refine lintegral_congr fun ξ => ?_
  rw [lintegral_eq_tsum_occ, ← (embOneEquiv ξ).tsum_eq]
  refine tsum_congr fun ι => ?_
  have ht : tuple ξ ι = fun _ => (ι 0).1 := by
    funext j
    simp [tuple, Subsingleton.elim j 0]
  rw [ht, erase_one]
  rfl

/-! ## Erasing commutes with translation -/

lemma shift_eraseAt (a z : ℂ) (ξ : Conf) :
    shift a (eraseAt ξ z) = eraseAt (shift a ξ) (z + a) := by
  refine Conf.ext (Measure.ext fun s hs => ?_)
  have hs' : MeasurableSet ((· + a) ⁻¹' s) := measurable_add_const a hs
  have h1 : (shift a ξ).toMeasure {z + a} = ξ.toMeasure {z} := by
    rw [shift_apply _ _ (measurableSet_singleton _)]
    congr 1
    ext w
    simp
  have h2 : (s.indicator (1 : ℂ → ℝ≥0∞)) (z + a) = (((· + a) ⁻¹' s).indicator 1) z := by
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    rfl
  rw [shift_toMeasure, Measure.map_apply (measurable_add_const a) hs]
  change (eraseAt ξ z).toMeasure ((· + a) ⁻¹' s) = _
  rw [eraseAt_apply _ _ hs', eraseAt_apply _ _ hs, h1, shift_apply _ _ hs, h2]

/-! ## The first Campbell measure seen from the marked point -/

/-- The recentring map `(x, ξ) ↦ (x, T_{-x} ξ)`. -/
def recentre (p : ℂ × Conf) : ℂ × Conf := (p.1, shift (-p.1) p.2)

theorem measurable_recentre : Measurable recentre :=
  measurable_fst.prodMk (measurable_shiftPair.comp (measurable_fst.neg.prodMk measurable_snd))

/-- Reduced first Campbell measure of `ginInf`, recentred at the marked point:
the image of `Gamma ginInf 1` under `(x, ζ) ↦ (x, T_{-x} ζ)`. -/
def palmCampbell : Measure (ℂ × Conf) :=
  (Gamma (ginInf : Measure Conf) 1).map fun y => recentre (y.1 0, y.2)

lemma measurable_marked : Measurable fun y : (Fin 1 → ℂ) × Conf => recentre (y.1 0, y.2) :=
  measurable_recentre.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)

/-- The Campbell integrand of one atom. -/
def atomTerm (F : ℂ × Conf → ℝ≥0∞) (p : ℂ × Conf) : ℝ≥0∞ :=
  F (recentre (p.1, eraseAt p.2 p.1))

lemma measurable_atomTerm {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    Measurable (atomTerm F) := by
  refine hF.comp (measurable_recentre.comp (measurable_fst.prodMk ?_))
  exact measurable_eraseAt.comp (measurable_fst.prodMk measurable_snd) |>.comp measurable_id

theorem lintegral_palmCampbell {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂palmCampbell =
      ∫⁻ ξ, ∫⁻ z, F (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) := by
  rw [palmCampbell, lintegral_map hF measurable_marked]
  exact lintegral_Gamma_one _ (hF.comp measurable_marked)

lemma measurable_atomIntegral {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ξ : Conf => ∫⁻ z, F (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure :=
  Measurable.lintegral_kernel_prod_right (κ := confKernel)
    (f := fun (ξ : Conf) (z : ℂ) => F (z, shift (-z) (eraseAt ξ z)))
    ((measurable_atomTerm hF).comp measurable_swap)

lemma map_ginInf_shift (a : ℂ) :
    (ginInf : Measure Conf).map (shift a) = (ginInf : Measure Conf) := by
  have h := congrArg (fun P : ProbabilityMeasure Conf => (P : Measure Conf)) (map_ginInf_translate a)
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact h

/-- Translation of the marked point leaves the recentred Campbell measure invariant. -/
theorem lintegral_palmCampbell_add (a : ℂ) {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1 + a, p.2) ∂palmCampbell = ∫⁻ p, F p ∂palmCampbell := by
  have hFa : Measurable fun p : ℂ × Conf => F (p.1 + a, p.2) :=
    hF.comp ((measurable_fst.add_const a).prodMk measurable_snd)
  rw [lintegral_palmCampbell hF, lintegral_palmCampbell hFa]
  conv_rhs => rw [← map_ginInf_shift a, lintegral_map (measurable_atomIntegral hF) (measurable_shift a)]
  refine lintegral_congr fun ξ => ?_
  have hm : Measurable fun w : ℂ => F (w, shift (-w) (eraseAt (shift a ξ) w)) :=
    (measurable_atomTerm hF).comp (measurable_id.prodMk measurable_const)
  rw [shift_toMeasure, lintegral_map hm (measurable_add_const a)]
  refine lintegral_congr fun z => ?_
  rw [← shift_eraseAt, shift_shift]
  congr 2
  ring_nf

/-! ## Marginal and fibrewise Haar measures -/

/-- First marginal of the recentred Campbell measure on bounded windows. -/
theorem palmCampbell_prod_univ {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    palmCampbell (B ×ˢ univ) = ENNReal.ofReal Real.pi⁻¹ * volume B := by
  rw [← lintegral_indicator_one (hB.prod MeasurableSet.univ),
    lintegral_palmCampbell (measurable_one.indicator (hB.prod MeasurableSet.univ))]
  rw [← lintegral_count_ginInf hB hb]
  refine lintegral_congr fun ξ => ?_
  rw [← lintegral_indicator_one hB]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ B <;> simp [Set.indicator, hz]

/-- Fibre measure over a Borel set `A` of configurations: `B ↦ Λ(B × A)`. -/
def fibre (A : Set Conf) : Measure ℂ :=
  (palmCampbell.restrict (univ ×ˢ A)).map Prod.fst

lemma fibre_apply {A : Set Conf} {B : Set ℂ} (hB : MeasurableSet B) :
    fibre A B = palmCampbell (B ×ˢ A) := by
  rw [fibre, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB)]
  congr 1
  ext p
  simp

theorem palmCampbell_add_prod (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) {A : Set Conf}
    (hA : MeasurableSet A) :
    palmCampbell (((fun x => a + x) ⁻¹' B) ×ˢ A) = palmCampbell (B ×ˢ A) := by
  have hF : Measurable ((B ×ˢ A).indicator (1 : ℂ × Conf → ℝ≥0∞)) :=
    measurable_one.indicator (hB.prod hA)
  have h := lintegral_palmCampbell_add a hF
  rw [← lintegral_indicator_one (hB.prod hA)]
  rw [← lintegral_indicator_one (((measurable_const_add a) hB).prod hA)]
  convert h using 2
  funext p
  by_cases hp : p.1 ∈ (fun x => a + x) ⁻¹' B <;> by_cases hq : p.2 ∈ A <;>
    simp_all [Set.indicator, add_comm a p.1]

theorem isAddLeftInvariant_fibre {A : Set Conf} (hA : MeasurableSet A) :
    Measure.IsAddLeftInvariant (fibre A) := by
  constructor
  intro a
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (measurable_const_add a) hB, fibre_apply ((measurable_const_add a) hB),
    fibre_apply hB, palmCampbell_add_prod a hB hA]

theorem isFiniteMeasureOnCompacts_fibre (A : Set Conf) :
    IsFiniteMeasureOnCompacts (fibre A) := by
  refine ⟨fun K hK => ?_⟩
  rw [fibre_apply hK.measurableSet]
  calc palmCampbell (K ×ˢ A) ≤ palmCampbell (K ×ˢ univ) := measure_mono (prod_mono le_rfl (subset_univ _))
    _ = _ := palmCampbell_prod_univ hK.measurableSet hK.isBounded
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Every fibre of the recentred Campbell measure is a multiple of Lebesgue measure. -/
theorem fibre_eq_smul {A : Set Conf} (hA : MeasurableSet A) :
    ∃ c : ℝ≥0, fibre A = c • (volume : Measure ℂ) := by
  have := isAddLeftInvariant_fibre hA
  have := isFiniteMeasureOnCompacts_fibre A
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (fibre A) volume⟩

/-- The reduced Palm law `ν`: the law of the configuration seen from a typical point of the unit
disk, with that point removed (normalisation `ρ · |disk| = 1`). -/
def palmLaw : Measure Conf :=
  (palmCampbell.restrict (Metric.ball (0 : ℂ) 1 ×ˢ univ)).map Prod.snd

lemma palmLaw_apply {A : Set Conf} (hA : MeasurableSet A) :
    palmLaw A = palmCampbell (Metric.ball (0 : ℂ) 1 ×ˢ A) := by
  rw [palmLaw, Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_snd hA)]
  congr 1
  ext p
  simp [and_comm]

lemma volume_ball_one : (volume : Measure ℂ) (Metric.ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
  rw [Complex.volume_ball, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp

lemma ofReal_pi_inv_mul_ofReal_pi :
    ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal Real.pi = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [Real.pi_ne_zero]

/-- **Product form on rectangles.** `Λ(B × A) = π⁻¹ |B| ν(A)`. -/
theorem palmCampbell_prod {B : Set ℂ} (hB : MeasurableSet B) {A : Set Conf}
    (hA : MeasurableSet A) :
    palmCampbell (B ×ˢ A) = ENNReal.ofReal Real.pi⁻¹ * volume B * palmLaw A := by
  obtain ⟨c, hc⟩ := fibre_eq_smul hA
  have h1 : palmCampbell (B ×ˢ A) = c * volume B := by
    rw [← fibre_apply hB, hc]
    rfl
  have h2 : palmLaw A = c * ENNReal.ofReal Real.pi := by
    rw [palmLaw_apply hA, ← fibre_apply Metric.isOpen_ball.measurableSet, hc, Measure.smul_apply,
      volume_ball_one]
    rfl
  rw [h1, h2]
  calc (c : ℝ≥0∞) * volume B
      = (ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal Real.pi) * (c * volume B) := by
        rw [ofReal_pi_inv_mul_ofReal_pi, one_mul]
    _ = _ := by ring

instance : IsProbabilityMeasure palmLaw := by
  constructor
  rw [palmLaw_apply MeasurableSet.univ, palmCampbell_prod_univ Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball, volume_ball_one, ofReal_pi_inv_mul_ofReal_pi]

/-- **Product structure.** `Λ = (π⁻¹ · volume) ⊗ ν`. -/
theorem palmCampbell_eq_prod :
    palmCampbell = ((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)).prod palmLaw := by
  symm
  have : SigmaFinite ((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)) :=
    SMul.sigmaFinite (μ := (volume : Measure ℂ)) (Real.pi⁻¹.toNNReal)
  refine Measure.prod_eq fun B A hB hA => ?_
  rw [palmCampbell_prod hB hA, Measure.smul_apply, smul_eq_mul]

/-! ## The Campbell–Mecke product formula -/

/-- **Campbell–Mecke product form (atoms).** For measurable `F ≥ 0`,
`E Σ_{x∈ξ} F(x, T_{-x}(ξ - δ_x)) = π⁻¹ ∫∫ F(x, η) dν(η) dx`. -/
theorem lintegral_palm_atoms {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, ∫⁻ z, F (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η, F (x, η) ∂palmLaw ∂(volume : Measure ℂ) := by
  have : SigmaFinite ((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)) :=
    SMul.sigmaFinite (μ := (volume : Measure ℂ)) (Real.pi⁻¹.toNNReal)
  rw [← lintegral_palmCampbell hF, palmCampbell_eq_prod, lintegral_prod _ hF.aemeasurable,
    lintegral_smul_measure]
  rfl

/-- **Campbell–Mecke product form, ordered one-point version.** The same identity with the
sum over the (ordered, distinct) one-point tuples of occurrences used by `Gamma`. -/
theorem lintegral_palm_occ {F : ℂ × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, ∑' ι : Fin 1 ↪ Occ ξ, F (tuple ξ ι 0, shift (-tuple ξ ι 0) (erase ξ ι))
        ∂(ginInf : Measure Conf) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η, F (x, η) ∂palmLaw ∂(volume : Measure ℂ) := by
  rw [← lintegral_palm_atoms hF]
  refine lintegral_congr fun ξ => ?_
  rw [lintegral_eq_tsum_occ, ← (embOneEquiv ξ).tsum_eq]
  refine tsum_congr fun ι => ?_
  rw [erase_one]
  rfl

/-- The Campbell integrand of one atom, without recentring, after recentring back. -/
lemma shift_shift_neg (z : ℂ) (ζ : Conf) : shift z (shift (-z) ζ) = ζ := by
  rw [shift_shift, neg_add_cancel, shift_zero]

/-- **First Campbell measure of `ginInf` as `ρ dx ⊗ (Palm kernel)`.**
`Γ₁ = (π⁻¹ volume) ⊗ ((shift x)_* ν)`: the Palm kernel at `x` is the translate of `ν`. -/
theorem lintegral_Gamma_one_palm {F : (Fin 1 → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂Gamma (ginInf : Measure Conf) 1 =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ x, ∫⁻ η, F (fun _ => x, shift x η) ∂palmLaw ∂(volume : Measure ℂ) := by
  have hG : Measurable fun p : ℂ × Conf => F (fun _ => p.1, shift p.1 p.2) :=
    hF.comp ((measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair)
  rw [lintegral_Gamma_one _ hF, ← lintegral_palm_atoms hG]
  refine lintegral_congr fun ξ => lintegral_congr fun z => ?_
  rw [shift_shift_neg]

/-- The same, as an equality of measures: `Γ₁(ginInf) = (π⁻¹ volume ⊗ ν)` pushed by
`(x, η) ↦ (x, T_x η)`. -/
theorem Gamma_one_eq_map :
    Gamma (ginInf : Measure Conf) 1 =
      (((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)).prod palmLaw).map
        fun p => ((fun _ => p.1 : Fin 1 → ℂ), shift p.1 p.2) := by
  have hm : Measurable fun p : ℂ × Conf => ((fun _ => p.1 : Fin 1 → ℂ), shift p.1 p.2) :=
    (measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair
  have : SigmaFinite ((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)) :=
    SMul.sigmaFinite (μ := (volume : Measure ℂ)) (Real.pi⁻¹.toNNReal)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : ℂ × Conf => F (fun _ => p.1, shift p.1 p.2) := hF.comp hm
  rw [lintegral_map hF hm, lintegral_prod _ hF'.aemeasurable, lintegral_smul_measure,
    lintegral_Gamma_one_palm hF]
  rfl

/-- **Window formula** (N `eq:window`): for every Borel `B` of positive finite area and every
measurable `g ≥ 0`, `∫ g dν = (π⁻¹ |B|)⁻¹ E Σ_{x ∈ ξ ∩ B} g(T_{-x}(ξ - δ_x))`. -/
theorem lintegral_palmLaw_window {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0)
    (htop : volume B ≠ ⊤) {g : Conf → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ η, g η ∂palmLaw =
      (ENNReal.ofReal Real.pi⁻¹ * volume B)⁻¹ *
        ∫⁻ ξ, ∫⁻ z in B, g (shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) := by
  have hF : Measurable fun p : ℂ × Conf => B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * g p.2 :=
    ((measurable_const.indicator hB).comp measurable_fst).mul (hg.comp measurable_snd)
  have h := lintegral_palm_atoms hF
  have hL : ∀ ξ : Conf, ∫⁻ z, B.indicator (fun _ => (1 : ℝ≥0∞)) z * g (shift (-z) (eraseAt ξ z))
      ∂ξ.toMeasure = ∫⁻ z in B, g (shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure := by
    intro ξ
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ B <;> simp [Set.indicator, hz]
  have hR : ∫⁻ x, ∫⁻ η, B.indicator (fun _ => (1 : ℝ≥0∞)) x * g η ∂palmLaw ∂(volume : Measure ℂ) =
      volume B * ∫⁻ η, g η ∂palmLaw := by
    have : ∀ x : ℂ, ∫⁻ η, B.indicator (fun _ => (1 : ℝ≥0∞)) x * g η ∂palmLaw =
        B.indicator (fun _ => ∫⁻ η, g η ∂palmLaw) x := by
      intro x
      by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
    simp_rw [this]
    rw [lintegral_indicator hB, setLIntegral_const, mul_comm]
  simp_rw [hL] at h
  rw [hR] at h
  have hK0 : ENNReal.ofReal Real.pi⁻¹ * volume B ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_pos]) h0
  have hKt : ENNReal.ofReal Real.pi⁻¹ * volume B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  rw [h, ← mul_assoc (ENNReal.ofReal Real.pi⁻¹), ← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt,
    one_mul]

/-- The window average does not depend on the window. -/
theorem palm_window_independent {B B' : Set ℂ} (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h0 : volume B ≠ 0) (htop : volume B ≠ ⊤) (h0' : volume B' ≠ 0) (htop' : volume B' ≠ ⊤)
    {g : Conf → ℝ≥0∞} (hg : Measurable g) :
    (ENNReal.ofReal Real.pi⁻¹ * volume B)⁻¹ *
        ∫⁻ ξ, ∫⁻ z in B, g (shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) =
      (ENNReal.ofReal Real.pi⁻¹ * volume B')⁻¹ *
        ∫⁻ ξ, ∫⁻ z in B', g (shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) := by
  rw [← lintegral_palmLaw_window hB h0 htop hg, ← lintegral_palmLaw_window hB' h0' htop' hg]

/-- `ν` is the unique measure satisfying the window formula for one window `B`. -/
theorem palmLaw_unique {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0)
    (htop : volume B ≠ ⊤) {ν' : Measure Conf}
    (h : ∀ g : Conf → ℝ≥0∞, Measurable g → ∫⁻ η, g η ∂ν' =
      (ENNReal.ofReal Real.pi⁻¹ * volume B)⁻¹ *
        ∫⁻ ξ, ∫⁻ z in B, g (shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf)) :
    ν' = palmLaw :=
  Measure.ext_of_lintegral _ fun g hg => by
    rw [h g hg, lintegral_palmLaw_window hB h0 htop hg]

end
end GinibrePalm
