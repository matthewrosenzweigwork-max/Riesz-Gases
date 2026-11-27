import Ginibre.Dyn.TaggedCore
import Ginibre.Dyn.QGInherit

/-! Counting identities for the marked versions of the normalized sector lift. -/

namespace Ginibre.Dyn.MarkedSectorLift

open MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.SectorLift
open scoped ENNReal

noncomputable section

open private restrict_reinsert_eq from Ginibre.Dyn.SectorLift

def tagWindow (B : Set ℂ) : Set Lab := {q | q.1 ∈ B}
def pointWindow (B : Set ℂ) : Set PointedLab := {q | q.1.1 ∈ B ∧ q.2 ∈ B}

def gammaWindow (P : Measure Conf) (B : Set ℂ) : Measure Lab :=
  (gamma P).restrict (tagWindow B)

def gammaSharpWindow (P : Measure Conf) (B : Set ℂ) : Measure PointedLab :=
  (gammaSharp P).restrict (pointWindow B)

private theorem measurableSet_tagWindow {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (tagWindow B) := measurable_fst hB

private theorem measurableSet_pointWindow {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (pointWindow B) := (measurable_fst.fst hB).inter (measurable_snd hB)

theorem lintegral_gamma (P : Measure Conf) {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gamma P = ∫⁻ ξ, ∫⁻ x, H (x, eraseAt ξ x) ∂ξ.toMeasure ∂P := by
  rw [gamma, lintegral_map hH (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)]
  exact GinibrePalm.lintegral_Gamma_one P
    (hH.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))

theorem lintegral_gammaWindow (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B)
    {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gammaWindow P B = ∫⁻ ξ, ∫⁻ x in B, H (x, eraseAt ξ x) ∂ξ.toMeasure ∂P := by
  rw [gammaWindow, ← lintegral_indicator (measurableSet_tagWindow hB),
    lintegral_gamma P (hH.indicator (measurableSet_tagWindow hB))]
  apply lintegral_congr
  intro ξ
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [tagWindow, hx]

theorem measurable_gammaWindowIntegrand {B : Set ℂ} (hB : MeasurableSet B)
    {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun ξ : Conf => ∫⁻ x in B, H (x, eraseAt ξ x) ∂ξ.toMeasure) := by
  let F (ξ : Conf) (x : ℂ) := H (x, eraseAt ξ x)
  have hf : Measurable (Function.uncurry F) :=
    hH.comp (measurable_snd.prodMk (measurable_eraseAt.comp measurable_swap))
  have hh := (hf.indicator (measurable_snd hB)).lintegral_kernel_prod_right' (κ := confKernel)
  convert hh using 1
  funext ξ
  simp only [← lintegral_indicator hB, confKernel_apply]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [F, hx]

private theorem measurable_pointTest {B : Set ℂ} (hB : MeasurableSet B)
    {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun q : Lab => ∫⁻ z in B, H (q, z) ∂q.2.toMeasure) := by
  let K : Kernel Lab ℂ := confKernel.comap Prod.snd measurable_snd
  have hm := (hH.indicator (measurable_snd hB)).lintegral_kernel_prod_right' (κ := K)
  convert hm using 1
  funext q
  dsimp only [K]
  rw [← lintegral_indicator hB, Kernel.comap_apply, confKernel_apply]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ B <;> simp [hz]

theorem lintegral_gammaSharpWindow_over_tag (P : Measure Conf) [SFinite P] {B : Set ℂ}
    (hB : MeasurableSet B) {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gammaSharpWindow P B =
      ∫⁻ q, ∫⁻ z in B, H (q, z) ∂q.2.toMeasure ∂gammaWindow P B := by
  have : SFinite (gamma P) := by unfold gamma Gamma; infer_instance
  rw [gammaSharpWindow, ← lintegral_indicator (measurableSet_pointWindow hB), gammaSharp,
    Measure.lintegral_compProd (hH.indicator (measurableSet_pointWindow hB))]
  rw [gammaWindow, ← lintegral_indicator (measurableSet_tagWindow hB)]
  apply lintegral_congr
  intro q
  simp only [Kernel.comap_apply, confKernel_apply]
  by_cases hq : q.1 ∈ B
  · rw [Set.indicator_of_mem (show q ∈ tagWindow B from hq), ← lintegral_indicator hB]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ B <;> simp [pointWindow, hq, hz]
  · rw [Set.indicator_of_notMem (show q ∉ tagWindow B from hq)]
    simp [pointWindow, hq]

theorem lintegral_gammaSharpWindow (P : Measure Conf) [SFinite P] {B : Set ℂ}
    (hB : MeasurableSet B) {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gammaSharpWindow P B =
      ∫⁻ ξ, ∫⁻ x in B, ∫⁻ z in B, H ((x, eraseAt ξ x), z)
        ∂(eraseAt ξ x).toMeasure ∂ξ.toMeasure ∂P := by
  rw [lintegral_gammaSharpWindow_over_tag P hB hH, lintegral_gammaWindow P hB
    (measurable_pointTest hB hH)]

theorem measurable_gammaSharpWindowIntegrand {B : Set ℂ} (hB : MeasurableSet B)
    {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun ξ : Conf => ∫⁻ x in B, ∫⁻ z in B, H ((x, eraseAt ξ x), z)
      ∂(eraseAt ξ x).toMeasure ∂ξ.toMeasure) :=
  measurable_gammaWindowIntegrand hB (measurable_pointTest hB hH)

/-- Integrate both fields with the appropriate restrictions of the marked measures. -/
def windowIntegral (P : Measure Conf) (B : Set ℂ)
    (H₀ : Lab → ℝ≥0∞) (H₁ : PointedLab → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ q, H₀ q ∂gammaWindow P B) + ∫⁻ q, H₁ q ∂gammaSharpWindow P B

theorem windowIntegral_eq_lintegral (P : Measure Conf) [SFinite P]
    {B : Set ℂ} (hB : MeasurableSet B) {H₀ : Lab → ℝ≥0∞} {H₁ : PointedLab → ℝ≥0∞}
    (h₀ : Measurable H₀) (h₁ : Measurable H₁) :
    windowIntegral P B H₀ H₁ =
      ∫⁻ ξ, (∫⁻ x in B, H₀ (x, eraseAt ξ x) ∂ξ.toMeasure) +
        (∫⁻ x in B, ∫⁻ z in B, H₁ ((x, eraseAt ξ x), z)
          ∂(eraseAt ξ x).toMeasure ∂ξ.toMeasure) ∂P := by
  rw [windowIntegral, lintegral_gammaWindow P hB h₀, lintegral_gammaSharpWindow P hB h₁,
    lintegral_add_left (measurable_gammaWindowIntegrand hB h₀)]

theorem gamma_mono {P Q : Measure Conf} (h : P ≤ Q) : gamma P ≤ gamma Q := by
  rw [Measure.le_iff]
  intro s hs
  simp only [← lintegral_indicator_one hs, lintegral_gamma _ (measurable_one.indicator hs)]
  exact lintegral_mono' h le_rfl

theorem gammaSharp_mono {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (h : P ≤ Q) : gammaSharp P ≤ gammaSharp Q := by
  have : SFinite (gamma P) := by unfold gamma Gamma; infer_instance
  have : SFinite (gamma Q) := by unfold gamma Gamma; infer_instance
  rw [Measure.le_iff]
  intro s hs
  rw [gammaSharp, gammaSharp, Measure.compProd_apply hs, Measure.compProd_apply hs]
  exact lintegral_mono' (gamma_mono h) le_rfl

theorem gammaWindow_le {P Q : Measure Conf} (h : P ≤ Q) (B : Set ℂ) :
    gammaWindow P B ≤ gamma Q :=
  (Measure.restrict_le_self (μ := gamma P) (s := tagWindow B)).trans (gamma_mono h)

theorem gammaSharpWindow_le {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (h : P ≤ Q) (B : Set ℂ) : gammaSharpWindow P B ≤ gammaSharp Q :=
  (Measure.restrict_le_self (μ := gammaSharp P) (s := pointWindow B)).trans (gammaSharp_mono h)

theorem gammaWindow_mono {P Q : Measure Conf} (h : P ≤ Q) (B : Set ℂ) :
    gammaWindow P B ≤ gammaWindow Q B := Measure.restrict_mono Subset.rfl (gamma_mono h)

theorem gammaSharpWindow_mono {P Q : Measure Conf} [SFinite P] [SFinite Q]
    (h : P ≤ Q) (B : Set ℂ) : gammaSharpWindow P B ≤ gammaSharpWindow Q B :=
  Measure.restrict_mono Subset.rfl (gammaSharp_mono h)

theorem gammaWindow_zero_sector {P : Measure Conf} {B : Set ℂ} (hB : MeasurableSet B)
    (hP : P (sectorSet B 0)ᶜ = 0) : gammaWindow P B = 0 := by
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_gammaWindow P hB (measurable_one.indicator hs)]
  change _ = (0 : ℝ≥0∞)
  have ha : ∀ᵐ ξ ∂P, ξ ∈ sectorSet B 0 := hP
  calc
    _ = ∫⁻ _ : Conf, 0 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ha] with ξ hξ
      rw [Measure.restrict_eq_zero.mpr (by simpa [sectorSet] using hξ), lintegral_zero_measure]
    _ = 0 := lintegral_zero

theorem gammaSharpWindow_zero_sector {P : Measure Conf} [SFinite P] {B : Set ℂ}
    (hB : MeasurableSet B) (hP : P (sectorSet B 0)ᶜ = 0) : gammaSharpWindow P B = 0 := by
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_gammaSharpWindow_over_tag P hB
    (measurable_one.indicator hs), gammaWindow_zero_sector hB hP, lintegral_zero_measure]
  rfl

private theorem lintegral_ofTuple {n : ℕ} (p : Fin n → ℂ) (H : ℂ → ℝ≥0∞) :
    ∫⁻ x, H x ∂(ofTuple p).toMeasure = ∑ i, H (p i) := by
  rw [ofTuple_toMeasure]
  unfold Ginibre.Finite.conf
  rw [lintegral_finsetSum_measure]
  simp [lintegral_dirac]

private theorem markSlot_eq_erase {n : ℕ} (y : Conf × (Fin (n + 1) → ℂ)) :
    markSlot y = (y.2 0, eraseAt (reinsert y) (y.2 0)) := by
  have h : (reinsert y).toMeasure = (markSlot y).2.toMeasure + Measure.dirac (y.2 0) := by
    simp only [reinsert, markSlot, Ginibre.Core.Dict.addConf_toMeasure, ofTuple_toMeasure,
      Ginibre.Finite.conf, Fin.tail]
    rw [Fin.sum_univ_succ]
    ac_rfl
  have hAtom : 1 ≤ (reinsert y).toMeasure {y.2 0} := by
    rw [h, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have hErase := (eraseAt_add (reinsert y) (y.2 0) hAtom).symm.trans h
  have he := congrArg (fun μ : Measure ℂ => μ - Measure.dirac (y.2 0)) hErase
  simp only [Measure.add_sub_cancel] at he
  exact Prod.ext rfl (Conf.ext he.symm)

private theorem reinsert_slotPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : Conf × (Fin n → ℂ)) :
    reinsert (QGLift.slotPerm σ y) = reinsert y := by
  apply Conf.ext
  simp only [reinsert, QGLift.slotPerm, Ginibre.Core.Dict.addConf_toMeasure, ofTuple_toMeasure,
    Ginibre.Finite.conf, Function.comp_apply]
  exact congrArg (y.1.toMeasure + ·) (Equiv.sum_comp σ fun i => Measure.dirac (y.2 i))

private theorem tagged_average (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B)
    {n : ℕ} {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    ((n + 1 : ℕ) : ℝ≥0∞) * (∫⁻ y, H (markSlot y) ∂windowJoint P B (n + 1)) =
      ∫⁻ y, ∑ i : Fin (n + 1), H (y.2 i, eraseAt (reinsert y) (y.2 i))
        ∂windowJoint P B (n + 1) := by
  classical
  let J := windowJoint P B (n + 1)
  have hm (i : Fin (n + 1)) :
      Measurable (fun y : Conf × (Fin (n + 1) → ℂ) => H (y.2 i, eraseAt (reinsert y) (y.2 i))) := by
    have hy := (measurable_pi_apply i).comp (measurable_snd : Measurable
      (Prod.snd : Conf × (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ)))
    exact hH.comp (hy.prodMk (measurable_eraseAt.comp (hy.prodMk (measurable_reinsert _))))
  rw [lintegral_finsetSum Finset.univ (fun i _ => hm i)]
  have hi (i : Fin (n + 1)) :
      ∫⁻ y, H (y.2 i, eraseAt (reinsert y) (y.2 i)) ∂J = ∫⁻ y, H (markSlot y) ∂J := by
    let σ := Equiv.swap (0 : Fin (n + 1)) i
    have hσ := QGInherit.windowJoint_slotSymmetric P hB (n + 1) σ
    change J.map (QGLift.slotPerm σ) = J at hσ
    calc
      _ = ∫⁻ y, (H ∘ markSlot) ((QGLift.slotPerm σ) y) ∂J := by
        apply lintegral_congr
        intro y
        change _ = H (markSlot (QGLift.slotPerm σ y))
        rw [markSlot_eq_erase, reinsert_slotPerm]
        simp [QGLift.slotPerm, σ]
      _ = _ := by
        rw [← lintegral_map (hH.comp (measurable_markSlot n))
          (QGLift.continuous_slotPerm σ).measurable, hσ]
        rfl
  change ((n + 1 : ℕ) : ℝ≥0∞) * (∫⁻ y, H (markSlot y) ∂J) =
    ∑ i : Fin (n + 1), ∫⁻ y, H (y.2 i, eraseAt (reinsert y) (y.2 i)) ∂J
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lintegral_gammaWindow_lift {P : Measure Conf} {B : Set ℂ} (hB : MeasurableSet B)
    {n : ℕ} (hP : P (sectorSet B (n + 1))ᶜ = 0)
    {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gammaWindow P B =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y, H (markSlot y) ∂windowJoint P B (n + 1) := by
  rw [tagged_average P hB hH, lintegral_gammaWindow P hB hH]
  let J := windowJoint P B (n + 1)
  let V (ξ : Conf) := ∫⁻ x in B, H (x, eraseAt ξ x) ∂ξ.toMeasure
  have hv : Measurable V := measurable_gammaWindowIntegrand hB hH
  change (∫⁻ ξ, V ξ ∂P) = _
  have hmap : J.map reinsert = P := windowJoint_map_reinsert_of_supported hB hP
  conv_lhs => rw [← hmap, lintegral_map hv (measurable_reinsert _)]
  apply lintegral_congr_ae
  filter_upwards [ae_windowJoint P hB (n + 1)] with y hy
  have hr := restrict_reinsert_eq hB y.1 y.2 hy.1 hy.2
  change (∫⁻ x in B, H (x, eraseAt (reinsert y) x) ∂(reinsert y).toMeasure) = _
  change (reinsert y).toMeasure.restrict B = _ at hr
  rw [hr, lintegral_ofTuple]

theorem lintegral_gammaSharpWindow_lift {P : Measure Conf} [SFinite P]
    {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    (hP : P (sectorSet B (n + 1))ᶜ = 0) {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂gammaSharpWindow P B =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ i : Fin n,
        ∫⁻ y, H (pointSlot i y) ∂windowJoint P B (n + 1) := by
  rw [lintegral_gammaSharpWindow_over_tag P hB hH,
    lintegral_gammaWindow_lift hB hP (measurable_pointTest hB hH),
    ← lintegral_finsetSum Finset.univ (f := fun i y => H (pointSlot i y))
      (fun i _ => hH.comp (measurable_pointSlot i))]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_windowJoint P hB (n + 1)] with y hy
  have hr := restrict_reinsert_eq hB y.1 (Fin.tail y.2) (fun i => hy.1 i.succ) hy.2
  change (∫⁻ z in B, H (markSlot y, z) ∂(markSlot y).2.toMeasure) = _
  change (∫⁻ z in B, H (markSlot y, z) ∂(reinsert (y.1, Fin.tail y.2)).toMeasure) = _
  change (reinsert (y.1, Fin.tail y.2)).toMeasure.restrict B = _ at hr
  rw [hr, lintegral_ofTuple]
  rfl

theorem gammaWindow_eq_map {P : Measure Conf} {B : Set ℂ} (hB : MeasurableSet B)
    {n : ℕ} (hP : P (sectorSet B (n + 1))ᶜ = 0) :
    gammaWindow P B = ((n + 1 : ℕ) : ℝ≥0∞) •
      (windowJoint P B (n + 1)).map markSlot := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one (μ := _ • _) hs,
    lintegral_gammaWindow_lift hB hP (measurable_one.indicator hs), lintegral_smul_measure,
    lintegral_map (measurable_one.indicator hs) (measurable_markSlot n)]
  rfl

theorem gammaSharpWindow_eq_sum_map {P : Measure Conf} [SFinite P]
    {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ} (hP : P (sectorSet B (n + 1))ᶜ = 0) :
    gammaSharpWindow P B = ((n + 1 : ℕ) : ℝ≥0∞) •
      ∑ i : Fin n, (windowJoint P B (n + 1)).map (pointSlot i) := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one (μ := _ • _) hs,
    lintegral_gammaSharpWindow_lift hB hP (measurable_one.indicator hs),
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_map (measurable_one.indicator hs) (measurable_pointSlot _)]
  rfl

end
end Ginibre.Dyn.MarkedSectorLift
