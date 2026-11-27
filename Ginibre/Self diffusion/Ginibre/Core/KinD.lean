import Ginibre.Core.Defs
import Ginibre.Limit.GinInst

/-!
# Simple-safe kinematics for the distinct-coordinate core

A shift freezes nonsimple configurations. A move freezes a nonsimple start or a
collision at its result. On a simple start the physical and frozen move germs
at zero agree, including when the specified position is not an atom.
-/

namespace Ginibre.Core

open MeasureTheory Set Filter Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Static
open GinibrePalm GinibreLimit GinibreLimit.Simple
open scoped ENNReal

noncomputable section

open Classical

/-- Shift a simple configuration and fix a nonsimple one. -/
def shiftD (a : ℂ) (η : Conf) : Conf := if simple η then shift a η else η

/-- Accept a physical move exactly when both the input and its result are simple. -/
def moveD (p : Conf × ℂ) (h : ℂ) : Conf :=
  if simple p.1 ∧ simple (GinInst.kin.move p h) then GinInst.kin.move p h else p.1

def kinD : Kinematics Conf (Conf × ℂ) := ⟨shiftD, moveD⟩

/-- The marked shift fixes both components on the frozen branch. -/
def shiftSD (a : ℂ) (p : Conf × ℂ) : Conf × ℂ :=
  if simple p.1 then (shift a p.1, p.2 + a) else p

/-- The base point of the frozen move. At a simple non-atom it includes the inserted point. -/
def πD (p : Conf × ℂ) : Conf := moveD p 0

theorem measurable_addDirac : Measurable fun p : Conf × ℂ => GinInst.addDirac p.1 p.2 := by
  apply measurable_iff_toMeasure.2
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [GinInst.addDirac, Measure.add_apply, Measure.dirac_apply' _ hs]
  exact ((measurable_count hs).comp measurable_fst).add
    ((measurable_const.indicator hs).comp measurable_snd)

theorem measurable_shiftD : Measurable fun p : ℂ × Conf => shiftD p.1 p.2 :=
  Measurable.ite (measurable_snd measurableSet_simple) measurable_shiftPair measurable_snd

theorem measurable_shiftSD : Measurable fun p : ℂ × (Conf × ℂ) => shiftSD p.1 p.2 :=
  Measurable.ite ((measurable_fst.comp measurable_snd) measurableSet_simple)
    ((measurable_shiftPair.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).add measurable_fst)) measurable_snd

theorem measurable_kin_move : Measurable fun q : (Conf × ℂ) × ℂ => GinInst.kin.move q.1 q.2 := by
  change Measurable fun q : (Conf × ℂ) × ℂ =>
    GinInst.addDirac (eraseAt q.1.1 q.1.2) (q.1.2 + q.2)
  exact measurable_addDirac.comp ((measurable_eraseAt.comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).prodMk
    ((measurable_snd.comp measurable_fst).add measurable_snd))

theorem measurable_moveD : Measurable fun q : (Conf × ℂ) × ℂ => moveD q.1 q.2 :=
  Measurable.ite (((measurable_fst.comp measurable_fst) measurableSet_simple).inter
    (measurable_kin_move measurableSet_simple)) measurable_kin_move
    (measurable_fst.comp measurable_fst)

@[simp] theorem kinD_shift_zero (η : Conf) : kinD.shift 0 η = η := by
  change shiftD 0 η = η
  simp [shiftD, shift_zero]

theorem measurable_kinD_shift_zero : Measurable (kinD.shift 0) := by
  rw [show kinD.shift 0 = (id : Conf → Conf) from funext kinD_shift_zero]
  exact measurable_id

@[simp] theorem kinD_move_zero (p : Conf × ℂ) : kinD.move p 0 = πD p := rfl

theorem measurable_πD : Measurable πD :=
  measurable_moveD.comp (measurable_id.prodMk measurable_const)

theorem measurable_kinD_move_zero : Measurable fun p => kinD.move p 0 := measurable_πD

theorem simple_eraseAt {η : Conf} (hη : simple η) (z : ℂ) : simple (eraseAt η z) := by
  intro w
  have hw : (eraseAt η z).toMeasure {w} ≤ η.toMeasure {w} := by
    rw [eraseAt_apply _ _ (measurableSet_singleton _)]
    split <;> simp
  rw [← mult_cast, ← mult_cast] at hw
  exact (by exact_mod_cast hw : mult (eraseAt η z) w ≤ mult η w).trans (hη w)

theorem eraseAt_singleton_eq_zero {η : Conf} (hη : simple η) (z : ℂ) :
    (eraseAt η z).toMeasure {z} = 0 := by
  have hz := hη z
  have hcases : mult η z = 0 ∨ mult η z = 1 := by omega
  rw [eraseAt_apply _ _ (measurableSet_singleton _), ← mult_cast]
  rcases hcases with h | h <;> simp [h]

theorem simple_addDirac_of_zero {η : Conf} {w : ℂ} (hη : simple η)
    (hw : η.toMeasure {w} = 0) : simple (GinInst.addDirac η w) := by
  intro z
  have hle : (GinInst.addDirac η w).toMeasure {z} ≤ 1 := by
    change (η.toMeasure + Measure.dirac w) {z} ≤ 1
    rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : w = z
    · subst z
      simp [hw]
    · have hz : η.toMeasure {z} ≤ 1 := by
        rw [← mult_cast]
        exact_mod_cast hη z
      simpa [h] using hz
  rw [← mult_cast] at hle
  exact_mod_cast hle

/-- For every specified position, small physical moves of a simple start stay simple. -/
theorem eventually_simple_kin_move {η : Conf} (hη : simple η) (z : ℂ) :
    ∀ᶠ h in 𝓝 (0 : ℂ), simple (GinInst.kin.move (η, z) h) := by
  obtain ⟨r, hr, hm⟩ := exists_outer (eraseAt η z) z 0
  rw [Metric.closedBall_zero, eraseAt_singleton_eq_zero hη z] at hm
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with h hh
  change simple (GinInst.addDirac (eraseAt η z) (z + h))
  refine simple_addDirac_of_zero (simple_eraseAt hη z) (le_antisymm ?_ zero_le)
  have hmem : z + h ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_zero_right] at hh
    simpa using hh.le
  exact (measure_mono (singleton_subset_iff.2 hmem)).trans hm

theorem simple_kin_move_zero {η : Conf} (hη : simple η) (z : ℂ) :
    simple (GinInst.kin.move (η, z) 0) :=
  (eventually_simple_kin_move hη z).self_of_nhds

theorem eventuallyEq_kinD_move {p : Conf × ℂ} (hp : simple p.1) :
    kinD.move p =ᶠ[𝓝 (0 : ℂ)] GinInst.kin.move p := by
  filter_upwards [eventually_simple_kin_move hp p.2] with h hh
  change moveD p h = GinInst.kin.move p h
  simp [moveD, hp, hh]

/-- At a physical mark, the base point of the move is the original configuration. -/
theorem πD_of_atom {η : Conf} {z : ℂ} (hη : simple η) (hz : 1 ≤ η.toMeasure {z}) :
    πD (η, z) = η := by
  have hmove : GinInst.kin.move (η, z) 0 = η := by
    apply Conf.ext
    change (eraseAt η z).toMeasure + Measure.dirac (z + 0) = η.toMeasure
    simpa only [add_zero] using (eraseAt_add η z hz).symm
  simp [πD, moveD, hη, hmove]

/-- At a non-atom of a simple configuration, the base point inserts one point. -/
theorem πD_of_nonatom {η : Conf} {z : ℂ} (hη : simple η) (hz : ¬ 1 ≤ η.toMeasure {z}) :
    πD (η, z) = GinInst.addDirac η z := by
  have hs := simple_kin_move_zero hη z
  simp only [πD, moveD, hη, hs, and_self, ite_true]
  change GinInst.addDirac (eraseAt η z) (z + 0) = GinInst.addDirac η z
  simp [eraseAt, hz]

/-- Laboratory translation, move equivariance, and the marked sum for the frozen maps. -/
def ginLabHypD : LabHyp kinD GinInst.psum where
  shiftS := shiftSD
  shift_add := fun a b η => by
    change shiftD a (shiftD b η) = shiftD (a + b) η
    by_cases hs : simple η
    · simpa [shiftD, hs, (simple_shift b η).2 hs, GinInst.kin] using
        GinInst.ginLabHyp.shift_add a b η
    · simp [shiftD, hs]
  move_equiv := fun a p h => by
    change shiftD a (moveD p h) = moveD (shiftSD a p) h
    by_cases hp : simple p.1
    · have hshift := (simple_shift a p.1).2 hp
      have hcomm : shift a (GinInst.kin.move p h) =
          GinInst.kin.move (shift a p.1, p.2 + a) h :=
        GinInst.ginLabHyp.move_equiv a p h
      have hsim : simple (GinInst.kin.move (shift a p.1, p.2 + a) h) ↔
          simple (GinInst.kin.move p h) := by rw [← hcomm, simple_shift]
      by_cases hm : simple (GinInst.kin.move p h)
      · simpa [moveD, shiftSD, shiftD, hp, hm, hshift, hsim] using hcomm
      · simp [moveD, shiftSD, shiftD, hp, hm, hshift, hsim]
    · simp [moveD, shiftSD, shiftD, hp]
  psum_equiv := fun a f ζ => by
    change GinInst.psum (fun p => f (shiftSD a p)) ζ = GinInst.psum f (shiftD a ζ)
    by_cases hζ : simple ζ
    · simpa [GinInst.psum, shiftSD, shiftD, hζ, GinInst.ginLabHyp, GinInst.kin] using
        GinInst.ginLabHyp.psum_equiv a f ζ
    · simp [GinInst.psum, shiftSD, shiftD, hζ]

theorem measurable_shiftMapD : Measurable (shiftMap kinD) :=
  measurable_fst.prodMk (measurable_shiftD.comp (measurable_fst.neg.prodMk measurable_snd))

/-- A one-Campbell remainder of a Ginibre configuration is simple almost everywhere. -/
theorem ae_ginGamma_simple : ∀ᵐ q ∂GinInst.ginGamma, simple q.2 := by
  have hm : Measurable fun q : (Fin 1 → ℂ) × Conf => (q.1 0, q.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hs : MeasurableSet {q : ℂ × Conf | simple q.2} := measurable_snd measurableSet_simple
  rw [GinInst.ginGamma, MeasureTheory.ae_map_iff hm.aemeasurable hs]
  rw [ae_iff]
  let bad : Set ((Fin 1 → ℂ) × Conf) := {q | ¬ simple q.2}
  have hbad : MeasurableSet bad := (measurable_snd measurableSet_simple).compl
  change Gamma (ginInf : Measure Conf) 1 bad = 0
  rw [← lintegral_indicator_one hbad,
    lintegral_Gamma_one _ (measurable_one.indicator hbad), ← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [ginibre_simple] with ξ hξ
  simp [bad, simple_eraseAt hξ]

theorem shiftMapD_ae_eq : shiftMap kinD =ᵐ[GinInst.ginGamma] shiftMap GinInst.kin := by
  filter_upwards [ae_ginGamma_simple] with q hq
  simp [shiftMap, kinD, shiftD, GinInst.kin, hq]

theorem ginProductFormulaD :
    ProductFormula kinD GinInst.ginGamma (ENNReal.ofReal (1 / Real.pi)) palmLaw := by
  unfold ProductFormula
  rw [Measure.map_congr shiftMapD_ae_eq]
  exact GinInst.ginProductFormula

/-- The Ginibre normalization identity for a guarded trial of the frozen kinematics. -/
theorem ginNormalisation_sixteenD {g : Conf → ℝ} (hg : KinematicDifferentiable kinD g)
    (hmD : Measurable (kinD.D g)) (hmg : Measurable fun p => ‖kinD.grad g p‖ₑ ^ 2)
    (hmP : Measurable (GinInst.psum fun p => ‖kinD.grad g p‖ₑ ^ 2))
    (e a : ℂ) (L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Conf),
        labGradEnergy kinD GinInst.psum (labF kinD e g) q.1 q.2 ∂GinInst.ginGamma =
      ENNReal.ofReal (16 * L ^ 2) * action palmLaw GinInst.νs e (kinD.trialOf g) :=
  normalisation_sixteen ginLabHypD hg measurable_shiftMapD ginProductFormulaD GinInst.ginMarkingId
    hmD hmg hmP e a L hL

end

end Ginibre.Core
