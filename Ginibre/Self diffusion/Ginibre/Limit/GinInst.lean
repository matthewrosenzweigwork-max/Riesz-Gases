import Ginibre.Limit.Palm
import Ginibre.Static.Normalise









namespace GinInst

open MeasureTheory ProbabilityTheory Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibrePalm GinibreLimit
open Ginibre.Static
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- `ξ + δ_w` as a configuration. -/
def addDirac (ξ : Conf) (w : ℂ) : Conf where
  toMeasure := ξ.toMeasure + Measure.dirac w
  count_nat s hs hb := by
    obtain ⟨n, hn⟩ := ξ.count_nat s hs hb
    by_cases hw : w ∈ s
    · exact ⟨n + 1, by simp [hn, Measure.dirac_apply' _ hs, hw]⟩
    · exact ⟨n, by simp [hn, Measure.dirac_apply' _ hs, hw]⟩

lemma shift_addDirac (a : ℂ) (ξ : Conf) (w : ℂ) :
    shift a (addDirac ξ w) = addDirac (shift a ξ) (w + a) := by
  refine Conf.ext ?_
  show Measure.map (· + a) (ξ.toMeasure + Measure.dirac w) =
    Measure.map (· + a) ξ.toMeasure + Measure.dirac (w + a)
  rw [Measure.map_add _ _ (measurable_add_const a)]
  congr 1
  exact Measure.map_dirac' (measurable_add_const a) w

/-- Ginibre kinematics on `Conf`. -/
def kin : Kinematics Conf (Conf × ℂ) where
  shift := shift
  move := fun p h => addDirac (eraseAt p.1 p.2) (p.2 + h)

/-- The marked-point sum `ψ ↦ ∫ ψ(η, z) η(dz)`. -/
def psum (f : Conf × ℂ → ℝ≥0∞) (η : Conf) : ℝ≥0∞ := ∫⁻ z, f (η, z) ∂η.toMeasure

/-- `ν♯(dη, dz) = ν(dη) η(dz)` with `ν = palmLaw`. -/
def νs : Measure (Conf × ℂ) := palmLaw ⊗ₘ confKernel

/-- Laboratory hypotheses for Ginibre. -/
def ginLabHyp : LabHyp kin psum where
  shiftS := fun a p => (shift a p.1, p.2 + a)
  shift_add := fun a b η => by
    show shift a (shift b η) = shift (a + b) η
    rw [shift_shift, add_comm]
  move_equiv := fun a p h => by
    show shift a (addDirac (eraseAt p.1 p.2) (p.2 + h)) =
      addDirac (eraseAt (shift a p.1) (p.2 + a)) (p.2 + a + h)
    rw [shift_addDirac, shift_eraseAt, add_right_comm]
  psum_equiv := fun a f ζ => by
    show ∫⁻ z, f (shift a ζ, z + a) ∂ζ.toMeasure = ∫⁻ z, f (shift a ζ, z) ∂(shift a ζ).toMeasure
    rw [shift_toMeasure]
    exact ((MeasurableEquiv.addRight a).measurableEmbedding.lintegral_map
      (fun z => f (shift a ζ, z))).symm

theorem measurable_shiftMap : Measurable (shiftMap kin) := measurable_recentre

/-- The first Campbell measure of `ginInf` in laboratory coordinates `(x, ζ)`. -/
def ginGamma : Measure (ℂ × Conf) :=
  (Gamma (ginInf : Measure Conf) 1).map fun y => (y.1 0, y.2)

theorem ginProductFormula :
    ProductFormula kin ginGamma (ENNReal.ofReal (1 / Real.pi)) palmLaw := by
  have hm : Measurable fun y : (Fin 1 → ℂ) × Conf => (y.1 0, y.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  unfold ProductFormula ginGamma
  rw [Measure.map_map measurable_shiftMap hm, one_div]
  exact palmCampbell_eq_prod

theorem ginMarkingId : MarkingId palmLaw νs psum := by
  intro f hf
  rw [νs, Measure.lintegral_compProd hf]
  rfl

/-- `normalisation_sixteen` at the Ginibre objects. -/
theorem ginNormalisation_sixteen {g : Conf → ℝ} (hg : KinematicDifferentiable kin g)
    (hmD : Measurable (kin.D g)) (hmg : Measurable fun p => ‖kin.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖kin.grad g p‖ₑ ^ 2)) (e a : ℂ) (L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Conf),
        labGradEnergy kin psum (labF kin e g) q.1 q.2 ∂ginGamma =
      ENNReal.ofReal (16 * L ^ 2) * action palmLaw νs e (kin.trialOf g) :=
  normalisation_sixteen ginLabHyp hg measurable_shiftMap ginProductFormula ginMarkingId hmD hmg
    hmP e a L hL

end

end GinInst
