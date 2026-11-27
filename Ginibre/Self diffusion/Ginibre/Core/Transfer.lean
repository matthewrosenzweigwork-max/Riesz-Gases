import Ginibre.Core.Guard
import Ginibre.Limit.PalmCorollary

/-!
# Equality of measured derivative graphs and fixed-witness transfer

The simple-safe and physical moves have the same germs on the Palm and marked
Palm carriers almost everywhere. They generate the same graph for any raw
function class. The lower bound in the transfer theorem is a premise.
-/

namespace Ginibre.Core

open MeasureTheory Filter Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Static
open GinibrePalm GinibreLimit.Simple

noncomputable section

/-- At a simple configuration the frozen and physical shifts agree for every displacement. -/
theorem kinD_shift_eq_of_simple (a : ℂ) {η : Conf} (hη : simple η) :
    kinD.shift a η = GinInst.kin.shift a η := by
  simp [kinD, shiftD, GinInst.kin, hη]

theorem kinD_D_eq_of_simple (g : Conf → ℝ) {η : Conf} (hη : simple η) :
    kinD.D g η = GinInst.kin.D g η := by
  have h : (fun a => g (kinD.shift a η)) = fun a => g (GinInst.kin.shift a η) :=
    funext fun a => congrArg g (kinD_shift_eq_of_simple a hη)
  unfold Kinematics.D
  rw [h]

theorem kinD_grad_eq_of_simple (g : Conf → ℝ) {p : Conf × ℂ} (hp : simple p.1) :
    kinD.grad g p = GinInst.kin.grad g p :=
  ((eventuallyEq_kinD_move hp).fun_comp g).gradient_eq

/-- The two trials represent the same value, shift derivative and particle gradient classes. -/
theorem kinD_trial_ae_eq (g : Conf → ℝ) :
    (kinD.trialOf g).val =ᵐ[palmLaw] (GinInst.kin.trialOf g).val ∧
    (kinD.trialOf g).D =ᵐ[palmLaw] (GinInst.kin.trialOf g).D ∧
    (kinD.trialOf g).grad =ᵐ[GinInst.νs] (GinInst.kin.trialOf g).grad := by
  have hsimple : ∀ᵐ η ∂palmLaw, simple η :=
    PalmCorollary.ae_palmLaw_simpleNoOrigin.mono fun _ h => h.1
  have hsimpleMarked : ∀ᵐ p ∂GinInst.νs, simple p.1 :=
    Measure.ae_compProd_of_ae_fst confKernel measurableSet_simple hsimple
  exact ⟨Filter.EventuallyEq.rfl, hsimple.mono (fun _ h => kinD_D_eq_of_simple g h),
    hsimpleMarked.mono (fun _ h => kinD_grad_eq_of_simple g h)⟩

/-- O-EQ: equality of the measured graphs holds for every raw class of functions. -/
theorem trialGraph_kinD_eq (C : Set (Conf → ℝ)) :
    trialGraph palmLaw GinInst.νs (kinD.trials C) =
      trialGraph palmLaw GinInst.νs (GinInst.kin.trials C) := by
  apply Set.Subset.antisymm
  · rintro x ⟨_, ⟨g, hg, rfl⟩, hval, hD, hgrad⟩
    obtain ⟨hv, hd, hp⟩ := kinD_trial_ae_eq g
    exact ⟨_, ⟨g, hg, rfl⟩, hval.trans hv, hD.trans hd, hgrad.trans hp⟩
  · rintro x ⟨_, ⟨g, hg, rfl⟩, hval, hD, hgrad⟩
    obtain ⟨hv, hd, hp⟩ := kinD_trial_ae_eq g
    exact ⟨_, ⟨g, hg, rfl⟩, hval.trans hv.symm, hD.trans hd.symm, hgrad.trans hp.symm⟩

/-- Taking the closed linear span preserves the graph equality. -/
theorem relaxedGraph_kinD_eq (C : Set (Conf → ℝ)) :
    relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (kinD.trials C)) =
      relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials C)) := by
  rw [trialGraph_kinD_eq]

theorem graphTrials_kinD_eq (C : Set (Conf → ℝ)) :
    graphTrials palmLaw GinInst.νs (kinD.trials C) =
      graphTrials palmLaw GinInst.νs (GinInst.kin.trials C) := by
  unfold graphTrials
  rw [relaxedGraph_kinD_eq]

/-- Restrict a fixed lower bound through an inclusion of matched triples in the same Hilbert space. -/
theorem posAt_of_trialGraph_subset {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {ν : Measure Ω} {νs : Measure Ωs} {T U : Set (Trial Ω Ωs)} {d₀ : ℝ}
    (hmatched : trialGraph ν νs T ⊆ trialGraph ν νs U)
    (hU : PosAt ν νs (graphTrials ν νs U) d₀) :
    PosAt ν νs (graphTrials ν νs T) d₀ := by
  intro e he t ht
  apply hU e he t
  obtain ⟨x, hx, rfl⟩ := ht
  exact ⟨x, Submodule.topologicalClosure_mono (Submodule.span_mono hmatched) hx, rfl⟩

/-- O-TRANSFER-W: the same supplied positive witness works on the physical distinct and sector
graphs, and packages the guarded physical sector contract. -/
theorem transferW {d₀ : ℝ} (h_d : 0 < d₀)
    (hD : PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (kinD.trials Cdist)) d₀) :
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Cdist)) d₀ ∧
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)) d₀ ∧
    StaticPositiveDiffusionGuarded palmLaw GinInst.νs GinInst.kin Csector := by
  have hdist : PosAt palmLaw GinInst.νs
      (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Cdist)) d₀ := by
    simpa only [graphTrials_kinD_eq] using hD
  have hsub : trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector) ⊆
      trialGraph palmLaw GinInst.νs (GinInst.kin.trials Cdist) := by
    rintro x ⟨_, ⟨g, hg, rfl⟩, h⟩
    exact ⟨_, ⟨g, Csector_subset_Cdist hg, rfl⟩, h⟩
  have hsector := posAt_of_trialGraph_subset hsub hdist
  exact ⟨hdist, hsector, fun _ hg => guard_kin_Csector hg, d₀, h_d, hsector⟩

end

end Ginibre.Core
