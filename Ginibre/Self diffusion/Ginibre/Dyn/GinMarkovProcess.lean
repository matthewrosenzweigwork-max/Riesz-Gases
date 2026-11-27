import Ginibre.Dirichlet.OrdinaryMarkov
import Ginibre.Dyn.GinRationalSkeleton

/-! P7b-2a on the compact regular representation. The endpoint gives the
càdlàg path law, ordinary Markov property, and fixed-time almost-everywhere row
identification (plain association in the sense of the specification). Strong
Markov, quasi-left-continuity, the Hunt property, and proper Dirichlet-form
association belong to P7b-2b. Transport to configuration space belongs to P8. -/

noncomputable section

namespace Ginibre.Dyn.GinMarkovProcess

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
open Ginibre.Dirichlet Ginibre.Dirichlet.ClosedForm
open CadlagExtension (Raw Paths)
open OrdinaryMarkov (eval constPath past)
open RationalSkeleton (Skeleton)
open Ginibre.Dyn.ConfQRAssembly
open Ginibre.Dyn.ConfQuasiRegular (supportMeasure)

section Realization

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} (G : ClosedForm (Lp ℝ 2 m) D) (J : G.AnalyticKernels)
  {N : Set Z} (reg : KernelRegularity.Data G J N)

/-- The P7b-2a realization contract on the given rational skeleton. -/
structure Realization (S : Skeleton G J reg) where
  Y : Set Z
  borel : MeasurableSet Y
  subset : Y ⊆ reg.safe
  fullCap : G.cap Yᶜ = 0
  event : Set (Raw Z)
  event_borel : MeasurableSet event
  full_event : ∀ x ∈ Y, ∀ᵐ w ∂(S.law x), w ∈ event
  contained : ∀ w ∈ event, ∀ n : ℕ, ∃ k, ∀ q : ℚ≥0, q ≤ n → w q ∈ reg.Fk k
  regularize : Raw Z → Paths Z
  meas : Measurable regularize
  agree : ∀ w ∈ event, ∀ q : ℚ≥0, eval (q : ℝ≥0) (regularize w) = w q
  stays : ∀ w ∈ event, ∀ t, eval t (regularize w) ∈ Y
  leftIn : ∀ w ∈ event, ∀ t : ℝ≥0, 0 < t → ∃ z ∈ Y,
    Tendsto (regularize w).val (𝓝[<] t) (𝓝 z)
  rational_right : ∀ w ∈ event, ∀ t : ℝ≥0,
    Tendsto w (comap (fun q : ℚ≥0 => (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (eval t (regularize w)))
  law : Kernel Z (Paths Z)
  prob : IsMarkovKernel law
  row : ∀ x ∈ Y, law x = (S.law x).map regularize
  trap : ∀ x ∉ Y, law x = Measure.dirac (constPath x)
  normal : ∀ x, ∀ᵐ w ∂(law x), eval 0 w = x
  markov : ∀ x (t s : ℝ≥0) (A : Set (Paths Z)), @MeasurableSet _ (past t) A →
    ∀ B : Set Z, MeasurableSet B →
      law x (A ∩ (eval (t+s) ⁻¹' B)) =
        ∫⁻ w in A, ((law (eval t w)).map (eval s)) B ∂(law x)
  rational_row : ∀ x ∈ Y, ∀ q : ℚ≥0, (law x).map (eval (q : ℝ≥0)) = J.p (q : ℝ≥0) x
  fixed_real : ∀ t : ℝ≥0, ∀ᵐ x ∂m, (law x).map (eval t) = J.p t x

variable {G J reg} {S : Skeleton G J reg}

namespace Realization

variable (R : Realization G J reg S)

/-- The real-time kernels derived from the path law. -/
def transition (t : ℝ≥0) : Kernel Z Z := R.law.map (eval t)

theorem transition_apply (x : Z) (t : ℝ≥0) :
    R.transition t x = (R.law x).map (eval t) :=
  Kernel.map_apply _ (OrdinaryMarkov.measurable_eval t) x

instance transition_markov (t : ℝ≥0) : IsMarkovKernel (R.transition t) := by
  let _ := R.prob
  exact Kernel.IsMarkovKernel.map R.law (OrdinaryMarkov.measurable_eval t)

theorem transition_zero : R.transition 0 = Kernel.id := by
  apply Kernel.ext
  intro x
  rw [R.transition_apply, Kernel.id_apply]
  have h : (R.law x).map (eval 0) = (R.law x).map (fun _ => x) :=
    Measure.map_congr (R.normal x)
  have _ := R.prob
  rw [h, Measure.map_const, measure_univ, one_smul]

/-- Chapman–Kolmogorov at all nonnegative real times for the derived kernels. -/
theorem transition_add (t s : ℝ≥0) : R.transition (t+s) = R.transition s ∘ₖ R.transition t := by
  ext x B hB
  rw [R.transition_apply, Measure.map_apply (OrdinaryMarkov.measurable_eval _) hB,
    Kernel.comp_apply' _ _ _ hB, R.transition_apply,
    lintegral_map ((R.transition s).measurable_coe hB) (OrdinaryMarkov.measurable_eval t)]
  simpa only [univ_inter, Measure.restrict_univ, R.transition_apply] using
    R.markov x t s univ MeasurableSet.univ B hB

/-- The Borel event on real-time paths whose rational trace belongs to the
chosen raw event. -/
def goodPaths : Set (Paths Z) :=
  (fun (w : Paths Z) (q : ℚ≥0) => eval (q : ℝ≥0) w) ⁻¹' R.event

private theorem measurable_trace :
    Measurable (fun (w : Paths Z) (q : ℚ≥0) => eval (q : ℝ≥0) w) :=
  Measurable.of_eval fun q => OrdinaryMarkov.measurable_eval (q : ℝ≥0)

theorem goodPaths_borel : MeasurableSet R.goodPaths :=
  measurable_trace R.event_borel

theorem event_mass {x : Z} (hx : x ∈ R.Y) : S.law x R.event = 1 := by
  let _ := S.prob
  exact (prob_compl_eq_zero_iff R.event_borel).mp (ae_iff.mp (R.full_event x hx))

theorem goodPaths_mass {x : Z} (hx : x ∈ R.Y) : R.law x R.goodPaths = 1 := by
  rw [R.row x hx, Measure.map_apply R.meas R.goodPaths_borel]
  apply le_antisymm
  · let _ := S.prob
    exact prob_le_one
  · rw [← R.event_mass hx]
    apply measure_mono
    intro w hw
    change (fun q : ℚ≥0 => eval (q : ℝ≥0) (R.regularize w)) ∈ R.event
    rwa [funext (R.agree w hw)]

/-- On the good event the real-time path is determined by its rational trace. -/
theorem goodPaths_stays [T2Space Z] {w : Paths Z} (hw : w ∈ R.goodPaths) (t : ℝ≥0) :
    eval t w ∈ R.Y := by
  let trace : Raw Z := fun q => eval (q : ℝ≥0) w
  have htrace : trace ∈ R.event := hw
  let _ := RationalUpcrossings.right_neBot t
  have h₁ : Tendsto trace (RationalUpcrossings.right t) (𝓝 (eval t w)) :=
    (w.property.1 t).tendsto.comp tendsto_comap
  have h₂ : Tendsto trace (RationalUpcrossings.right t) (𝓝 (eval t (R.regularize trace))) :=
    R.rational_right trace htrace t
  rw [tendsto_nhds_unique h₁ h₂]
  exact R.stays trace htrace t

theorem goodPaths_avoids [T2Space Z] {w : Paths Z} (hw : w ∈ R.goodPaths) (t : ℝ≥0) :
    eval t w ∉ N :=
  reg.avoids (reg.safeSub (R.subset (R.goodPaths_stays hw t)))

/-- The derived rows preserve the refined good set at every real time. -/
theorem transition_invariant [T2Space Z] {x : Z} (hx : x ∈ R.Y) (t : ℝ≥0) :
    R.transition t x R.Yᶜ = 0 := by
  rw [R.transition_apply, Measure.map_apply (OrdinaryMarkov.measurable_eval _) R.borel.compl]
  let _ := R.prob
  exact measure_mono_null (fun w hw hw' => hw (R.goodPaths_stays hw' t))
    ((prob_compl_eq_zero_iff R.goodPaths_borel).mpr (R.goodPaths_mass hx))

end Realization

private def ofExtension [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]
    [IsFiniteMeasure m] (E : OrdinaryMarkov.Extension S) : Realization G J reg S where
  Y := E.Y
  borel := E.borel
  subset := E.subset
  fullCap := E.fullCap
  event := E.event
  event_borel := E.event_borel
  full_event := E.full_event
  contained w hw n := by
    obtain ⟨k, hq, _⟩ := E.contained w hw n
    exact ⟨k, fun q h => hq q (by exact_mod_cast h)⟩
  regularize := E.regularize
  meas := E.meas
  agree := E.agree
  stays := E.stays
  leftIn w hw t ht := by
    obtain ⟨z, hz, _, hl⟩ := E.leftIn w hw t ht
    exact ⟨z, hz, hl⟩
  rational_right := E.rational_right
  law := E.law
  prob := inferInstance
  row := fun _ hx => E.law_on hx
  trap := fun _ hx => E.law_off hx
  normal := E.normal
  markov x t s _ hA _ hB := by
    simpa only [E.transition_apply] using E.markov x t s hA hB
  rational_row _ hx q := by
    simpa only [E.transition_apply] using E.rational_row hx q
  fixed_real t := by
    simpa only [E.transition_apply] using E.fixed_real t

end Realization

/-- The exact conservative Ginibre contract of P7b-2a. Its real-time row
identification is at each fixed time and almost everywhere in the start. -/
def ginSpec : Prop :=
  ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
    let G := ginSupportForm.pushForm c.measurableEmbedding_embed
    ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
      J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
      (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
      (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
      (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
      ∃ reg : KernelRegularity.Data G J N,
        ∃ S : Skeleton G J reg, Nonempty (Realization G J reg S)

/-- On the same witness, the refined start set and raw event are nonempty.
For every good start the raw event and the Borel event on the real-time paths
have probability one. Each path in the latter event stays outside the original
exceptional set at all times. This is the conservative P7b-2a conclusion on the
compact carrier. -/
theorem ginSpec_nonvacuous :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N, ∃ S : Skeleton G J reg,
          ∃ R : Realization G J reg S, R.Y.Nonempty ∧ R.event.Nonempty ∧
            (∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1) ∧
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, _, _⟩ :=
    GinRationalSkeleton.ginSkeleton
  have hrep' := hrep
  obtain ⟨hcpt, hsecond, hmetric, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hrep'
  let _ := hcpt
  let _ := hsecond
  let _ := hmetric
  let _ := hfin
  obtain ⟨E⟩ := OrdinaryMarkov.exists_extension S hD hreg
  let R := ofExtension E
  have hμ : IsProbabilityMeasure (supportMeasure.map c.embed) :=
    (Measure.isProbabilityMeasure_map_iff c.measurableEmbedding_embed.measurable.aemeasurable).2
      inferInstance
  have hY : R.Y.Nonempty := by
    have hnull : supportMeasure.map c.embed R.Yᶜ = 0 :=
      le_antisymm ((ClosedForm.measure_le_cap _ R.Yᶜ).trans R.fullCap.le) bot_le
    have hm : supportMeasure.map c.embed R.Y = 1 :=
      (prob_compl_eq_zero_iff R.borel).mp hnull
    exact Set.nonempty_iff_ne_empty.mpr fun h => by rw [h, measure_empty] at hm; exact zero_ne_one hm
  have hevent : R.event.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    obtain ⟨x, hx⟩ := hY
    have hm := R.event_mass hx
    rw [h, measure_empty] at hm
    exact zero_ne_one hm
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, R, hY, hevent,
    fun _ hy => ⟨R.event_mass hy, R.goodPaths_mass hy⟩,
    fun _ hw t => ⟨R.goodPaths_stays hw t, R.goodPaths_avoids hw t⟩⟩

/-- P7b-2a for Ginibre on its existing compact representation. The endpoint is
the ordinary Markov realization with fixed-time row identification. Strong
Markov, the Hunt property, proper association, and the configuration-space
process are separate obligations. -/
theorem ginSpec_holds : ginSpec := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, R, _⟩ :=
    ginSpec_nonvacuous
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, ⟨R⟩⟩

end Ginibre.Dyn.GinMarkovProcess
