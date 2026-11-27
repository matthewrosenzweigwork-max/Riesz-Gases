import Ginibre.Dirichlet.QCRepresentatives

/-! Pointwise operations, order and Borel exceptional sets for quasi-continuous functions. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

theorem capNest_univ : F.IsCapNest (fun _ => (univ : Set X)) := by
  refine ⟨monotone_const, fun _ => isClosed_univ, ?_⟩
  simpa only [compl_univ, F.cap_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

theorem quasiContinuous_of_continuous {f : X → ℝ} (hf : Continuous f) :
    F.QuasiContinuous f :=
  ⟨_, F.capNest_univ, fun _ => hf.continuousOn⟩

theorem QuasiContinuous.const (c : ℝ) : F.QuasiContinuous (fun _ : X => c) :=
  F.quasiContinuous_of_continuous continuous_const

/-- Pointwise binary operations can use the intersection of the two capacity nests. -/
private theorem quasiContinuous_binary (hD : F.IsDirichlet) {f g w : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g)
    (hw : ∀ {s : Set X}, ContinuousOn f s → ContinuousOn g s → ContinuousOn w s) :
    F.QuasiContinuous w := by
  obtain ⟨K, hK, hfc⟩ := hf
  obtain ⟨L, hL, hgc⟩ := hg
  exact ⟨fun n => K n ∩ L n, F.capNest_inter hD hK hL,
    fun n => hw ((hfc n).mono inter_subset_left) ((hgc n).mono inter_subset_right)⟩

theorem QuasiContinuous.add (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) :
    F.QuasiContinuous (f + g) :=
  F.quasiContinuous_binary hD hf hg fun hfc hgc => hfc.add hgc

theorem QuasiContinuous.smul {f : X → ℝ} (hf : F.QuasiContinuous f) (c : ℝ) :
    F.QuasiContinuous (c • f) := by
  obtain ⟨K, hK, hcont⟩ := hf
  exact ⟨K, hK, fun n => (hcont n).const_smul c⟩

theorem QuasiContinuous.neg {f : X → ℝ} (hf : F.QuasiContinuous f) :
    F.QuasiContinuous (-f) :=
  QuasiContinuous.comp_continuous F hf continuous_neg

theorem QuasiContinuous.mul (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) :
    F.QuasiContinuous (f * g) :=
  F.quasiContinuous_binary hD hf hg fun hfc hgc => hfc.mul hgc

theorem QuasiContinuous.max (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) :
    F.QuasiContinuous (fun x => max (f x) (g x)) :=
  F.quasiContinuous_binary hD hf hg fun hfc hgc =>
    (continuous_fst.max continuous_snd).comp_continuousOn (hfc.prodMk hgc)

theorem QuasiContinuous.min (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) :
    F.QuasiContinuous (fun x => min (f x) (g x)) :=
  F.quasiContinuous_binary hD hf hg fun hfc hgc =>
    (continuous_fst.min continuous_snd).comp_continuousOn (hfc.prodMk hgc)

theorem QuasiContinuous.abs {f : X → ℝ} (hf : F.QuasiContinuous f) :
    F.QuasiContinuous (fun x => |f x|) :=
  QuasiContinuous.comp_continuous F hf continuous_abs

/-- An a.e. inequality between two quasi-continuous functions holds quasi-everywhere. -/
theorem QuasiContinuous.le_qe (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g)
    (hle : ∀ᵐ x ∂μ, f x ≤ g x) :
    F.cap {x | g x < f x} = 0 := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (g - f) x := hle.mono fun _ hx => sub_nonneg.mpr hx
  simpa only [Pi.sub_apply, sub_neg] using
    F.quasiContinuous_nonneg_qe hD (QuasiContinuous.sub F hD hg hf) hnonneg

/-- Transfer an essential absolute bound to the same bound outside a polar set. -/
theorem QuasiContinuous.abs_le_qe (hD : F.IsDirichlet) {f : X → ℝ}
    (hf : F.QuasiContinuous f) {M : ℝ} (hbound : ∀ᵐ x ∂μ, |f x| ≤ M) :
    F.cap {x | M < |f x|} = 0 :=
  QuasiContinuous.le_qe F hD (QuasiContinuous.abs F hf) (QuasiContinuous.const F M) hbound

/-- The form-norm subsequence convergence holds outside a single Borel polar set. -/
theorem exists_borel_qe_tendsto_subseq [BorelSpace X] (hD : F.IsDirichlet)
    {u : ℕ → D} {v : D} (hu : Tendsto u atTop (𝓝 v))
    {g : ℕ → X → ℝ} {f : X → ℝ}
    (hg : ∀ n, F.QuasiContinuous (g n)) (hf : F.QuasiContinuous f)
    (hgu : ∀ n, F.incl (u n) =ᵐ[μ] g n) (hfv : F.incl v =ᵐ[μ] f) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧
        ∀ x ∉ N, Tendsto (fun j => g (k j) x) atTop (𝓝 (f x)) := by
  obtain ⟨k, hmono, hcap⟩ := F.exists_qe_tendsto_subseq hD hu hg hf hgu hfv
  obtain ⟨N, hN, hsub, hNcap⟩ := F.exists_borel_polar_superset hcap
  exact ⟨k, hmono, N, hN, hNcap, fun x hx => not_not.mp fun h => hx (hsub h)⟩

/-- When the given measurable space is Borel, an IsQRep is Borel measurable. -/
theorem IsQRep.borelMeasurable [BorelSpace X] {v : Lp ℝ 2 μ} {g : X → ℝ}
    (hg : F.IsQRep v g) : @Measurable X ℝ (borel X) (borel ℝ) g := by
  rw [← BorelSpace.measurable_eq (α := X), ← BorelSpace.measurable_eq (α := ℝ)]
  exact hg.1

end Ginibre.Dirichlet.ClosedForm
