import Ginibre.Dirichlet.RegularRepresentation

/-! Quasi-continuous versions of the variational resolvent of a regular closed form. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

/-- A continuous real transformation preserves the capacity nest of a representative. -/
theorem QuasiContinuous.comp_continuous {u : X → ℝ} (hu : F.QuasiContinuous u)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : F.QuasiContinuous (φ ∘ u) := by
  obtain ⟨K, hK, hcont⟩ := hu
  exact ⟨K, hK, fun n => hφ.comp_continuousOn (hcont n)⟩

/-- An almost-everywhere nonnegative quasi-continuous function is nonnegative
quasi-everywhere (the whole-space case of FOT Lemma 2.1.4). -/
theorem quasiContinuous_nonneg_qe (hD : F.IsDirichlet) {u : X → ℝ}
    (hu : F.QuasiContinuous u) (hae : ∀ᵐ x ∂μ, 0 ≤ u x) :
    F.cap {x | u x < 0} = 0 := by
  have hpos : F.QuasiContinuous (fun x => max 0 (u x)) :=
    QuasiContinuous.comp_continuous F hu ((continuous_const (y := (0 : ℝ))).max continuous_id)
  have heq : u =ᵐ[μ] fun x => max 0 (u x) := hae.mono fun _ hx => (max_eq_right hx).symm
  have hnull := F.quasiContinuous_unique hD hu hpos heq
  refine le_antisymm ((F.cap_mono ?_).trans hnull.le) bot_le
  intro x hx
  change u x ≠ max 0 (u x)
  rw [max_eq_left (le_of_lt hx)]
  exact ne_of_lt hx

omit [TopologicalSpace X] in
/-- The P5 value-space resolvent has its variational solution as a domain lift. -/
theorem resolvent_mem_domain (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 μ) :
    F.resolvent a ha f ∈ F.domain :=
  ⟨F.solve a ha f, rfl⟩

section Regular

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- Each domain element of a regular form has a quasi-continuous version, unique
up to a set of zero capacity. -/
theorem exists_quasiContinuous_version_unique_qe (hD : F.IsDirichlet)
    (hreg : F.RegularOnCompact) (v : D) :
    ∃ u : X → ℝ, F.QuasiContinuous u ∧ F.incl v =ᵐ[μ] u ∧
      ∀ w : X → ℝ, F.QuasiContinuous w → F.incl v =ᵐ[μ] w →
        F.cap {x | u x ≠ w x} = 0 := by
  obtain ⟨u, hu, hrep⟩ := F.exists_quasiContinuous_version hD hreg.1 v
  exact ⟨u, hu, hrep, fun w hw hwrep =>
    F.quasiContinuous_unique hD hu hw (hrep.symm.trans hwrep)⟩

/-- A resolvent of any L² datum has a quasi-continuous version, unique quasi-everywhere. -/
theorem exists_quasiContinuous_resolvent (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 μ) :
    ∃ u : X → ℝ, F.QuasiContinuous u ∧ F.resolvent a ha f =ᵐ[μ] u ∧
      ∀ w : X → ℝ, F.QuasiContinuous w → F.resolvent a ha f =ᵐ[μ] w →
        F.cap {x | u x ≠ w x} = 0 :=
  F.exists_quasiContinuous_version_unique_qe hD hreg (F.solve a ha f)

end Regular

/-- For unit-box data, both sub-Markov bounds hold off one capacity-zero set,
for every quasi-continuous version of the resolvent. -/
theorem quasiContinuous_resolvent_unitBox_qe (hD : F.IsDirichlet) {a : ℝ} (ha : 0 < a)
    {f : Lp ℝ 2 μ} (hf : f ∈ unitBox μ) {u : X → ℝ}
    (hu : F.QuasiContinuous u) (hrep : F.resolvent a ha f =ᵐ[μ] u) :
    F.cap {x | ¬ (0 ≤ u x ∧ a * u x ≤ 1)} = 0 := by
  have hbox : ∀ᵐ x ∂μ, a * u x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [F.normalized_resolvent_subMarkov hD ha hf,
      Lp.coeFn_smul a (F.resolvent a ha f), hrep] with x hx hsmul hval
    simpa only [hsmul, Pi.smul_apply, smul_eq_mul, hval] using hx
  have hl := F.quasiContinuous_nonneg_qe hD hu
    (hbox.mono fun _ hx => nonneg_of_mul_nonneg_right hx.1 ha)
  have hqc : F.QuasiContinuous (fun x => 1 - a * u x) :=
    QuasiContinuous.comp_continuous F hu (continuous_const.sub (continuous_const.mul continuous_id))
  have hr := F.quasiContinuous_nonneg_qe hD hqc
    (hbox.mono fun _ hx => sub_nonneg.mpr hx.2)
  have hsub : {x | ¬ (0 ≤ u x ∧ a * u x ≤ 1)} ⊆
      {x | u x < 0} ∪ {x | 1 - a * u x < 0} := by
    intro x hx
    change u x < 0 ∨ 1 - a * u x < 0
    rcases not_and_or.mp hx with h | h
    · exact Or.inl (lt_of_not_ge h)
    · exact Or.inr (sub_neg.mpr (lt_of_not_ge h))
  refine le_antisymm ((F.cap_mono hsub).trans ((F.cap_union_le hD _ _).trans_eq ?_)) bot_le
  rw [hl, hr, add_zero]

/-- The unit-box bounds beyond the exceptional set can be requested with the version itself. -/
theorem exists_quasiContinuous_resolvent_unitBox [CompactSpace X] [OpensMeasurableSpace X]
    (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) {a : ℝ} (ha : 0 < a)
    {f : Lp ℝ 2 μ} (hf : f ∈ unitBox μ) :
    ∃ u : X → ℝ, F.QuasiContinuous u ∧ F.resolvent a ha f =ᵐ[μ] u ∧
      F.cap {x | ¬ (0 ≤ u x ∧ a * u x ≤ 1)} = 0 := by
  obtain ⟨u, hu, hrep, _⟩ := F.exists_quasiContinuous_resolvent hD hreg a ha f
  exact ⟨u, hu, hrep, F.quasiContinuous_resolvent_unitBox_qe hD ha hf hu hrep⟩

/-- On a finite measure space, any bounded measurable datum has an L² lift to which
the quasi-continuous resolvent theorem applies. -/
theorem exists_quasiContinuous_resolvent_of_bounded [CompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (a : ℝ) (ha : 0 < a) {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∃ g : Lp ℝ 2 μ, (⇑g) =ᵐ[μ] f ∧
      ∃ u : X → ℝ, F.QuasiContinuous u ∧ F.resolvent a ha g =ᵐ[μ] u := by
  have hLp : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall hM)
  obtain ⟨u, hu, hrep, _⟩ := F.exists_quasiContinuous_resolvent hD hreg a ha (hLp.toLp f)
  exact ⟨hLp.toLp f, hLp.coeFn_toLp, u, hu, hrep⟩

/-- In particular, the normalized resolvent of the constant one is at most one
quasi-everywhere. -/
theorem quasiContinuous_resolvent_one_le_qe [IsFiniteMeasure μ] (hD : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) {u : X → ℝ} (hu : F.QuasiContinuous u)
    (hrep : F.resolvent a ha ((memLp_const (1 : ℝ)).toLp (1 : X → ℝ)) =ᵐ[μ] u) :
    F.cap {x | 1 < a * u x} = 0 := by
  let one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (1 : X → ℝ)
  have hone : one ∈ unitBox μ :=
    (MemLp.coeFn_toLp (memLp_const (1 : ℝ))).mono fun x hx => by
      change one x = 1 at hx
      change one x ∈ Icc (0 : ℝ) 1
      rw [hx]
      exact ⟨zero_le_one, le_rfl⟩
  have hnull := F.quasiContinuous_resolvent_unitBox_qe hD ha hone hu hrep
  refine le_antisymm ((F.cap_mono ?_).trans hnull.le) bot_le
  intro x hx h
  exact (not_le_of_gt hx) h.2

end Ginibre.Dirichlet.ClosedForm
