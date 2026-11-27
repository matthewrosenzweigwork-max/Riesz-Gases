import Mathlib























open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GinibreQGLimit

section Order

variable {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **(i), scaled.** Integral order on bounded continuous `ℝ≥0`-valued tests gives measure order. -/
theorem measure_le_smul_of_nonneg_cb_tests {α β : Measure Y} [IsFiniteMeasure α]
    [IsFiniteMeasure β] {R : ℝ≥0∞} (hR : R ≠ ∞)
    (htest : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ y, f y ∂α ≤ R * ∫⁻ y, f y ∂β) :
    α ≤ R • β := by
  have hclosed : ∀ F : Set Y, IsClosed F → α F ≤ R * β F := by
    intro F hF
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF α
    have h2 := ENNReal.Tendsto.const_mul
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF β) (Or.inr hR)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => htest (hF.apprSeq n)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_isClosed_lt_add (μ := α)
    (measure_ne_top _ _) (ε := ε) (by simpa using hε.ne')
  calc α A ≤ α F + ε := hF.le
    _ ≤ R * β F + ε := by gcongr; exact hclosed F hFc
    _ ≤ R * β A + ε := by gcongr

/-- **(i).** `∫ F dα ≤ ∫ F dβ` for all bounded continuous `F ≥ 0` gives `α ≤ β`. -/
theorem measure_le_of_nonneg_cb_tests {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (htest : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ y, f y ∂α ≤ ∫⁻ y, f y ∂β) : α ≤ β := by
  have := measure_le_smul_of_nonneg_cb_tests (α := α) (β := β) (R := 1) ENNReal.one_ne_top
    (fun f => by simpa using htest f)
  simpa using this

omit [TopologicalSpace.PseudoMetrizableSpace Y] in
/-- Real-valued bounded continuous nonnegative tests give the `ℝ≥0`-valued ones. -/
lemma lintegral_le_of_integral_le {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {c : ℝ≥0} (htest : ∀ F : Y →ᵇ ℝ, (∀ y, 0 ≤ F y) →
      ∫ y, F y ∂α ≤ (c : ℝ) * ∫ y, F y ∂β) (f : Y →ᵇ ℝ≥0) :
    ∫⁻ y, f y ∂α ≤ (c : ℝ≥0∞) * ∫⁻ y, f y ∂β := by
  have lip : LipschitzWith 1 ((↑) : ℝ≥0 → ℝ) := NNReal.isometry_coe.lipschitzWith
  set F : Y →ᵇ ℝ := BoundedContinuousFunction.comp _ lip f with hF
  have hFeq : ∀ y, F y = (f y : ℝ) := fun _ => rfl
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hFeq]; exact NNReal.coe_nonneg _
  have key : ∀ μ : Measure Y, IsFiniteMeasure μ →
      ∫⁻ y, f y ∂μ = ENNReal.ofReal (∫ y, F y ∂μ) := by
    intro μ _
    rw [ofReal_integral_eq_lintegral_ofReal (F.integrable μ) (.of_forall hF0)]
    simp [hFeq]
  rw [key α inferInstance, key β inferInstance]
  calc ENNReal.ofReal (∫ y, F y ∂α) ≤ ENNReal.ofReal ((c : ℝ) * ∫ y, F y ∂β) :=
        ENNReal.ofReal_le_ofReal (htest F hF0)
    _ = (c : ℝ≥0∞) * ENNReal.ofReal (∫ y, F y ∂β) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- **(i), real tests.** `∫ F dα ≤ c ∫ F dβ` for all bounded continuous real `F ≥ 0`
gives `α ≤ c • β`. -/
theorem measure_le_smul_of_nonneg_cb_tests_real {α β : Measure Y} [IsFiniteMeasure α]
    [IsFiniteMeasure β] {c : ℝ≥0} (htest : ∀ F : Y →ᵇ ℝ, (∀ y, 0 ≤ F y) →
      ∫ y, F y ∂α ≤ (c : ℝ) * ∫ y, F y ∂β) :
    α ≤ (c : ℝ≥0∞) • β :=
  measure_le_smul_of_nonneg_cb_tests ENNReal.coe_ne_top (lintegral_le_of_integral_le htest)

/-- **(i), two-sided scaled version.** -/
theorem smul_le_le_smul_of_nonneg_cb_tests {J ρ : Measure Y} [IsFiniteMeasure J]
    [IsFiniteMeasure ρ] {c C : ℝ≥0∞} (hc : c ≠ ∞) (hC : C ≠ ∞)
    (hlow : ∀ f : Y →ᵇ ℝ≥0, c * ∫⁻ y, f y ∂ρ ≤ ∫⁻ y, f y ∂J)
    (hup : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ y, f y ∂J ≤ C * ∫⁻ y, f y ∂ρ) :
    c • ρ ≤ J ∧ J ≤ C • ρ := by
  have : IsFiniteMeasure (c • ρ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  refine ⟨measure_le_of_nonneg_cb_tests fun f => ?_, measure_le_smul_of_nonneg_cb_tests hC hup⟩
  rw [lintegral_smul_measure]
  exact hlow f

omit [TopologicalSpace.PseudoMetrizableSpace Y] in
/-- Test inequalities `a ∫ f dα_n ≤ b ∫ f dβ_n` pass to weak limits (for each fixed test). -/
lemma lintegral_le_of_tendsto {αs βs : ℕ → FiniteMeasure Y} {α β : FiniteMeasure Y}
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hα : Tendsto αs atTop (𝓝 α)) (hβ : Tendsto βs atTop (𝓝 β)) (f : Y →ᵇ ℝ≥0)
    (htest : ∀ n, a * ∫⁻ y, f y ∂(αs n : Measure Y) ≤ b * ∫⁻ y, f y ∂(βs n : Measure Y)) :
    a * ∫⁻ y, f y ∂(α : Measure Y) ≤ b * ∫⁻ y, f y ∂(β : Measure Y) := by
  have h1 := ENNReal.Tendsto.const_mul
    ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hα) f) (Or.inr ha)
  have h2 := ENNReal.Tendsto.const_mul
    ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hβ) f) (Or.inr hb)
  exact le_of_tendsto_of_tendsto' h1 h2 htest

/-- **(iii).** If `α_n ⇒ α`, `β_n ⇒ β` and `∫ f dα_n ≤ R ∫ f dβ_n` for all `n` and all bounded
continuous `f ≥ 0`, then `α ≤ R • β`. -/
theorem limit_order_of_tests {αs βs : ℕ → FiniteMeasure Y} {α β : FiniteMeasure Y}
    {R : ℝ≥0∞} (hR : R ≠ ∞) (hα : Tendsto αs atTop (𝓝 α)) (hβ : Tendsto βs atTop (𝓝 β))
    (htest : ∀ n (f : Y →ᵇ ℝ≥0),
      ∫⁻ y, f y ∂(αs n : Measure Y) ≤ R * ∫⁻ y, f y ∂(βs n : Measure Y)) :
    (α : Measure Y) ≤ R • (β : Measure Y) :=
  measure_le_smul_of_nonneg_cb_tests hR fun f => by
    simpa using lintegral_le_of_tendsto ENNReal.one_ne_top hR hα hβ f
      (fun n => by simpa using htest n f)

/-- **(iii), real tests.** -/
theorem limit_order_of_tests_real {αs βs : ℕ → FiniteMeasure Y} {α β : FiniteMeasure Y}
    {c : ℝ≥0} (hα : Tendsto αs atTop (𝓝 α)) (hβ : Tendsto βs atTop (𝓝 β))
    (htest : ∀ n (F : Y →ᵇ ℝ), (∀ y, 0 ≤ F y) →
      ∫ y, F y ∂(αs n : Measure Y) ≤ (c : ℝ) * ∫ y, F y ∂(βs n : Measure Y)) :
    (α : Measure Y) ≤ (c : ℝ≥0∞) • (β : Measure Y) :=
  limit_order_of_tests ENNReal.coe_ne_top hα hβ fun n => lintegral_le_of_integral_le (htest n)

/-- **(iii), two-sided scaled version** (the form of DB1-RR-SPEC (3) ⇒ (4)): if `J_n ⇒ J`,
`ρ_n ⇒ ρ` and `c ∫ f dρ_n ≤ ∫ f dJ_n ≤ C ∫ f dρ_n` for all bounded continuous `f ≥ 0`, then
`c • ρ ≤ J ≤ C • ρ` as measures. -/
theorem limit_two_sided_of_tests {Js ρs : ℕ → FiniteMeasure Y} {J ρ : FiniteMeasure Y}
    {c C : ℝ≥0∞} (hc : c ≠ ∞) (hC : C ≠ ∞) (hJ : Tendsto Js atTop (𝓝 J))
    (hρ : Tendsto ρs atTop (𝓝 ρ))
    (hlow : ∀ n (f : Y →ᵇ ℝ≥0),
      c * ∫⁻ y, f y ∂(ρs n : Measure Y) ≤ ∫⁻ y, f y ∂(Js n : Measure Y))
    (hup : ∀ n (f : Y →ᵇ ℝ≥0),
      ∫⁻ y, f y ∂(Js n : Measure Y) ≤ C * ∫⁻ y, f y ∂(ρs n : Measure Y)) :
    c • (ρ : Measure Y) ≤ (J : Measure Y) ∧ (J : Measure Y) ≤ C • (ρ : Measure Y) :=
  smul_le_le_smul_of_nonneg_cb_tests hc hC
    (fun f => by
      have h := lintegral_le_of_tendsto hc ENNReal.one_ne_top hρ hJ f
        (fun n => by simpa using hlow n f)
      simpa using h)
    (fun f => by
      have h := lintegral_le_of_tendsto ENNReal.one_ne_top hC hJ hρ f
        (fun n => by simpa using hup n f)
      simpa using h)

end Order

section Marginal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **(ii), marginal.** Weak convergence on `X × Y` implies weak convergence of the first
marginals (`(J.map Prod.fst : Measure X) = (J : Measure (X × Y)).fst`). -/
theorem tendsto_map_fst_of_tendsto [SecondCountableTopologyEither X Y]
    {Js : ℕ → FiniteMeasure (X × Y)} {J : FiniteMeasure (X × Y)}
    (hJ : Tendsto Js atTop (𝓝 J)) :
    Tendsto (fun n => (Js n).map Prod.fst) atTop (𝓝 (J.map Prod.fst)) :=
  FiniteMeasure.tendsto_map_of_tendsto_of_continuous Js J hJ continuous_fst

omit [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [BorelSpace Y] in
lemma toMeasure_map_fst (J : FiniteMeasure (X × Y)) :
    ((J.map Prod.fst : FiniteMeasure X) : Measure X) = (J : Measure (X × Y)).fst := by
  rw [FiniteMeasure.toMeasure_map]; rfl

/-- **(ii), product with a fixed finite measure.** If `λ_n ⇒ λ` on `X` and `W` is a fixed finite
measure on a second-countable `Y`, then `λ_n ⊗ W ⇒ λ ⊗ W`. -/
theorem tendsto_prod_fixed [FirstCountableTopology X] [SecondCountableTopology Y]
    {lams : ℕ → FiniteMeasure X}
    {lam : FiniteMeasure X} (W : FiniteMeasure Y) (hlam : Tendsto lams atTop (𝓝 lam)) :
    Tendsto (fun n => (lams n).prod W) atTop (𝓝 (lam.prod W)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  set g : X → ℝ := fun x => ∫ y, F (x, y) ∂(W : Measure Y) with hg
  have hgc : Continuous g := by
    refine continuous_of_dominated (bound := fun _ => ‖F‖) (fun x => ?_) (fun x => ?_)
      (integrable_const _) (.of_forall fun y => ?_)
    · exact (F.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    · exact .of_forall fun y => F.norm_coe_le_norm _
    · exact F.continuous.comp (Continuous.prodMk_left y)
  have hgb : ∀ x, ‖g x‖ ≤ ‖F‖ * (W : Measure Y).real univ := fun x =>
    norm_integral_le_of_norm_le_const (.of_forall fun y => F.norm_coe_le_norm _)
  set G : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hgb with hG
  have hfub : ∀ μ : FiniteMeasure X, ∫ p, F p ∂((μ.prod W : FiniteMeasure (X × Y)) : Measure _)
      = ∫ x, G x ∂(μ : Measure X) := by
    intro μ
    rw [FiniteMeasure.toMeasure_prod, integral_prod _ (F.integrable _)]
    rfl
  simp_rw [hfub]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlam) G

end Marginal

section Extract

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E] [T2Space E]

/-- **Prokhorov extraction for finite measures.** A sequence of finite measures with uniformly
bounded mass and uniformly tight has a weakly convergent subsequence. (Proof: masses converge
along a subsequence; if the limit mass is `0` the measures tend to `0`; otherwise the normalized
probability measures form a tight set, Prokhorov plus metrizability of `ProbabilityMeasure E`
give a convergent subsequence, and `μ = mass • normalize` is continuous.) -/
theorem exists_subseq_tendsto_of_tight {μs : ℕ → FiniteMeasure E} {C : ℝ≥0}
    (hmass : ∀ n, (μs n).mass ≤ C)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, (μs n : Measure E) Kᶜ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : FiniteMeasure E, Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨m, -, φ1, hφ1, hm⟩ := tendsto_subseq_of_bounded (x := fun n => (μs n).mass)
    (Metric.isBounded_Icc (0 : ℝ≥0) C) (fun n => ⟨zero_le, hmass n⟩)
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨φ1, hφ1, 0, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm⟩
  have hmpos : 0 < m := pos_iff_ne_zero.2 hm0
  have hm2 : 0 < m / 2 := half_pos hmpos
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hm.eventually (lt_mem_nhds (half_lt_self hmpos)))
  have hlow : ∀ j, m / 2 < (μs (φ1 (j + j0))).mass := fun j => hj0 _ (Nat.le_add_left _ _)
  have hne : ∀ j, μs (φ1 (j + j0)) ≠ 0 := by
    intro j h
    have := hlow j
    rw [h, FiniteMeasure.zero_mass] at this
    exact (not_lt.2 zero_le) this
  have : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    apply hne 0
    ext s hs
    simp [Set.eq_empty_of_isEmpty s]
  set ν : ℕ → ProbabilityMeasure E := fun j => (μs (φ1 (j + j0))).normalize with hν
  have htν : IsTightMeasureSet
      {((P : ProbabilityMeasure E) : Measure E) | P ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hpos : 0 < ε * ((m / 2 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.mul_pos hε.ne' (by exact_mod_cast hm2.ne')
    obtain ⟨K, hK, hKb⟩ := htight _ hpos
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simp only [hν]
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (hne j), Measure.coe_nnreal_smul_apply]
    have hinv : (μs (φ1 (j + j0))).mass⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ hm2 (hlow j).le
    calc (((μs (φ1 (j + j0))).mass⁻¹ : ℝ≥0) : ℝ≥0∞) * (μs (φ1 (j + j0)) : Measure E) Kᶜ
        ≤ ((m / 2)⁻¹ : ℝ≥0) * (ε * ((m / 2 : ℝ≥0) : ℝ≥0∞)) := by
          gcongr
          exact hKb _
      _ = ε := by
          rw [ENNReal.coe_inv hm2.ne', mul_comm ε, ← mul_assoc,
            ENNReal.inv_mul_cancel (by exact_mod_cast hm2.ne') ENNReal.coe_ne_top, one_mul]
  have hcomp := isCompact_closure_of_isTightMeasureSet htν
  obtain ⟨P, -, φ2, hφ2, hP⟩ := hcomp.tendsto_subseq (x := ν)
    (fun j => subset_closure ⟨j, rfl⟩)
  refine ⟨fun j => φ1 (φ2 j + j0), hφ1.comp fun a b h => Nat.add_lt_add_right (hφ2 h) _,
    m • P.toFiniteMeasure, ?_⟩
  have hidx : Tendsto (fun j => φ2 j + j0) atTop atTop :=
    (tendsto_add_atTop_nat j0).comp hφ2.tendsto_atTop
  have hmass' : Tendsto (fun j => (μs (φ1 (φ2 j + j0))).mass) atTop (𝓝 m) :=
    hm.comp hidx
  have hnorm : Tendsto (fun j => (ν (φ2 j)).toFiniteMeasure) atTop
      (𝓝 P.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto P).comp hP
  refine (hmass'.smul hnorm).congr fun j => ?_
  exact (FiniteMeasure.self_eq_mass_smul_normalize (μs (φ1 (φ2 j + j0)))).symm

end Extract

section Diagonal

/-- **Cantor diagonal.** If for every level `k` every subsequence has a further subsequence along
which `x · k` converges, then one strictly increasing `φ` makes `x (φ j) k` converge for every
`k`. -/
theorem exists_diag_subseq {Z : Type*} [TopologicalSpace Z] (x : ℕ → ℕ → Z)
    (hsub : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ a : Z, Tendsto (fun j => x (ψ (χ j)) k) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → Z,
      ∀ k, Tendsto (fun j => x (φ j) k) atTop (𝓝 (a k)) := by
  choose χ hχ a ha using hsub
  let step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k ψ => ⟨ψ.1 ∘ χ k ψ.1 ψ.2, ψ.2.comp (hχ k ψ.1 ψ.2)⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k => Nat.rec (step 0 ⟨id, strictMono_id⟩) (fun k s => step (k + 1) s) k
  let prev : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun k =>
    match k with
    | 0 => ⟨id, strictMono_id⟩
    | k + 1 => seq k
  have hseq : ∀ k, seq k = step k (prev k) := by
    intro k; cases k <;> rfl
  have hlim : ∀ k, Tendsto (fun i => x ((seq k).1 i) k) atTop
      (𝓝 (a k (prev k).1 (prev k).2)) := by
    intro k; rw [hseq k]; exact ha k _ _
  have hrefine : ∀ k j, k ≤ j → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq j).1 = (seq k).1 ∘ ρ := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ j _ ih =>
      obtain ⟨ρ, hρ, hρe⟩ := ih
      refine ⟨ρ ∘ χ (j + 1) (seq j).1 (seq j).2, hρ.comp (hχ _ _ _), ?_⟩
      show (seq j).1 ∘ χ (j + 1) (seq j).1 (seq j).2 = _
      funext i
      exact congrFun hρe _
  choose ρ hρ hρe using hrefine
  refine ⟨fun j => (seq j).1 j, strictMono_nat_of_lt_succ fun j => ?_,
    fun k => a k (prev k).1 (prev k).2, fun k => ?_⟩
  · show (seq j).1 j < (seq j).1 (χ (j + 1) (seq j).1 (seq j).2 (j + 1))
    exact (seq j).2 (lt_of_lt_of_le (Nat.lt_succ_self j) ((hχ _ _ _).id_le _))
  · rw [← tendsto_add_atTop_iff_nat k]
    set θ : ℕ → ℕ := fun j => ρ k (j + k) (Nat.le_add_left k j) (j + k) with hθ
    have hθt : Tendsto θ atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) tendsto_id
      exact (Nat.le_add_right j k).trans ((hρ _ _ _).id_le _)
    refine ((hlim k).comp hθt).congr fun j => ?_
    show x ((seq k).1 (ρ k (j + k) _ (j + k))) k = x ((seq (j + k)).1 (j + k)) k
    rw [hρe k (j + k) (Nat.le_add_left k j)]
    rfl

end Diagonal

section DiagExtract

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E] [T2Space E]

/-- **(iv).** A doubly indexed family `J n k` of finite measures with mass `≤ C` and uniformly
tight (simultaneously in `n, k`) has one strictly increasing `φ` and limits `Jlim k` with
`J (φ j) k ⇒ Jlim k` for every `k`. -/
theorem exists_diag_tendsto (J : ℕ → ℕ → FiniteMeasure E) {C : ℝ≥0}
    (hmass : ∀ n k, (J n k).mass ≤ C)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ n k, (J n k : Measure E) Kᶜ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Jlim : ℕ → FiniteMeasure E,
      ∀ k, Tendsto (fun j => J (φ j) k) atTop (𝓝 (Jlim k)) := by
  refine exists_diag_subseq J fun k ψ _ => ?_
  obtain ⟨χ, hχ, μ, hμ⟩ := exists_subseq_tendsto_of_tight (μs := fun n => J (ψ n) k)
    (fun n => hmass _ _) (fun ε hε => by
      obtain ⟨K, hK, hb⟩ := htight ε hε
      exact ⟨K, hK, fun n => hb _ _⟩)
  exact ⟨χ, hχ, μ, hμ⟩

/-- **(iv), dominated form.** If `J n k ≤ Jbar n` as measures, `(Jbar n)` has mass `≤ C` and is a
tight set, then the conclusion of `exists_diag_tendsto` holds. -/
theorem exists_diag_tendsto_of_le (J : ℕ → ℕ → FiniteMeasure E) (Jbar : ℕ → FiniteMeasure E)
    {C : ℝ≥0} (hle : ∀ n k, (J n k : Measure E) ≤ (Jbar n : Measure E))
    (hmass : ∀ n, (Jbar n).mass ≤ C)
    (htight : IsTightMeasureSet (range fun n => (Jbar n : Measure E))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Jlim : ℕ → FiniteMeasure E,
      ∀ k, Tendsto (fun j => J (φ j) k) atTop (𝓝 (Jlim k)) := by
  refine exists_diag_tendsto J (C := C) (fun n k => ?_) (fun ε hε => ?_)
  · have h1 : ((J n k).mass : ℝ≥0∞) ≤ (Jbar n).mass := by
      rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      exact hle n k univ
    exact (ENNReal.coe_le_coe.1 h1).trans (hmass n)
  · obtain ⟨K, hK, hb⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight) ε hε
    exact ⟨K, hK, fun n k => (hle n k _).trans (hb _ ⟨n, rfl⟩)⟩

end DiagExtract

section PolishTight

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- On a Polish space, a weakly convergent sequence of finite measures is a tight set. (Feeds the
tightness hypothesis of `exists_diag_tendsto_of_le` from `J_N ⇒ J`.) -/
theorem isTightMeasureSet_range_of_tendsto {μs : ℕ → FiniteMeasure E} {μ : FiniteMeasure E}
    (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μs n : Measure E)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  suffices H : ∃ K : Set E, IsCompact K ∧ ∀ n, μs n Kᶜ ≤ δ by
    obtain ⟨K, hK, hb⟩ := H
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (ENNReal.coe_le_coe.2 (hb n)).trans hδε.le
  have tail : ∃ N : ℕ, ∃ K : Set E, IsCompact K ∧ ∀ n, N ≤ n → μs n Kᶜ ≤ δ := by
    by_cases hμ : μ = 0
    · subst hμ
      have hm := h.mass
      rw [FiniteMeasure.zero_mass] at hm
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.eventually (gt_mem_nhds (by exact_mod_cast hδ0)))
      refine ⟨N, ∅, isCompact_empty, fun n hn => ?_⟩
      rw [compl_empty]
      exact (hN n hn).le
    · have : Nonempty E := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        apply hμ
        ext s hs
        simp [Set.eq_empty_of_isEmpty s]
      have hP := FiniteMeasure.tendsto_normalize_of_tendsto h hμ
      obtain ⟨M, hM⟩ := h.mass.bddAbove_range
      have hcpt := hP.isCompact_insert_range
      have hcl : IsCompact (closure (range fun n => (μs n).normalize)) :=
        hcpt.of_isClosed_subset isClosed_closure
          (closure_minimal (subset_insert _ _) hcpt.isClosed)
      have htP := isTightMeasureSet_of_isCompact_closure hcl
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htP
      have hM1 : (0 : ℝ≥0) < M + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
      obtain ⟨K, hK, hb⟩ := htP ((δ / (M + 1) : ℝ≥0) : ℝ≥0∞)
        (by exact_mod_cast div_pos (by exact_mod_cast hδ0) hM1)
      refine ⟨0, K, hK, fun n _ => ?_⟩
      have hbn : (μs n).normalize Kᶜ ≤ δ / (M + 1) := by
        have := hb _ ⟨_, ⟨n, rfl⟩, rfl⟩
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at this
        exact_mod_cast this
      have hmn : (μs n).mass ≤ M + 1 := (hM ⟨n, rfl⟩).trans (le_add_of_nonneg_right zero_le)
      rw [FiniteMeasure.self_eq_mass_mul_normalize]
      calc (μs n).mass * (μs n).normalize Kᶜ ≤ (M + 1) * (δ / (M + 1)) := by gcongr
        _ = δ := mul_div_cancel₀ _ hM1.ne'
  obtain ⟨N, K0, hK0, hb0⟩ := tail
  have head : ∀ n, ∃ K : Set E, IsCompact K ∧ μs n Kᶜ ≤ δ := by
    intro n
    have ht := (isTightMeasureSet_singleton (μ := (μs n : Measure E)))
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
    obtain ⟨K, hK, hb⟩ := ht δ (by exact_mod_cast hδ0)
    refine ⟨K, hK, ?_⟩
    have := hb _ rfl
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at this
    exact_mod_cast this
  choose Kh hKh hbh using head
  refine ⟨K0 ∪ ⋃ n ∈ Finset.range N, Kh n,
    hK0.union ((Finset.range N).isCompact_biUnion fun n _ => hKh n), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact ((μs n).apply_mono (compl_subset_compl.2 subset_union_left)).trans (hb0 n hn)
  · refine ((μs n).apply_mono (compl_subset_compl.2 ?_)).trans (hbh n)
    refine subset_union_of_subset_right ?_ _
    exact subset_biUnion_of_mem (u := Kh) (Finset.mem_range.2 (not_le.1 hn))

end PolishTight

end GinibreQGLimit
