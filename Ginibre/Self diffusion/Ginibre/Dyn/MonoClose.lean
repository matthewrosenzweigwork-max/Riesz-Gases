import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

















namespace Ginibre.Dyn.MonoClose

open Filter Topology Set MeasureTheory
open scoped ENNReal

section Forms

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Sequential (graph) closability test for a function `q` on the core `C`: whenever `c k → 0` in
`H` and `q (c k - c l) → 0` as `k, l → ∞`, then `q (c k) → 0`. -/
def SeqClosable (C : Submodule ℝ H) (q : C → ℝ) : Prop :=
  ∀ c : ℕ → C, Tendsto (fun k => (c k : H)) atTop (𝓝 0) →
    Tendsto (fun kl : ℕ × ℕ => q (c kl.1 - c kl.2)) atTop (𝓝 0) →
    Tendsto (fun k => q (c k)) atTop (𝓝 0)

private theorem tendsto_zero_of_forall_le {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, u k ≤ ε) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  linarith [hN k hk]

private theorem tendsto_sq_iff {ι : Type*} {L : Filter ι} {u : ι → ℝ} (h0 : ∀ k, 0 ≤ u k) :
    Tendsto (fun k => u k ^ 2) L (𝓝 0) ↔ Tendsto u L (𝓝 0) := by
  constructor
  · intro h
    have := (Real.continuous_sqrt.tendsto 0).comp h
    simpa [Function.comp_def, Real.sqrt_sq (h0 _)] using this
  · intro h
    simpa using h.pow 2

/-- Supremum step (no monotonicity needed): squared seminorms `q n = (p n)²` on the core, each
sequentially closable, with finite supremum on the core: the supremum `q = ⨆ n, q n` is
sequentially closable. -/
theorem seqClosable_iSup_sq (C : Submodule ℝ H) (p : ℕ → Seminorm ℝ C)
    (hbdd : ∀ c, BddAbove (range fun n => p n c ^ 2))
    (hcl : ∀ n, SeqClosable C fun c => p n c ^ 2) :
    SeqClosable C fun c => ⨆ n, p n c ^ 2 := by
  intro c hc hcauchy
  have hle : ∀ n x, p n x ^ 2 ≤ ⨆ m, p m x ^ 2 := fun n x => le_ciSup (hbdd x) n
  have hQ0 : ∀ x, 0 ≤ ⨆ m, p m x ^ 2 := fun x => (sq_nonneg _).trans (hle 0 x)
  -- each `p n (c l)` tends to zero
  have hpn : ∀ n, Tendsto (fun l => p n (c l)) atTop (𝓝 0) := by
    intro n
    have h1 : Tendsto (fun kl : ℕ × ℕ => p n (c kl.1 - c kl.2) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun kl => hle n _) hcauchy
    exact (tendsto_sq_iff (fun _ => apply_nonneg _ _)).1 (hcl n c hc h1)
  refine tendsto_zero_of_forall_le (fun k => hQ0 _) fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hcauchy).2 ε hε)
  rw [eventually_atTop]
  refine ⟨N.1 ⊔ N.2, fun k hk => ciSup_le fun n => ?_⟩
  have hbound : ∀ l ≥ N.1 ⊔ N.2, p n (c k) ≤ √ε + p n (c l) := by
    intro l hl
    have hkl : (⨆ m, p m (c k - c l) ^ 2) < ε :=
      hN (k, l) ⟨le_trans le_sup_left hk, le_trans le_sup_right hl⟩
    have h2 : p n (c k - c l) ≤ √ε :=
      (Real.le_sqrt (apply_nonneg _ _) hε.le).2 ((hle n _).trans hkl.le)
    calc p n (c k) = p n ((c k - c l) + c l) := by rw [sub_add_cancel]
      _ ≤ p n (c k - c l) + p n (c l) := map_add_le_add _ _ _
      _ ≤ √ε + p n (c l) := by linarith
  have hlim : p n (c k) ≤ √ε := by
    have ht : Tendsto (fun l => √ε + p n (c l)) atTop (𝓝 (√ε)) := by
      simpa using (hpn n).const_add √ε
    exact ge_of_tendsto ht (eventually_atTop.2 ⟨_, hbound⟩)
  exact (Real.le_sqrt (apply_nonneg _ _) hε.le).1 hlim

/-- **Monotone step of M10.6 (quadratic-form version).** Nondecreasing squared seminorms
`q n = (p n)²` on the core, each sequentially closable, with `q = ⨆ n, q n` finite on the core:
`q` is sequentially closable. (Monotonicity is not used by the proof.) -/
theorem seqClosable_iSup_sq_of_monotone (C : Submodule ℝ H) (p : ℕ → Seminorm ℝ C)
    (_hmono : ∀ c, Monotone fun n => p n c)
    (hbdd : ∀ c, BddAbove (range fun n => p n c ^ 2))
    (hcl : ∀ n, SeqClosable C fun c => p n c ^ 2) :
    SeqClosable C fun c => ⨆ n, p n c ^ 2 :=
  seqClosable_iSup_sq C p hbdd hcl

/-- The seminorm `x ↦ √(B x x)` of a nonnegative symmetric bilinear form. -/
noncomputable def bilinSeminorm {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : LinearMap.BilinForm ℝ M) (h0 : ∀ x, 0 ≤ B x x) (hs : LinearMap.IsSymm B) :
    Seminorm ℝ M :=
  Seminorm.of (fun x => √(B x x))
    (fun x y => by
      have hcs := B.apply_sq_le_of_symm h0 hs x y
      have hxy : B x y ≤ √(B x x) * √(B y y) := by
        rw [← Real.sqrt_mul (h0 x)]
        exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
      have hyx : B y x = B x y := hs.eq y x
      rw [Real.sqrt_le_left (by positivity)]
      have e : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
        simp only [map_add, LinearMap.add_apply, hyx]; ring
      rw [e, add_sq, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 y)]
      nlinarith)
    (fun a x => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs])

theorem bilinSeminorm_sq {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : LinearMap.BilinForm ℝ M) (h0 : ∀ x, 0 ≤ B x x) (hs : LinearMap.IsSymm B) (x : M) :
    bilinSeminorm B h0 hs x ^ 2 = B x x :=
  Real.sq_sqrt (h0 x)

/-- **Monotone step of M10.6 (symmetric bilinear-form version).** Nonnegative symmetric
bilinear forms `B n` on the core, nondecreasing in `n`, each with sequentially closable quadratic
form `c ↦ B n c c`, and with `q c = ⨆ n, B n c c` finite on the core: `q` is sequentially
closable. -/
theorem seqClosable_iSup_bilin (C : Submodule ℝ H) (B : ℕ → LinearMap.BilinForm ℝ C)
    (h0 : ∀ n c, 0 ≤ B n c c) (hs : ∀ n, LinearMap.IsSymm (B n))
    (_hmono : ∀ c, Monotone fun n => B n c c)
    (hbdd : ∀ c, BddAbove (range fun n => B n c c))
    (hcl : ∀ n, SeqClosable C fun c => B n c c) :
    SeqClosable C fun c => ⨆ n, B n c c := by
  have h := seqClosable_iSup_sq C (fun n => bilinSeminorm (B n) (h0 n) (hs n))
    (by simpa only [bilinSeminorm_sq] using hbdd) (by simpa only [bilinSeminorm_sq] using hcl)
  simpa only [bilinSeminorm_sq] using h

end Forms

section Operators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A closable operator `⟨C, T⟩` (into a complete space) gives a sequentially closable
energy `‖T ·‖²`. -/
theorem seqClosable_of_isClosable [CompleteSpace K] (C : Submodule ℝ H) (T : C →ₗ[ℝ] K)
    (hT : (LinearPMap.mk C T : H →ₗ.[ℝ] K).IsClosable) :
    SeqClosable C fun c => ‖T c‖ ^ 2 := by
  intro c hc hcauchy
  obtain ⟨f', hf'⟩ := hT
  have hdist : Tendsto (fun kl : ℕ × ℕ => dist (T (c kl.1)) (T (c kl.2))) atTop (𝓝 0) := by
    have h := (tendsto_sq_iff (L := atTop) (u := fun kl : ℕ × ℕ => ‖T (c kl.1 - c kl.2)‖)
      (fun _ => norm_nonneg _)).1 hcauchy
    simpa [dist_eq_norm, map_sub] using h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    ((cauchySeq_iff_tendsto_dist_atTop_0 (u := fun k => T (c k))).2 hdist)
  have hmem : ((0 : H), y) ∈ (LinearPMap.mk C T : H →ₗ.[ℝ] K).graph.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto (hc.prodMk_nhds hy) (Eventually.of_forall fun k => ?_)
    exact (LinearPMap.mem_graph_iff _).2 ⟨c k, rfl, rfl⟩
  rw [hf'] at hmem
  have hy0 : y = 0 := f'.graph_fst_eq_zero_snd hmem rfl
  subst hy0
  simpa using (hy.norm).pow 2

/-- Vertical-kernel criterion (repair F7): if `‖T ·‖²` is sequentially closable then the
operator `⟨C, T⟩` is closable; its closure is `graph.topologicalClosure.toLinearPMap`. -/
theorem isClosable_of_seqClosable (C : Submodule ℝ H) (T : C →ₗ[ℝ] K)
    (hT : SeqClosable C fun c => ‖T c‖ ^ 2) :
    (LinearPMap.mk C T : H →ₗ.[ℝ] K).IsClosable := by
  set g := (LinearPMap.mk C T : H →ₗ.[ℝ] K).graph.topologicalClosure
  have hv : ∀ {x : H × K} (_hx : x ∈ g) (_hx' : x.fst = 0), x.snd = 0 := by
    rintro ⟨x, y⟩ hx (rfl : x = 0)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    have hu' : ∀ k, ∃ d : C, (d : H) = (u k).1 ∧ T d = (u k).2 := fun k =>
      (LinearPMap.mem_graph_iff _).1 (hu k)
    choose c hc1 hc2 using hu'
    have hc : Tendsto (fun k => (c k : H)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ← hc1] using (continuous_fst.tendsto _).comp hlim
    have hTc : Tendsto (fun k => T (c k)) atTop (𝓝 y) := by
      simpa [Function.comp_def, ← hc2] using (continuous_snd.tendsto _).comp hlim
    have hcauchy : Tendsto (fun kl : ℕ × ℕ => ‖T (c kl.1 - c kl.2)‖ ^ 2) atTop (𝓝 0) := by
      have h := cauchySeq_iff_tendsto_dist_atTop_0.1 hTc.cauchySeq
      have h2 := h.pow 2
      simpa [dist_eq_norm, map_sub] using h2
    have h0 := (tendsto_sq_iff (fun _ => norm_nonneg _)).1 (hT c hc hcauchy)
    have h0' : Tendsto (fun k => T (c k)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 h0
    exact tendsto_nhds_unique hTc h0'
  exact ⟨g.toLinearPMap, (g.toLinearPMap_graph_eq fun x hx hx' => hv hx hx').symm⟩

/-- Closability of `⟨C, T⟩` is equivalent to sequential closability of `‖T ·‖²`
(target complete). -/
theorem isClosable_iff_seqClosable [CompleteSpace K] (C : Submodule ℝ H) (T : C →ₗ[ℝ] K) :
    (LinearPMap.mk C T : H →ₗ.[ℝ] K).IsClosable ↔ SeqClosable C fun c => ‖T c‖ ^ 2 :=
  ⟨seqClosable_of_isClosable C T, isClosable_of_seqClosable C T⟩

/-- **Monotone step of M10.6 (operator-graph version).** Operators `T n : C → K n` into complete
spaces, each closable as a `LinearPMap` with domain `C`, with `‖T n c‖` nondecreasing in `n`, and
an operator `T∞ : C → K∞` with `‖T∞ c‖² = sup_n ‖T n c‖²` (as a least upper bound). Then
`⟨C, T∞⟩` is closable. -/
theorem isClosable_of_monotone (C : Submodule ℝ H) {K' : ℕ → Type*}
    [∀ n, NormedAddCommGroup (K' n)] [∀ n, NormedSpace ℝ (K' n)] [∀ n, CompleteSpace (K' n)]
    (T : ∀ n, C →ₗ[ℝ] K' n) (Tinf : C →ₗ[ℝ] K)
    (_hmono : ∀ c, Monotone fun n => ‖T n c‖)
    (hcl : ∀ n, (LinearPMap.mk C (T n) : H →ₗ.[ℝ] K' n).IsClosable)
    (hsup : ∀ c, IsLUB (range fun n => ‖T n c‖ ^ 2) (‖Tinf c‖ ^ 2)) :
    (LinearPMap.mk C Tinf : H →ₗ.[ℝ] K).IsClosable := by
  let p : ℕ → Seminorm ℝ C := fun n => (normSeminorm ℝ (K' n)).comp (T n)
  have hp : ∀ n c, p n c = ‖T n c‖ := fun n c => rfl
  have hbdd : ∀ c, BddAbove (range fun n => p n c ^ 2) := fun c => by
    simpa only [hp] using (hsup c).bddAbove
  have hcl' : ∀ n, SeqClosable C fun c => p n c ^ 2 := fun n => by
    simpa only [hp] using seqClosable_of_isClosable C (T n) (hcl n)
  have h := seqClosable_iSup_sq C p hbdd hcl'
  have heq : (fun c => ⨆ n, p n c ^ 2) = fun c => ‖Tinf c‖ ^ 2 := by
    funext c
    simpa only [hp] using (hsup c).ciSup_eq
  rw [heq] at h
  exact isClosable_of_seqClosable C Tinf h

end Operators

section MeasureMono

variable {α : Type*} [MeasurableSpace α]

/-- **Monotone convergence in the measure (repair F5).** If `m n` is a nondecreasing sequence of
measures with `μ s = ⨆ n, m n s` on measurable sets, then `∫⁻ f dμ = ⨆ n, ∫⁻ f d(m n)` for every
measurable `f ≥ 0`. -/
theorem lintegral_eq_iSup_of_monotone_measure {m : ℕ → Measure α} {μ : Measure α}
    (hmono : Monotone m) (hsup : ∀ s, MeasurableSet s → μ s = ⨆ n, m n s)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂μ = ⨆ n, ∫⁻ a, f a ∂(m n) := by
  have hs : ∀ φ : SimpleFunc α ℝ≥0∞, φ.lintegral μ = ⨆ n, φ.lintegral (m n) := by
    intro φ
    simp only [SimpleFunc.lintegral]
    rw [← ENNReal.finsetSum_iSup_of_monotone]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsup _ (φ.measurableSet_preimage _), ENNReal.mul_iSup]
    · intro x i j hij
      exact mul_le_mul_right (hmono hij _) _
  simp_rw [lintegral_eq_iSup_eapprox_lintegral hf, hs]
  exact iSup_comm

/-- Tendsto form of `lintegral_eq_iSup_of_monotone_measure`. -/
theorem tendsto_lintegral_of_monotone_measure {m : ℕ → Measure α} {μ : Measure α}
    (hmono : Monotone m) (hsup : ∀ s, MeasurableSet s → μ s = ⨆ n, m n s)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun n => ∫⁻ a, f a ∂(m n)) atTop (𝓝 (∫⁻ a, f a ∂μ)) := by
  rw [lintegral_eq_iSup_of_monotone_measure hmono hsup hf]
  exact tendsto_atTop_iSup fun i j hij => lintegral_mono' (hmono hij) le_rfl

end MeasureMono

end Ginibre.Dyn.MonoClose
