import Ginibre.Dirichlet.DomainAlgebra
import Ginibre.Dirichlet.EquilibriumPotential
import Ginibre.Dirichlet.NestRefine

/-! The least rational test algebra and the preliminary nest for the given kernel family. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm.TestAlgebra

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D) (J : F.AnalyticKernels)

def oneRate : PositiveRate := ⟨1, one_pos⟩

/-- Pointwise integration against the transition kernel at a positive rational time. -/
def P (q : PositiveRat) (f : X → ℝ) : X → ℝ := act (J.p (ratTime q)) f

/-- Pointwise integration against the rate-one resolvent kernel. -/
def R (f : X → ℝ) : X → ℝ := act (J.r oneRate) f

/-- Bounded actual Borel quasi-continuous representatives of form vectors. -/
def inCore (f : X → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ ∃ u : D, F.IsQRep (F.incl u) f

/-- FOT (H.1)–(H.3), with rational scalars and the two pointwise kernel actions. -/
def seedClosed (B : Set C(X, ℝ)) (e : ℕ → X → ℝ) (A : Set (X → ℝ)) : Prop :=
  (∀ b ∈ B, (b : X → ℝ) ∈ A) ∧ (∀ n, e n ∈ A) ∧
  (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A ∧ f * g ∈ A) ∧
  (∀ (q : ℚ) f, f ∈ A → (q : ℝ) • f ∈ A) ∧
  (∀ q f, f ∈ A → P F J q f ∈ A) ∧ (∀ f, f ∈ A → R F J f ∈ A)

private def stage (B : Set C(X, ℝ)) (e : ℕ → X → ℝ) : ℕ → Set (X → ℝ)
  | 0 => ((fun b : C(X, ℝ) => (b : X → ℝ)) '' B) ∪ range e
  | n + 1 =>
    let A := stage B e n
    A ∪ (image2 (· + ·) A A ∪ (image2 (· * ·) A A ∪
      (image2 (fun (q : ℚ) (f : X → ℝ) => (q : ℝ) • f) univ A ∪
        (image2 (P F J) univ A ∪ R F J '' A))))

private theorem stage_mono (B : Set C(X, ℝ)) (e : ℕ → X → ℝ) :
    Monotone (stage F J B e) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem stage_countable {B : Set C(X, ℝ)} (hB : B.Countable) (e : ℕ → X → ℝ) :
    ∀ n, (stage F J B e n).Countable
  | 0 => (hB.image _).union (countable_range _)
  | n + 1 =>
    let h := stage_countable hB e n
    h.union ((h.image2 h _).union ((h.image2 h _).union
      ((countable_univ.image2 h _).union ((countable_univ.image2 h _).union (h.image _)))))

private theorem stage_subset {B : Set C(X, ℝ)} {e : ℕ → X → ℝ} {A : Set (X → ℝ)}
    (h : seedClosed F J B e A) : ∀ n, stage F J B e n ⊆ A
  | 0 => by
    rintro _ (⟨b, hb, rfl⟩ | ⟨n, rfl⟩)
    · exact h.1 b hb
    · exact h.2.1 n
  | n + 1 => by
    have ih := stage_subset h n
    rcases h with ⟨_, _, hprod, hsmul, hp, hr⟩
    rintro _ (hf | (⟨f, hf, g, hg, rfl⟩ | (⟨f, hf, g, hg, rfl⟩ |
      (⟨q, _, f, hf, rfl⟩ | (⟨q, _, f, hf, rfl⟩ | ⟨f, hf, rfl⟩)))))
    · exact ih hf
    · exact (hprod f (ih hf) g (ih hg)).1
    · exact (hprod f (ih hf) g (ih hg)).2
    · exact hsmul q f (ih hf)
    · exact hp q f (ih hf)
    · exact hr f (ih hf)

/-- Least pointwise closure of the two seed families. -/
theorem exists_least_seedClosed {B : Set C(X, ℝ)} (hB : B.Countable) (e : ℕ → X → ℝ) :
    ∃ H : Set (X → ℝ), H.Countable ∧ seedClosed F J B e H ∧
      ∀ A, seedClosed F J B e A → H ⊆ A := by
  let H := ⋃ n, stage F J B e n
  have memH (n : ℕ) {f : X → ℝ} (hf : f ∈ stage F J B e n) : f ∈ H :=
    mem_iUnion.mpr ⟨n, hf⟩
  refine ⟨H, countable_iUnion (stage_countable F J hB e), ?_, ?_⟩
  · refine ⟨fun b hb => memH 0 (Or.inl (mem_image_of_mem _ hb)),
      fun n => memH 0 (Or.inr (mem_range_self n)), ?_, ?_, ?_, ?_⟩
    · intro f hf g hg
      obtain ⟨n, hn⟩ := mem_iUnion.mp hf
      obtain ⟨m, hm⟩ := mem_iUnion.mp hg
      have hn' := stage_mono F J B e (le_max_left n m) hn
      have hm' := stage_mono F J B e (le_max_right n m) hm
      exact ⟨memH (max n m + 1) (Or.inr (Or.inl (mem_image2_of_mem hn' hm'))),
        memH (max n m + 1) (Or.inr (Or.inr (Or.inl (mem_image2_of_mem hn' hm'))))⟩
    · intro q f hf
      obtain ⟨n, hn⟩ := mem_iUnion.mp hf
      exact memH (n+1) (Or.inr (Or.inr (Or.inr (Or.inl (mem_image2_of_mem (mem_univ q) hn)))))
    · intro q f hf
      obtain ⟨n, hn⟩ := mem_iUnion.mp hf
      exact memH (n+1) (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (mem_image2_of_mem (mem_univ q) hn))))))
    · intro f hf
      obtain ⟨n, hn⟩ := mem_iUnion.mp hf
      exact memH (n+1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem _ hn))))))
  · intro A hA f hf
    obtain ⟨n, hn⟩ := mem_iUnion.mp hf
    exact stage_subset F J hA n hn

section Core

variable [IsFiniteMeasure μ]

omit [TopologicalSpace X] in
private theorem act_abs_le_of_massLE_one (K : Kernel X X) [IsFiniteKernel K]
    (hK : massLE K 1) {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    ∀ x, |act K f x| ≤ C := by
  intro x
  have h := norm_integral_le_of_norm_le_const (μ := K x) (f := f)
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hf y)
  have hm : (K x).real univ ≤ 1 := by
    change ((K x) univ).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hK x)
  exact h.trans (mul_le_of_le_one_right hC hm)

omit [IsFiniteMeasure μ] in
private theorem inCore_add (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : inCore F f) (hg : inCore F g) : inCore F (f + g) := by
  obtain ⟨⟨C, hC⟩, u, hu⟩ := hf
  obtain ⟨⟨E, hE⟩, v, hv⟩ := hg
  refine ⟨⟨C + E, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hC x) (hE x))⟩,
    u + v, hu.1.add hv.1, QuasiContinuous.add F hD hu.2.1 hv.2.1, ?_⟩
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (hu.2.2.add hv.2.2)

private theorem inCore_mul (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : inCore F f) (hg : inCore F g) : inCore F (f * g) := by
  obtain ⟨⟨C, hC⟩, u, hu⟩ := hf
  obtain ⟨⟨E, hE⟩, v, hv⟩ := hg
  obtain ⟨w, hw⟩ := F.exists_incl_ae_mul hD hu.2.2 hv.2.2
    ⟨C, .of_forall hC⟩ ⟨E, .of_forall hE⟩
  refine ⟨⟨C * E, fun x => ?_⟩, w, hu.1.mul hv.1, QuasiContinuous.mul F hD hu.2.1 hv.2.1, hw⟩
  change |f x * g x| ≤ C * E
  rw [abs_mul]
  exact mul_le_mul (hC x) (hE x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

omit [IsFiniteMeasure μ] in
private theorem inCore_smul (q : ℚ) {f : X → ℝ} (hf : inCore F f) :
    inCore F ((q : ℝ) • f) := by
  obtain ⟨⟨C, hC⟩, u, hu⟩ := hf
  refine ⟨⟨|(q : ℝ)| * C, fun x => ?_⟩, (q : ℝ) • u,
    hu.1.const_smul _, QuasiContinuous.smul F hu.2.1 _, ?_⟩
  · change |(q : ℝ) * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  · rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hu.2.2.const_smul _)

private theorem inCore_P (q : PositiveRat) {f : X → ℝ} (hf : inCore F f) :
    inCore F (P F J q f) := by
  obtain ⟨⟨C, hC⟩, u, hu⟩ := hf
  have hfLp : MemLp f 2 μ := MemLp.of_bound hu.1.aestronglyMeasurable C
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hq : 0 < ratTime q := (ratRate q).property
  obtain ⟨L, hL, _⟩ := F.semigroup_smoothing (ratTime q) hq
  have hre := J.p_rep _ hq f hu.1 ⟨C, hC⟩ hfLp
  refine ⟨⟨max C 0, act_abs_le_of_massLE_one (J.p (ratTime q)) (J.p_mass _) (le_max_right _ _)
    (fun x => (hC x).trans (le_max_left _ _))⟩, L (hfLp.toLp f), ?_⟩
  have he : F.incl (L (hfLp.toLp f)) = F.semigroup (ratTime q) (hfLp.toLp f) :=
    DFunLike.congr_fun hL (hfLp.toLp f)
  rw [he]
  exact hre

private theorem inCore_R {f : X → ℝ} (hf : inCore F f) : inCore F (R F J f) := by
  obtain ⟨⟨C, hC⟩, u, hu⟩ := hf
  have hfLp : MemLp f 2 μ := MemLp.of_bound hu.1.aestronglyMeasurable C
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hone : massLE (J.r oneRate) 1 := by
    simpa [oneRate] using J.r_mass oneRate
  exact ⟨⟨max C 0, act_abs_le_of_massLE_one (J.r oneRate) hone (le_max_right _ _)
    (fun x => (hC x).trans (le_max_left _ _))⟩,
    F.solve oneRate.val oneRate.property (hfLp.toLp f), J.r_rep _ f hu.1 ⟨C, hC⟩ hfLp⟩

/-- Every member of the least pointwise closure is a bounded domain representative. -/
theorem exists_test_algebra (hD : F.IsDirichlet) {B : Set C(X, ℝ)} (hB : B.Countable)
    (hBcore : ∀ b ∈ B, inCore F (b : X → ℝ)) (e : ℕ → X → ℝ)
    (he : ∀ n, inCore F (e n)) :
    ∃ H : Set (X → ℝ), H.Countable ∧ seedClosed F J B e H ∧
      (∀ A, seedClosed F J B e A → H ⊆ A) ∧ ∀ f ∈ H, inCore F f := by
  obtain ⟨H, hc, hs, hl⟩ := exists_least_seedClosed F J hB e
  refine ⟨H, hc, hs, hl, hl {f | inCore F f} ?_⟩
  exact ⟨hBcore, he, fun _ hf _ hg => ⟨inCore_add F hD hf hg, inCore_mul F hD hf hg⟩,
    fun q _ hf => inCore_smul F q hf, fun q _ hf => inCore_P F J q hf, fun _ hf => inCore_R F J hf⟩

end Core

section Seeds

variable [CompactSpace X] [BorelSpace X]

/-- The equilibrium seeds for exactly the windows of the supplied domain-seed witness. -/
theorem exists_equilibrium_seeds (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (S : F.DomainSeeds) :
    ∃ (pot : ℕ → D) (e : ℕ → X → ℝ),
      (∀ n, F.IsEquilibriumPotential (S.base n) (pot n)) ∧
      (∀ n, F.IsQRep (F.incl (pot n)) (e n)) ∧
      (∀ n x, e n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, F.cap {x | x ∈ S.base n ∧ e n x ≠ 1} = 0) ∧
      ∀ n, inCore F (e n) := by
  choose pot e hpot hre hbox heq using
    fun n => F.exists_equilibriumPotential_qrep hD hreg (S.baseOpen n)
  exact ⟨pot, e, hpot, hre, hbox, heq, fun n =>
    ⟨⟨1, fun x => (abs_of_nonneg (hbox n x).1).trans_le (hbox n x).2⟩, pot n, hre n⟩⟩

private theorem continuous_seed_inCore (S : F.DomainSeeds) {b : C(X, ℝ)} (hb : b ∈ S.B) :
    inCore F (b : X → ℝ) := by
  obtain ⟨u, hu⟩ := S.Bdom b hb
  exact ⟨⟨‖b‖, fun x => by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm x⟩,
    u, b.continuous.measurable, F.quasiContinuous_of_continuous b.continuous, hu⟩

theorem exists_test_algebra_of_domain_seeds [IsFiniteMeasure μ] (hD : F.IsDirichlet)
    (S : F.DomainSeeds) (e : ℕ → X → ℝ) (he : ∀ n, inCore F (e n)) :
    ∃ H : Set (X → ℝ), H.Countable ∧ seedClosed F J S.B e H ∧
      (∀ A, seedClosed F J S.B e A → H ⊆ A) ∧ ∀ f ∈ H, inCore F f :=
  exists_test_algebra F J hD S.Bcount (fun _ => continuous_seed_inCore F S) e he

/-- The given domain seeds discharge the two seed-set hypotheses of NestRefine. -/
theorem exists_preliminary_nest_of_domain_seeds [SecondCountableTopology X] [IsFiniteMeasure μ]
    (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) (S : F.DomainSeeds) :
    ∃ F₀ : ℕ → Set X, F.IsCapNest F₀ ∧ F.IsENest F₀ ∧
      (∀ n, IsCompact (F₀ n) ∧ (μ.restrict (F₀ n)).support = F₀ n) ∧
      ∀ n (b : C(X, ℝ)), ContinuousOn (R F J b) (F₀ n) ∧
        ∀ q : PositiveRat, ContinuousOn (P F J q b) (F₀ n) :=
  J.exists_preliminary_nest F hD hreg S.Bcount S.Bdense


theorem exists_test_algebra_and_preliminary_nest [SecondCountableTopology X] [IsFiniteMeasure μ]
    (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) (S : F.DomainSeeds)
    (e : ℕ → X → ℝ) (he : ∀ n, inCore F (e n)) :
    ∃ (H : Set (X → ℝ)) (F₀ : ℕ → Set X),
      H.Countable ∧ seedClosed F J S.B e H ∧
      (∀ A, seedClosed F J S.B e A → H ⊆ A) ∧ (∀ f ∈ H, inCore F f) ∧
      F.IsCapNest F₀ ∧ F.IsENest F₀ ∧
      (∀ n, IsCompact (F₀ n) ∧ (μ.restrict (F₀ n)).support = F₀ n) ∧
      ∀ n (b : C(X, ℝ)), ContinuousOn (R F J b) (F₀ n) ∧
        ∀ q : PositiveRat, ContinuousOn (P F J q b) (F₀ n) := by
  obtain ⟨H, hc, ha, hl, heH⟩ := exists_test_algebra_of_domain_seeds F J hD S e he
  obtain ⟨F₀, hF₀⟩ := exists_preliminary_nest_of_domain_seeds F J hD hreg S
  exact ⟨H, F₀, hc, ha, hl, heH, hF₀⟩

end Seeds

/-- The seed functions already separate points, hence so does any family containing them. -/
theorem separates_of_seedClosed [CompactSpace X] [MetrizableSpace X]
    (S : F.DomainSeeds) {e : ℕ → X → ℝ} {H : Set (X → ℝ)}
    (h : seedClosed F J S.B e H) {x y : X} (hxy : x ≠ y) :
    ∃ f ∈ H, f x ≠ f y := by
  obtain ⟨b, hb, he⟩ := S.separates_points F hxy
  exact ⟨b, h.1 b hb, he⟩

private def seedClosed.subalgebra {B : Set C(X, ℝ)} {e : ℕ → X → ℝ} {H : Set (X → ℝ)}
    (h : seedClosed F J B e H) (h₁ : (1 : C(X, ℝ)) ∈ B) : Subalgebra ℚ (X → ℝ) where
  carrier := H
  one_mem' := h.1 1 h₁
  zero_mem' := by
    have hone : (1 : X → ℝ) ∈ H := h.1 1 h₁
    simpa using h.2.2.2.1 (0 : ℚ) _ hone
  add_mem' hf hg := (h.2.2.1 _ hf _ hg).1
  mul_mem' hf hg := (h.2.2.1 _ hf _ hg).2
  algebraMap_mem' q := by
    have hone : (1 : X → ℝ) ∈ H := h.1 1 h₁
    have he : algebraMap ℚ (X → ℝ) q = (q : ℝ) • (1 : X → ℝ) := by
      ext x
      simp
    rw [he]
    exact h.2.2.2.1 q _ hone

/-- The rational algebra generated by the rate-one images of the continuous and equilibrium
seeds is contained in every seed-closed family containing the constant one. -/
theorem adjoin_resolvent_seeds_subset {B : Set C(X, ℝ)} {e : ℕ → X → ℝ} {H : Set (X → ℝ)}
    (h : seedClosed F J B e H) (h₁ : (1 : C(X, ℝ)) ∈ B) :
    (Algebra.adjoin ℚ (((fun b : C(X, ℝ) => R F J b) '' B) ∪ R F J '' range e) :
      Set (X → ℝ)) ⊆ H := by
  change _ ⊆ (seedClosed.subalgebra F J h h₁ : Set (X → ℝ))
  apply Algebra.adjoin_le
  rintro _ (⟨b, hb, rfl⟩ | ⟨_, ⟨n, rfl⟩, rfl⟩)
  · exact h.2.2.2.2.2 _ (h.1 b hb)
  · exact h.2.2.2.2.2 _ (h.2.1 n)

end Ginibre.Dirichlet.ClosedForm.TestAlgebra
