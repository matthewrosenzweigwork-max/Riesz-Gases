import Ginibre.Dirichlet.TestAlgebra
import Ginibre.Dirichlet.RightLimits

/-! Regular nest and pointwise rational kernel laws on the given regular representation. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm.KernelRegularity

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal
open Ginibre.Dirichlet.ClosedForm.TestAlgebra

variable {Z D : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} (G : ClosedForm (Lp ℝ 2 m) D) (J : G.AnalyticKernels)

def sepOn (Y : Set Z) (A : Set (Z → ℝ)) :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∃ f ∈ A, f x ≠ f y

structure Data (N : Set Z) where
  base : ℕ → Set Z
  baseOpen : ∀ n, IsOpen (base n)
  basis : IsTopologicalBasis (range base)
  emptyWindow : ∅ ∈ range base
  unionWindow : ∀ i j, base i ∪ base j ∈ range base
  B : Set C(Z,ℝ)
  Bcount : B.Countable
  Bdense : Dense B
  Bdom : ∀ b ∈ B, ∃ u : D, G.incl u =ᵐ[m] (b : Z → ℝ)
  Bone : (1 : C(Z,ℝ)) ∈ B
  Babs : ∀ b ∈ B, ∃ c ∈ B, ∀ x, c x = |b x|
  Badd : ∀ b ∈ B, ∀ c ∈ B, b+c ∈ B
  Bsmul : ∀ (q : ℚ) b, b ∈ B → (q : ℝ) • b ∈ B
  pot : ℕ → D
  e : ℕ → Z → ℝ
  admiss : ∀ n, pot n ∈ G.admissible (base n)
  minimizes : ∀ n, G.cap (base n) = ENNReal.ofReal (‖pot n‖ ^ 2)
  obstacle : ∀ n (v : D), (∀ᵐ x ∂m, x ∈ base n → 0 ≤ G.incl v x) →
    0 ≤ inner ℝ (pot n) v
  erep : ∀ n, G.IsQRep (G.incl (pot n)) (e n)
  box : ∀ n x, e n x ∈ Icc (0:ℝ) 1
  H : Set (Z → ℝ)
  count : H.Countable
  alg : seedClosed G J B e H
  least : ∀ A, seedClosed G J B e A → H ⊆ A
  energy : ∀ f ∈ H, inCore G f
  F0 : ℕ → Set Z
  Fk : ℕ → Set Z
  preCap : G.IsCapNest F0
  preRegular : ∀ k, (m.restrict (F0 k)).support = F0 k
  preCont : ∀ k (b : C(Z,ℝ)), ContinuousOn (R G J b) (F0 k) ∧
    ∀ t, ContinuousOn (P G J t b) (F0 k)
  refines : ∀ k, Fk k ⊆ F0 k
  compact : ∀ k, IsCompact (Fk k)
  capNest : G.IsCapNest Fk
  eNest : G.IsENest Fk
  mRegular : ∀ k, (m.restrict (Fk k)).support = Fk k
  cont : ∀ k f, f ∈ H → ContinuousOn f (Fk k)
  avoids : (⋃ k, Fk k) ⊆ Nᶜ
  eqOn : ∀ n x, x ∈ base n → x ∈ ⋃ k, Fk k → e n x = 1
  orderOn : ∀ i j, base i ⊆ base j → ∀ x ∈ ⋃ k, Fk k, e i x ≤ e j x
  excessive : ∀ (t : PositiveRat) i x, x ∈ ⋃ k, Fk k →
    Real.exp (-(t.val : ℝ)) * P G J t (e i) x ≤ e i x
  time : ℕ → PositiveRat
  decreasing : StrictAnti time
  zeroLimit : Tendsto (fun k => ((time k).val : ℝ)) atTop (𝓝 0)
  limits : ∀ f ∈ H, ∀ x ∈ ⋃ k, Fk k,
    Tendsto (fun k => P G J (time k) f x) atTop (𝓝 (f x)) ∧
    Tendsto (fun k => rationalSecant J (time k) f x) atTop (𝓝 (f x))
  semigroupOn : ∀ (q s : PositiveRat) f, f ∈ H → ∀ x ∈ ⋃ k, Fk k,
    P G J q (P G J s f) x = act (J.p (ratTime q + ratTime s)) f x
  mixedOn : ∀ (q : PositiveRat) f, f ∈ H → ∀ x ∈ ⋃ k, Fk k,
    P G J q (R G J f) x = R G J (P G J q f) x
  discountOn : ∀ (q : PositiveRat) f, f ∈ H → (∀ y, 0 ≤ f y) → ∀ x ∈ ⋃ k, Fk k,
    Real.exp (-(q.val : ℝ)) * P G J q (R G J f) x ≤ R G J f x
  separation : sepOn (⋃ k, Fk k) H
  resolventSep : sepOn (⋃ k, Fk k) ((R G J) '' H)
  seedResolventSep : sepOn (⋃ k, Fk k) ((fun b : C(Z,ℝ) => R G J b) '' B)
  safe : Set Z
  borel : MeasurableSet safe
  safeSub : safe ⊆ ⋃ k, Fk k
  fullCap : G.cap safeᶜ = 0
  invariant : ∀ x ∈ safe, (∀ q, (J.p (ratTime q)) x safeᶜ = 0) ∧
    ∀ a, (J.r a) x safeᶜ = 0

theorem ratRate_one : ratRate (⟨1, one_pos⟩ : PositiveRat) = oneRate := by
  simp [ratRate, oneRate]

/-- Equality of row integrals on a dense family determines the finite row measures. -/
theorem row_eq_of_dense_tests [CompactSpace Z] [SecondCountableTopology Z] [T2Space Z]
    [MetrizableSpace Z] [BorelSpace Z] (L : Kernel Z Z) [IsFiniteKernel L]
    {B : Set C(Z, ℝ)} (hB : Dense B) {x y : Z}
    (h : ∀ b ∈ B, act L b x = act L b y) : L x = L y := by
  have hc (z : Z) : Continuous (fun b : C(Z, ℝ) => act L b z) := by
    apply (LipschitzWith.of_dist_le_mul (K := L.bound.toNNReal) ?_).continuous
    intro b c
    simpa only [ENNReal.coe_toNNReal_eq_toReal, mul_comm] using dist_act_le L b c z
  have he (b : C(Z, ℝ)) : act L b x = act L b y :=
    (isClosed_eq (hc x) (hc y)).closure_subset_iff.mpr h (hB b)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => he f.toContinuousMap

omit [TopologicalSpace Z] in
private theorem integrable_bounded {ν : Measure Z} [IsFiniteMeasure ν] {f : Z → ℝ}
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f ν := by
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))

omit [TopologicalSpace Z] in
private theorem act_comp (L M : Kernel Z Z) [IsFiniteKernel L] [IsFiniteKernel M]
    {f : Z → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (x : Z) :
    act (M ∘ₖ L) f x = act L (act M f) x :=
  Kernel.integral_comp (integrable_bounded hf hb)

private theorem rational_action_laws {N : Set Z} (hl : J.StrictLaws G N)
    (q s : PositiveRat) {f : Z → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (x : Z) :
    P G J q (P G J s f) x = act (J.p (ratTime q + ratTime s)) f x ∧
    P G J q (R G J f) x = R G J (P G J q f) x ∧
    ((∀ y, 0 ≤ f y) → Real.exp (-(q.val : ℝ)) * P G J q (R G J f) x ≤ R G J f x) := by
  have h := hl.rational x q s ⟨1, one_pos⟩ ⟨1, one_pos⟩
  simp only [ratRate_one] at h
  rcases h with ⟨htrans, _, _, hmix, hdiscount⟩
  refine ⟨?_, ?_, ?_⟩
  · change act (J.p (ratTime q)) (act (J.p (ratTime s)) f) x =
      act (J.p (ratTime q + ratTime s)) f x
    rw [← act_comp _ _ hf hb]
    exact congrArg (fun ν : Measure Z => ∫ z, f z ∂ν) htrans.symm
  · change act (J.p (ratTime q)) (act (J.r oneRate) f) x =
      act (J.r oneRate) (act (J.p (ratTime q)) f) x
    rw [← act_comp _ _ hf hb, ← act_comp (J.r oneRate) _ hf hb]
    exact congrArg (fun ν : Measure Z => ∫ z, f z ∂ν) hmix
  · intro hnonneg
    have hi := integral_mono_measure hdiscount (ae_of_all _ hnonneg)
      (integrable_bounded hf hb)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hi
    have hrate : -oneRate.val * (ratTime q : ℝ) = -(q.val : ℝ) := by
      change -(1 : ℝ) * (q.val : ℝ) = -(q.val : ℝ)
      rw [neg_mul, one_mul]
    rw [hrate] at hi
    change Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) (act (J.r oneRate) f) x ≤
      act (J.r oneRate) f x
    rw [← act_comp _ _ hf hb]
    simpa only [smul_eq_mul, act] using hi

omit [TopologicalSpace Z] in
private theorem kernel_pow_avoids (L : Kernel Z Z) {A : Set Z} (hA : MeasurableSet A)
    (h : ∀ x ∉ A, L x A = 0) (n : ℕ) (x : Z) (hx : x ∉ A) : (L ^ n) x A = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : Kernel Z Z) = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_apply' _ hA]
    simp [hx]
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ hA]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hfull : ∀ᵐ y ∂(L ^ n) x, y ∉ A :=
      ae_iff.mpr (show (L ^ n) x Aᶜᶜ = 0 by simpa only [compl_compl] using ih)
    exact hfull.mono fun y hy => h y hy

/-- A polar seed can be enlarged to a Borel polar set avoided at every positive
rational time and every positive real resolvent rate from its complement. -/
theorem exists_invariant_good_set [BorelSpace Z] [IsFiniteMeasure m]
    (hD : G.IsDirichlet) {N Y : Set Z} (hl : J.StrictLaws G N) (hY : G.cap Yᶜ = 0) :
    ∃ S : Set Z, MeasurableSet S ∧ S ⊆ Y ∧ G.cap Sᶜ = 0 ∧
      ∀ x ∈ S, (∀ q, (J.p (ratTime q)) x Sᶜ = 0) ∧ ∀ a, (J.r a) x Sᶜ = 0 := by
  obtain ⟨A, hA, hAp, hAY, hav⟩ := G.invariant_polar_hull hD
    (fun q : PositiveRat => J.p (ratTime q) + J.r (ratRate q)) _
    (fun q => RepresentsQC.addKernel G hD (J.p_rep _ (ratRate q).property) (J.r_rep _)) hY
  have hr (q : PositiveRat) (x : Z) (hx : x ∉ A) : J.r (ratRate q) x A = 0 :=
    (add_eq_zero.mp (hav x hx q)).2
  have hreal (a : PositiveRate) (x : Z) (hx : x ∉ A) : J.r a x A = 0 := by
    obtain ⟨q, hq⟩ := exists_rat_gt a.val
    let b : PositiveRat := ⟨q, by exact_mod_cast a.property.trans hq⟩
    have hab : a < ratRate b := hq
    rw [hl.series a (ratRate b) hab, Kernel.sum_apply' _ _ hA]
    have hp (n : ℕ) : ((J.r (ratRate b)) ^ (n+1)) x A = 0 :=
      kernel_pow_avoids _ hA (hr b) _ x hx
    simp only [scaleRows, Kernel.coe_mk, Measure.smul_apply, smul_eq_mul, hp, mul_zero, tsum_zero]
  refine ⟨Aᶜ, hA.compl, ?_, ?_, ?_⟩
  · exact fun x hx => not_not.mp fun hn => hx (hAY hn)
  · simpa only [compl_compl] using hAp
  · simp only [compl_compl]
    exact fun x hx => ⟨fun q => (add_eq_zero.mp (hav x hx q)).1, fun a => hreal a x hx⟩

private theorem exists_equilibrium_exception
    (hD : G.IsDirichlet) (base : ℕ → Set Z) (pot : ℕ → D) (e : ℕ → Z → ℝ)
    (hp : ∀ n, G.IsEquilibriumPotential (base n) (pot n))
    (he : ∀ n, G.IsQRep (G.incl (pot n)) (e n))
    (hb : ∀ n x, e n x ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ n, G.cap {x | x ∈ base n ∧ e n x ≠ 1} = 0) :
    ∃ A : Set Z, G.cap A = 0 ∧
      (∀ n x, x ∉ A → x ∈ base n → e n x = 1) ∧
      (∀ i j, base i ⊆ base j → ∀ x ∉ A, e i x ≤ e j x) ∧
      ∀ (q : PositiveRat) i x, x ∉ A → Real.exp (-(q.val : ℝ)) * P G J q (e i) x ≤ e i x := by
  classical
  let E := ⋃ n, {x | x ∈ base n ∧ e n x ≠ 1}
  let M := ⋃ i : ℕ, ⋃ j : ℕ, {x | base i ⊆ base j ∧ e j x < e i x}
  let T := ⋃ q : PositiveRat, ⋃ i : ℕ, {x | e i x < Real.exp (-(q.val : ℝ)) * P G J q (e i) x}
  have hE : G.cap E = 0 := by
    change (G.capacityOuterMeasure hD) E = 0
    exact measure_iUnion_null hOne
  have hM : G.cap M = 0 := by
    change (G.capacityOuterMeasure hD) M = 0
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro j
    change G.cap {x | base i ⊆ base j ∧ e j x < e i x} = 0
    by_cases hij : base i ⊆ base j
    · simpa only [hij, true_and] using (hp i).mono_qe G (hp j) hD hij (he i) (he j)
    · simp [hij]
  have hT : G.cap T = 0 := by
    change (G.capacityOuterMeasure hD) T = 0
    exact measure_iUnion_null fun q =>
      measure_iUnion_null fun i => (hp i).excessive_qe G hD J (he i) (hb i) q
  refine ⟨E ∪ M ∪ T, ?_, ?_, ?_, ?_⟩
  · change (G.capacityOuterMeasure hD) (E ∪ M ∪ T) = 0
    exact measure_union_null (measure_union_null hE hM) hT
  · intro n x hx hxA
    by_contra hn
    exact hx (Or.inl (Or.inl (mem_iUnion.mpr ⟨n, hxA, hn⟩)))
  · intro i j hij x hx
    by_contra! hn
    exact hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hij, hn⟩⟩)))
  · intro q i x hx
    by_contra! hn
    exact hx (Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨i, hn⟩⟩))

private theorem resolvent_separates {B : Set C(Z, ℝ)} {e : ℕ → Z → ℝ} {H : Set (Z → ℝ)}
    {Y : Set Z} (hAlg : seedClosed G J B e H) (hsep : sepOn Y H)
    (q : ℕ → PositiveRat)
    (hlim : ∀ f ∈ H, ∀ x ∈ Y,
      Tendsto (fun k => rationalSecant J (q k) f x) atTop (𝓝 (f x))) :
    sepOn Y (R G J '' H) := by
  intro x hx y hy hxy
  by_contra! he
  obtain ⟨f, hf, hne⟩ := hsep x hx y hy hxy
  have hR := he _ (mem_image_of_mem (R G J) hf)
  have hp (n : ℕ) := he _ (mem_image_of_mem (R G J) (hAlg.2.2.2.2.1 (q n) f hf))
  have hsame (n : ℕ) : rationalSecant J (q n) f x = rationalSecant J (q n) f y := by
    change (R G J f x - _ * R G J (P G J (q n) f) x) / _ =
      (R G J f y - _ * R G J (P G J (q n) f) y) / _
    rw [hR, hp n]
  exact hne (tendsto_nhds_unique (hlim f hf x hx)
    ((hlim f hf y hy).congr fun n => (hsame n).symm))

private theorem seed_resolvent_separates [CompactSpace Z] [SecondCountableTopology Z]
    [T2Space Z] [MetrizableSpace Z] [BorelSpace Z]
    {B : Set C(Z, ℝ)} (hB : Dense B) {H : Set (Z → ℝ)} {Y : Set Z}
    (hsep : sepOn Y (R G J '' H)) :
    sepOn Y ((fun b : C(Z, ℝ) => R G J b) '' B) := by
  intro x hx y hy hxy
  by_contra! he
  have hrow := row_eq_of_dense_tests (J.r oneRate) hB
    (fun b hb => he _ (mem_image_of_mem (fun b : C(Z, ℝ) => R G J b) hb))
  obtain ⟨_, ⟨f, _, rfl⟩, hne⟩ := hsep x hx y hy hxy
  exact hne (congrArg (fun ν : Measure Z => ∫ z, f z ∂ν) hrow)

/-- The eight FOT regularity clauses for the given analytic kernels, with
resolvent separation and a common invariant good set. -/
theorem genericTarget [CompactSpace Z] [SecondCountableTopology Z] [T2Space Z]
    [BorelSpace Z] [IsFiniteMeasure m] [MetrizableSpace Z] :
    G.IsDirichlet → G.RegularOnCompact → ∀ N, J.StrictLaws G N → Nonempty (Data G J N) := by
  intro hD hreg N hl
  obtain ⟨S⟩ := G.nonempty_domainSeeds hD hreg
  obtain ⟨pot, e, hp, he, hb, hone, heCore⟩ := exists_equilibrium_seeds G hD hreg S
  obtain ⟨H, F₀, hcount, halg, hleast, henergy, hpre, _, hPreLevel, hprecont⟩ :=
    exists_test_algebra_and_preliminary_nest G J hD hreg S e heCore
  obtain ⟨q, hq, hzero, _, hfail, hlim⟩ := J.exists_shared_rational_right_limits G hD hcount henergy
  obtain ⟨A, hA, hOne, hOrd, hEx⟩ := exists_equilibrium_exception G J hD S.base pot e hp he hb hone
  let bad := N ∪ A ∪ rightLimitException J H q
  have hbad : G.cap bad = 0 := by
    change (G.capacityOuterMeasure hD) bad = 0
    exact measure_union_null (measure_union_null hl.polar hA) hfail
  obtain ⟨Fk, hcap, hE, hLevel, havoids, hcont⟩ :=
    G.exists_regular_capNest_refinement hD hreg hpre hbad hcount
      (fun f hf => let ⟨u, hu⟩ := (henergy f hf).2; hu.2.1)
  let Y := ⋃ k, Fk k
  have hlimits (f : Z → ℝ) (hf : f ∈ H) (x : Z) (hx : x ∈ Y) :=
    hlim f hf x (fun h => havoids hx (Or.inr h))
  have hsep : sepOn Y H := fun x _ y _ hxy => separates_of_seedClosed G J S halg hxy
  have hrsep : sepOn Y (R G J '' H) :=
    resolvent_separates G J halg hsep q fun f hf x hx => (hlimits f hf x hx).2
  obtain ⟨safe, hSafe, hsSub, hsCap, hsInv⟩ :=
    exists_invariant_good_set G J hD hl (G.cap_compl_iUnion_eq_zero hcap)
  have hActions (q s : PositiveRat) (f : Z → ℝ) (hf : f ∈ H) (x : Z) :=
    rational_action_laws G J hl q s
      (show Measurable f from let ⟨_, hu⟩ := (henergy f hf).2; hu.1) (henergy f hf).1 x
  exact ⟨{
    base := S.base
    baseOpen := S.baseOpen
    basis := S.basis
    emptyWindow := S.emptyWindow
    unionWindow := S.unionWindow
    B := S.B
    Bcount := S.Bcount
    Bdense := S.Bdense
    Bdom := S.Bdom
    Bone := S.Bone
    Babs := S.Babs
    Badd := S.Badd
    Bsmul := S.Bsmul
    pot := pot
    e := e
    admiss := fun n => (hp n).admissible
    minimizes := fun n => (hp n).minimizes
    obstacle := fun n v hv => (hp n).obstacle G v hv
    erep := he
    box := hb
    H := H
    count := hcount
    alg := halg
    least := hleast
    energy := henergy
    F0 := F₀
    Fk := Fk
    preCap := hpre
    preRegular := fun n => (hPreLevel n).2
    preCont := hprecont
    refines := fun n => (hLevel n).2.2
    compact := fun n => (hLevel n).1
    capNest := hcap
    eNest := hE
    mRegular := fun n => (hLevel n).2.1
    cont := hcont
    avoids := fun x hx hN => havoids hx (Or.inl (Or.inl hN))
    eqOn := fun n x hxA hx => hOne n x (fun hn => havoids hx (Or.inl (Or.inr hn))) hxA
    orderOn := fun i j hij x hx => hOrd i j hij x (fun hn => havoids hx (Or.inl (Or.inr hn)))
    excessive := fun t i x hx => hEx t i x (fun hn => havoids hx (Or.inl (Or.inr hn)))
    time := q
    decreasing := hq
    zeroLimit := hzero
    limits := hlimits
    semigroupOn := fun q s f hf x _ => (hActions q s f hf x).1
    mixedOn := fun q f hf x _ => (hActions q q f hf x).2.1
    discountOn := fun q f hf hn x _ => (hActions q q f hf x).2.2 hn
    separation := hsep
    resolventSep := hrsep
    seedResolventSep := seed_resolvent_separates G J S.Bdense hrsep
    safe := safe
    borel := hSafe
    safeSub := hsSub
    fullCap := hsCap
    invariant := hsInv
  }⟩

end Ginibre.Dirichlet.ClosedForm.KernelRegularity
