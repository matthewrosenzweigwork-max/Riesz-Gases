import Ginibre.Dyn.MonoClose
import Ginibre.Dirichlet.QCOperatorKernel
import Ginibre.Dirichlet.QCAlgebra
import Ginibre.Dirichlet.SemigroupSmoothing
import Ginibre.Dirichlet.MarkovResolvent
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Analytic kernels on the regular representation

Composition `L ∘ₖ K` takes a step with K first. On functions the operator of K
therefore acts on the left. The resolvent row bound at rate a is 1/a.

The rational rows are repaired on one invariant Borel complement. For each
positive real rate, take the increasing limit of rows along decreasing
rational rates. Monotone convergence in both composition variables gives
the strict identity. Iterating it gives the positive kernel power series.

P7b retains FOT Lemma 7.1.3's common nest, rational algebra of tests,
right limits along times decreasing to zero, and equilibrium potentials.
The §7.2 cemetery extension also belongs to P7b.
-/

noncomputable section
namespace Ginibre.Dirichlet.ClosedForm
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

abbrev PositiveRate := {a : ℝ // 0 < a}
local notation "V" => Lp ℝ 2 μ

/-- One semigroup kernel per time and one unnormalized resolvent kernel per
positive rate. Positive-time row integrals are quasi-continuous. -/
structure AnalyticKernels where
  p : ℝ≥0 → Kernel X X
  r : PositiveRate → Kernel X X
  p_zero : p 0 = Kernel.id
  p_mass : ∀ t, massLE (p t) 1
  r_mass : ∀ a, massLE (r a) (ENNReal.ofReal a.val⁻¹)
  p_rep : ∀ t, 0 < t → F.RepresentsQC (F.semigroup t) (p t)
  r_rep : ∀ a, F.RepresentsQC (F.resolvent a.val a.property) (r a)

instance (K : F.AnalyticKernels) (t : ℝ≥0) : IsFiniteKernel (K.p t) :=
  (K.p_mass t).isFiniteKernel (by simp)
instance (K : F.AnalyticKernels) (a : PositiveRate) : IsFiniteKernel (K.r a) :=
  (K.r_mass a).isFiniteKernel ENNReal.ofReal_lt_top

omit [TopologicalSpace X] in
private theorem resolvent_unit_upper (hD : F.IsDirichlet) (a : PositiveRate)
    {v : V} (hv : v ∈ unitBox μ) : ∀ᵐ x ∂μ, F.resolvent a.val a.property v x ≤ a.val⁻¹ := by
  filter_upwards [F.normalized_resolvent_subMarkov hD a.property hv,
    Lp.coeFn_smul a.val (F.resolvent a.val a.property v)] with x hx he
  have hh := hx.2
  change (a.val • F.resolvent a.val a.property v : V) x ≤ 1 at hh
  rw [he, Pi.smul_apply, smul_eq_mul] at hh
  simpa [one_div] using (le_div_iff₀ a.property).2 ((mul_comm _ _).le.trans hh : _ * a.val ≤ 1)

variable [CompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X]

theorem exists_qc_kernel_family (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) :
    Nonempty F.AnalyticKernels := by
  classical
  have hs (t : ℝ≥0) (ht : 0 < t) : ∃ K : Kernel X X, massLE K 1 ∧
      F.RepresentsQC (F.semigroup t) K := by
    obtain ⟨U,hU,-⟩ := F.semigroup_smoothing t ht
    have he v : F.incl (U v) = F.semigroup t v := DFunLike.congr_fun hU v
    simpa [hU] using F.exists_qcOperatorKernel hD hreg U zero_le_one
      (fun v hv => he v ▸ F.semigroup_ae_nonneg hD t hv)
      (fun v hv => he v ▸ (show ∀ᵐ x ∂μ, F.semigroup t v x ∈ Icc (0:ℝ) 1 from F.semigroup_subMarkov hD hv t).mono fun _ hx => hx.2)
  have hr (a : PositiveRate) := F.exists_qcOperatorKernel hD hreg (F.solve a.val a.property)
    (inv_nonneg.mpr a.property.le) (fun v hv => F.resolvent_ae_nonneg hD a.property hv)
    (fun _ hv => F.resolvent_unit_upper hD a hv)
  choose p hp hrep using hs
  choose r hrm hrr using hr
  refine ⟨⟨fun t => if ht : 0 < t then p t ht else Kernel.id, r, by simp, ?_, hrm, ?_, hrr⟩⟩
  · intro t
    split
    · exact hp _ _
    · intro x
      simp
  · intro t ht
    simpa [ht] using hrep t ht

/-- Scale a row measure by a finite nonnegative real. -/
def scaleRows (c : ℝ≥0) (K : Kernel X X) : Kernel X X :=
  ⟨fun x => (c : ℝ≥0∞) • K x, Measure.measurable_of_measurable_coe _ fun A hA => by
    simpa only [Measure.smul_apply, smul_eq_mul, Pi.mul_def] using
      (measurable_const (a := (c : ℝ≥0∞))).mul (K.measurable_coe hA)⟩

instance (c : ℝ≥0) (K : Kernel X X) [IsFiniteKernel K] : IsFiniteKernel (scaleRows c K) :=
  ⟨⟨c * K.bound, ENNReal.mul_lt_top ENNReal.coe_lt_top K.bound_lt_top,
    fun x => mul_le_mul_right (K.measure_le_bound x univ) _⟩⟩

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem int_bounded {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hm : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f ν := by
  obtain ⟨C,hC⟩ := hb
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
theorem RepresentsQC.comp {T S : V →L[ℝ] V} {K L : Kernel X X}
    [IsFiniteKernel K] [IsFiniteKernel L] (hK : F.RepresentsQC T K) (hL : F.RepresentsQC S L) :
    F.RepresentsQC (T * S) (L ∘ₖ K) := by
  intro f hm hb hf
  obtain ⟨C,hC⟩ := hb
  have hb' : ∃ B : ℝ, ∀ x, |act L f x| ≤ B := by
    refine ⟨|C| * L.bound.toReal, fun x => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := L x)
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le ((hC y).trans (le_abs_self C)))
    exact (Real.norm_eq_abs _ ▸ h).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono L.bound_ne_top (L.measure_le_bound x univ)) (abs_nonneg _))
  have hmf := measurable_act L hm
  have hg := MemLp.of_bound (p := 2) (μ := μ) hmf.aestronglyMeasurable hb'.choose
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb'.choose_spec x))
  have he : hg.toLp _ = S (hf.toLp f) := Lp.ext
    (hg.coeFn_toLp.trans (hL f hm ⟨C,hC⟩ hf).2.2.symm)
  have ha : act (L ∘ₖ K) f = act K (act L f) := funext fun x =>
    Kernel.integral_comp (int_bounded hm ⟨C,hC⟩)
  rw [ha]
  simpa only [he, mul_apply_eq_comp] using hK _ hmf hb' hg

omit [IsFiniteMeasure μ] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
theorem RepresentsQC.addKernel (hD : F.IsDirichlet) {T S : V →L[ℝ] V} {K L : Kernel X X}
    [IsFiniteKernel K] [IsFiniteKernel L] (hK : F.RepresentsQC T K) (hL : F.RepresentsQC S L) :
    F.RepresentsQC (T + S) (K + L) := by
  intro f hm hb hf
  have h := hK f hm hb hf
  have k := hL f hm hb hf
  have he : act (K+L) f = act K f + act L f := funext fun x =>
    integral_add_measure (int_bounded hm hb) (int_bounded hm hb)
  rw [he]
  exact ⟨h.1.add k.1, QuasiContinuous.add F hD h.2.1 k.2.1,
    (Lp.coeFn_add _ _).trans (h.2.2.add k.2.2)⟩

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
theorem RepresentsQC.scale {T : V →L[ℝ] V} {K : Kernel X X}
    (hK : F.RepresentsQC T K) (c : ℝ≥0) :
    F.RepresentsQC ((c:ℝ) • T) (scaleRows c K) := by
  intro f hm hb hf
  have h := hK f hm hb hf
  have he : act (scaleRows c K) f = (c:ℝ) • act K f := by
    funext x
    exact (integral_smul_measure ..).trans (by simp [act])
  rw [he]
  exact ⟨h.1.const_smul _, QuasiContinuous.smul F h.2.1 _,
    (Lp.coeFn_smul _ _).trans (h.2.2.const_smul _)⟩

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem commute_sr (t : ℝ≥0) (a : PositiveRate) :
    Commute (F.semigroup t) (F.resolvent a.val a.property) := by
  ext1 f
  change F.semigroup t (F.resolvent a.val a.property f) = F.resolvent a.val a.property (F.semigroup t f)
  rw [← F.laplace_semigroup a.property, ← (F.semigroup t).integral_comp_comm
    (F.integrableOn_laplace_semigroup a.property f), ← F.laplace_semigroup a.property]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [map_smul]
  rw [← mul_apply_eq_comp, ← F.semigroup_add, add_comm,
    F.semigroup_add, mul_apply_eq_comp]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem discounted_le (hD : F.IsDirichlet) (t : ℝ≥0) (a : PositiveRate)
    {v : V} (hv : 0 ≤ v) :
    Real.exp (-a.val*t) • F.semigroup t (F.resolvent a.val a.property v) ≤
      F.resolvent a.val a.property v := by
  let g := fun s : ℝ => Real.exp (-a.val*s) • F.semigroup s.toNNReal v
  have hint : IntegrableOn g (Ioi 0) := F.integrableOn_laplace_semigroup a.property v
  have hm := (measurePreserving_add_right (volume : Measure ℝ) (t:ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (t:ℝ)).measurableEmbedding g (Ioi (t:ℝ))
  have hpre : (fun s : ℝ => s+t) ⁻¹' Ioi (t:ℝ) = Ioi 0 := by ext s; simp
  change (∫ s in (fun s : ℝ => s+t) ⁻¹' Ioi (t:ℝ), g (s+t)) = _ at hm
  rw [hpre] at hm
  have hid : Real.exp (-a.val*t) • F.semigroup t (F.resolvent a.val a.property v) =
      ∫ s in Ioi (t:ℝ), g s := by
    rw [← F.laplace_semigroup a.property, ← (F.semigroup t).integral_comp_comm hint,
      ← integral_smul, ← hm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    have htime : (s+(t:ℝ)).toNNReal = t + s.toNNReal := by
      apply NNReal.eq
      simp [Real.coe_toNNReal _ hs.le, add_comm]
      linarith [t.2, hs.le]
    simp [g, mul_add, Real.exp_add, htime, F.semigroup_add, smul_smul, mul_comm]
  rw [hid, ← F.laplace_semigroup a.property]
  change _ ≤ ∫ s in Ioi 0, g s
  rw [← intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi t.2))]
  apply le_add_of_nonneg_left
  rw [intervalIntegral.integral_of_le t.2]
  let : IsOrderedModule ℝ V := IsOrderedModule.of_smul_nonneg fun r hr f hf => by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_smul r f, (Lp.coeFn_nonneg _).mpr hf] with x hx hfx
    rw [hx]
    exact mul_nonneg hr hfx
  apply integral_nonneg
  intro s
  exact smul_nonneg (Real.exp_pos _).le ((Lp.coeFn_nonneg _).mp
    (F.semigroup_ae_nonneg hD _ ((Lp.coeFn_nonneg _).mpr hv)))

/-- Borel polar exceptional sets can be manipulated with the a.e. filter of
the outer 1-capacity. -/
abbrev qFilter (hD : F.IsDirichlet) := ae (F.capacityOuterMeasure hD)

private theorem qc_unique_rows (hD : F.IsDirichlet) {T : V →L[ℝ] V} {K L : Kernel X X}
    [IsFiniteKernel K] [IsFiniteKernel L] (hK : F.RepresentsQC T K) (hL : F.RepresentsQC T L) :
    ∀ᶠ x in F.qFilter hD, K x = L x := by
  obtain ⟨N, -, hN, he⟩ := F.representsQC_unique hD hK hL
  apply ae_iff.mpr
  change F.cap {x | K x ≠ L x} = 0
  apply le_antisymm _ bot_le
  refine (F.cap_mono ?_).trans hN.le
  exact fun x hx => not_not.mp fun hn => hx (he x hn)

/-- The fixed-parameter identities are equalities of row measures. The
discounted inequality is a measure inequality on every Borel set. -/
def AnalyticKernels.LawsAt (K : F.AnalyticKernels) (t s : ℝ≥0) (a b : PositiveRate) (x : X) : Prop :=
      K.p (t+s) x = (K.p s ∘ₖ K.p t) x ∧
      (K.r a ∘ₖ K.r b) x = (K.r b ∘ₖ K.r a) x ∧
      (a ≤ b → K.r a x = K.r b x + ENNReal.ofReal (b.val-a.val) • (K.r b ∘ₖ K.r a) x) ∧
      (K.r a ∘ₖ K.p t) x = (K.p t ∘ₖ K.r a) x ∧
      ENNReal.ofReal (Real.exp (-a.val*t)) • (K.r a ∘ₖ K.p t) x ≤ K.r a x

theorem kernel_laws_qe (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) (K : F.AnalyticKernels)
    (t s : ℝ≥0) (ht : 0<t) (hs : 0<s) (a b : PositiveRate) :
    ∀ᶠ x in F.qFilter hD,
      K.LawsAt F t s a b x := by
  have hpp := F.qc_unique_rows hD (K.p_rep (t+s) (add_pos ht hs))
    (F.semigroup_add t s ▸ RepresentsQC.comp F (K.p_rep t ht) (K.p_rep s hs))
  have hrr := F.qc_unique_rows hD (RepresentsQC.comp F (K.r_rep b) (K.r_rep a))
    ((F.resolvent_commute a.property b.property).eq ▸ RepresentsQC.comp F (K.r_rep a) (K.r_rep b))
  have hmix := F.qc_unique_rows hD (RepresentsQC.comp F (K.p_rep t ht) (K.r_rep a))
    ((F.commute_sr t a).eq.symm ▸ RepresentsQC.comp F (K.r_rep a) (K.p_rep t ht))
  have hid : ∀ᶠ x in F.qFilter hD, a ≤ b →
      K.r a x = K.r b x + ENNReal.ofReal (b.val-a.val) • (K.r b ∘ₖ K.r a) x := by
    by_cases hab : a ≤ b
    · let c : ℝ≥0 := ⟨b.val-a.val, sub_nonneg.mpr hab⟩
      have he := eq_add_of_sub_eq (F.resolvent_equation a.property b.property)
      have hr := RepresentsQC.addKernel F hD (K.r_rep b)
        (RepresentsQC.scale F (RepresentsQC.comp F (K.r_rep a) (K.r_rep b)) c)
      have he' : F.resolvent a.val a.property =
          F.resolvent b.val b.property + (c:ℝ) •
          (F.resolvent a.val a.property * F.resolvent b.val b.property) := he.trans (add_comm ..)
      filter_upwards [F.qc_unique_rows hD (K.r_rep a) (he'.symm ▸ hr)] with x hx _
      change K.r a x = K.r b x + (c:ℝ≥0∞) • _ at hx
      rw [← ENNReal.ofReal_coe_nnreal] at hx
      exact hx
    · exact .of_forall fun _ h => (hab h).elim
  let c : ℝ≥0 := ⟨Real.exp (-a.val*t), (Real.exp_pos _).le⟩
  obtain ⟨U,hU,-⟩ := F.semigroup_smoothing t ht
  let R := F.resolvent a.val a.property
  let W := F.solve a.val a.property - (c:ℝ) • U.comp R
  have hw v : F.incl (W v) = R v - (c:ℝ) • F.semigroup t (R v) := by
    simp only [W, sub_apply, smul_apply,
      map_sub, map_smul, ContinuousLinearMap.comp_apply]
    rw [← hU]
    rfl
  have hW := F.exists_qcOperatorKernel hD hreg W (inv_nonneg.mpr a.property.le)
    (fun v hv => by
      rw [hw]
      exact (Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr (F.discounted_le hD t a ((Lp.coeFn_nonneg _).mp hv))))
    (fun v hv => by
      rw [hw]
      have hn := F.semigroup_ae_nonneg hD t (F.resolvent_ae_nonneg hD a.property
        ((show ∀ᵐ x ∂μ, v x ∈ Icc (0:ℝ) 1 from hv).mono fun _ hx => hx.1))
      filter_upwards [F.resolvent_unit_upper hD a hv, hn, Lp.coeFn_sub (R v) ((c:ℝ) • F.semigroup t (R v)),
        Lp.coeFn_smul (c:ℝ) (F.semigroup t (R v))] with x hx hpos hd hsm
      rw [hd, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
      exact (sub_le_self _ (mul_nonneg c.2 hpos)).trans hx)
  obtain ⟨J, hJ, repJ⟩ := hW
  let := hJ.isFiniteKernel ENNReal.ofReal_lt_top
  have hsum := RepresentsQC.addKernel F hD repJ
    (RepresentsQC.scale F (RepresentsQC.comp F (K.p_rep t ht) (K.r_rep a)) c)
  have he : F.incl.comp W + (c:ℝ) • (F.semigroup t * R) = R := by
    ext1 v
    change F.incl (W v) + _ = _
    rw [hw]
    exact sub_add_cancel ..
  filter_upwards [hpp,hrr,hid,hmix,F.qc_unique_rows hD (he ▸ hsum) (K.r_rep a)]
    with x hp hr hi hm hsumx
  refine ⟨hp,hr,hi,hm,?_⟩
  rw [← hsumx]
  change _ ≤ J x + (c:ℝ≥0∞) • _
  rw [← ENNReal.ofReal_coe_nnreal]
  exact le_add_of_nonneg_left (show 0 ≤ J x from bot_le)

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] in
/-- Null sets for the base measure are avoided by a representing kernel
outside a polar set, for each fixed measurable null set. -/
private theorem avoid_null (hD : F.IsDirichlet) {T : V →L[ℝ] V} {K : Kernel X X}
    [IsFiniteKernel K] (hr : F.RepresentsQC T K) {A : Set X} (hm : MeasurableSet A)
    (hA : F.cap A = 0) : ∀ᶠ x in F.qFilter hD, K x A = 0 := by
  let f := A.indicator (fun _ : X => (1:ℝ))
  have hf : MemLp f 2 μ := (memLp_const 1).indicator hm
  have hnull : μ A = 0 := le_antisymm ((F.measure_le_cap _).trans hA.le) bot_le
  have hzero : hf.toLp f = 0 := by
    apply Lp.ext
    refine hf.coeFn_toLp.trans (?_ : f =ᵐ[μ] (0 : X → ℝ)) |>.trans (Lp.coeFn_zero ..).symm
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact indicator_of_notMem hx _
  have hr' := hr f (measurable_const.indicator hm) ⟨1, fun x => by
    by_cases hx : x ∈ A <;> simp [f,hx]⟩ hf
  rw [hzero,map_zero] at hr'
  have he := F.quasiContinuous_unique hD hr'.2.1 (QuasiContinuous.const F 0)
    (hr'.2.2.symm.trans (Lp.coeFn_zero ..))
  have hqe : ∀ᶠ x in F.qFilter hD, act K f x = 0 := ae_iff.mpr he
  filter_upwards [hqe] with x hx
  change ∫ y, A.indicator (1 : X → ℝ) y ∂K x = 0 at hx
  rw [integral_indicator_one hm,measureReal_def,ENNReal.toReal_eq_zero_iff] at hx
  exact hx.resolve_right (measure_ne_top _ _)

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] in
/-- Enlarge a prescribed polar seed to a Borel polar set avoided by every
row off it, simultaneously for a countable family of representing kernels. -/
theorem invariant_polar_hull {ι : Type*} [Countable ι] (hD : F.IsDirichlet)
    (K : ι → Kernel X X) [∀ j, IsFiniteKernel (K j)] (T : ι → V →L[ℝ] V)
    (hr : ∀ j, F.RepresentsQC (T j) (K j)) {A : Set X} (hA : F.cap A = 0) :
    ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ A ⊆ N ∧
      ∀ x ∉ N, ∀ j, K j x N = 0 := by
  classical
  let S := {B : Set X // MeasurableSet B ∧ F.cap B = 0}
  obtain ⟨B,hBm,hAB,hB⟩ := F.exists_borel_polar_superset hA
  let grow (B : S) : S := ⟨B.val ∪ ⋃ j, {x | K j x B.val ≠ 0},
    B.property.1.union (MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((K j).measurable_coe B.property.1) measurable_const).compl),
    by
      change (F.capacityOuterMeasure hD) _ = 0
      apply measure_union_null B.property.2
      exact measure_iUnion_null fun j => ae_iff.mp (F.avoid_null hD (hr j) B.property.1 B.property.2)⟩
  let seq (n : ℕ) := grow^[n] (⟨B,hBm,hB⟩ : S)
  let N := ⋃ n, (seq n).val
  refine ⟨N, MeasurableSet.iUnion fun n => (seq n).property.1, ?_,
    hAB.trans (subset_iUnion (fun n => (seq n).val) 0), ?_⟩
  · change (F.capacityOuterMeasure hD) _ = 0
    exact measure_iUnion_null fun n => (seq n).property.2
  · intro x hx j
    apply measure_iUnion_null
    intro n
    by_contra hn
    apply hx
    apply mem_iUnion.mpr
    refine ⟨n+1, ?_⟩
    change x ∈ (grow^[n+1] _).val
    rw [Function.iterate_succ_apply']
    exact Or.inr (mem_iUnion.mpr ⟨j,hn⟩)

abbrev PositiveRat := {q : ℚ // 0 < q}
def ratRate (q : PositiveRat) : PositiveRate := ⟨q.val, by exact_mod_cast q.property⟩
def ratTime (q : PositiveRat) : ℝ≥0 := ⟨(ratRate q).val, (ratRate q).property.le⟩

/-- The seed A permits including the polar complement of the transported nest.
Every rational row from the resulting complement stays in that complement. -/
theorem rational_invariant_set (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (K : F.AnalyticKernels) {A : Set X} (hA : F.cap A = 0) :
    ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ A ⊆ N ∧ ∀ x ∉ N,
      (∀ t s a b, K.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x) ∧
      ∀ q, K.p (ratTime q) x N = 0 ∧ K.r (ratRate q) x N = 0 := by
  let good := fun x => ∀ t s a b, K.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x
  have hall : ∀ᶠ x in F.qFilter hD, good x := by
    apply ae_all_iff.mpr; intro t
    apply ae_all_iff.mpr; intro s
    apply ae_all_iff.mpr; intro a
    exact ae_all_iff.mpr fun b => F.kernel_laws_qe hD hreg K _ _ (ratRate t).property
      (ratRate s).property (ratRate a) (ratRate b)
  have hseed : F.cap (A ∪ {x | ¬good x}) = 0 :=
    le_antisymm ((F.cap_union_le hD _ _).trans_eq (by rw [hA, show F.cap {x | ¬good x} = 0 from ae_iff.mp hall, zero_add])) bot_le
  obtain ⟨N,hN,hcap,hsub,havoid⟩ := F.invariant_polar_hull hD
    (fun q => K.p (ratTime q) + K.r (ratRate q)) _
    (fun q => RepresentsQC.addKernel F hD (K.p_rep _ (ratRate q).property) (K.r_rep _)) hseed
  refine ⟨N,hN,hcap,subset_union_left.trans hsub,fun x hx => ⟨?_,?_⟩⟩
  · exact not_not.mp fun h => hx (hsub (Or.inr h))
  · intro q
    exact add_eq_zero.mp (havoid x hx q)

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem rep_modify (hD : F.IsDirichlet) {A : Set X} (hA : F.cap A = 0)
    {K L : Kernel X X} {T : V →L[ℝ] V} (hr : F.RepresentsQC T K)
    (h : ∀ x ∉ A, K x = L x) : F.RepresentsQC T L := by
  intro f hm hb hf
  apply IsQRep.congr_of_cap_eq_zero F hD hA (hr f hm hb hf) (measurable_act _ hm)
  intro x hx
  simp only [act, h x hx]

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] in
private theorem repair_mass (hD : F.IsDirichlet) {K : Kernel X X} [IsFiniteKernel K]
    {T : V →L[ℝ] V} (hr : F.RepresentsQC T K) (c : ℝ≥0)
    (h1 : ∀ᵐ x ∂μ, T ((memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _) x = (c:ℝ)) :
    ∃ L : Kernel X X, (∀ x, L x univ = (c:ℝ≥0∞)) ∧ F.RepresentsQC T L := by
  classical
  let f := fun _ : X => (1:ℝ)
  let A := {x | act K f x ≠ c}
  have hmeas : MeasurableSet A := (measurableSet_eq_fun (measurable_act K measurable_const) measurable_const).compl
  have hrep := hr f measurable_const ⟨1,fun _ => by simp [f]⟩ (memLp_const 1)
  have hA : F.cap A = 0 := F.quasiContinuous_unique hD hrep.2.1
    (QuasiContinuous.const F _) (hrep.2.2.symm.trans h1)
  let L := Kernel.piecewise hmeas (scaleRows c Kernel.id) K
  have hout x (hx : x ∉ A) : K x = L x := by simp [L,Kernel.piecewise_apply,hx]
  refine ⟨L,fun x => ?_, F.rep_modify hD hA hr hout⟩
  by_cases hx : x ∈ A
  · simp [L,Kernel.piecewise_apply,hx,scaleRows,Kernel.id_apply]
  · rw [← hout x hx]
    have he : (K x univ).toReal = c := by
      have he : act K f x = c := not_not.mp hx
      simpa [act,f, measureReal_def] using he
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (by rw [he,ENNReal.ofReal_coe_nnreal])

theorem exists_unit_mass_versions (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (u : D) (hu : F.incl u =ᵐ[μ] (1 : X → ℝ)) (hE : ∀ v, F.energy u v = 0) :
    ∃ K : F.AnalyticKernels, (∀ t x, K.p t x univ = 1) ∧
      ∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹ := by
  classical
  obtain ⟨K⟩ := F.exists_qc_kernel_family hD hreg
  let one := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  have hone : one =ᵐ[μ] (1 : X → ℝ) := (memLp_const (1:ℝ)).coeFn_toLp
  have hp (t : ℝ≥0) (ht : 0 < t) := F.repair_mass hD (K.p_rep t ht) 1
    (by rw [F.semigroup_one u hu hE]; exact hone)
  have hr (a : PositiveRate) : ∃ L : Kernel X X, (∀ x, L x univ = ENNReal.ofReal a.val⁻¹) ∧
      F.RepresentsQC (F.resolvent a.val a.property) L := by
    let c : ℝ≥0 := ⟨a.val⁻¹, inv_nonneg.mpr a.property.le⟩
    have he : F.incl u = one := Lp.ext (hu.trans hone.symm)
    have h := F.resolvent_harmonic hE a.property
    rw [he] at h
    have hh : F.resolvent a.val a.property one = a.val⁻¹ • one := by
      simpa only [← mul_smul, inv_mul_cancel₀ a.property.ne', one_smul] using
        congrArg (fun w : V => a.val⁻¹ • w) h
    have ha : ∀ᵐ x ∂μ, F.resolvent a.val a.property one x = c := by
      rw [hh]
      filter_upwards [Lp.coeFn_smul a.val⁻¹ one,hone] with x hx hx'
      rw [hx, Pi.smul_apply, smul_eq_mul, hx']
      exact mul_one _
    obtain ⟨L,hm,hL⟩ := F.repair_mass hD (K.r_rep a) c ha
    exact ⟨L,fun x => (hm x).trans (by rw [← ENNReal.ofReal_coe_nnreal]; rfl),hL⟩
  choose p hpm hpr using hp
  choose r hrm hrr using hr
  let p' t := if ht : 0 < t then p t ht else Kernel.id
  have hm t x : p' t x univ = 1 := by dsimp [p']; split <;> simp_all
  exact ⟨⟨p',r,by simp [p'],fun t x => (hm t x).le,fun a x => (hrm a x).le,
    fun t ht => by simpa [p',ht] using hpr t ht,hrr⟩,hm,hrm⟩

private def patched {N : Set X} (hm : MeasurableSet N) (c : ℝ≥0) (K : Kernel X X) : Kernel X X :=
  @Kernel.piecewise _ _ _ _ _ (Classical.decPred _) hm (scaleRows c Kernel.id) K

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem patched_in {N : Set X} (hm : MeasurableSet N) (c : ℝ≥0) (K : Kernel X X)
    {x : X} (hx : x ∈ N) : patched hm c K x = (c:ℝ≥0∞) • Measure.dirac x := by
  simp [patched,Kernel.piecewise_apply,hx,scaleRows,Kernel.id_apply]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem patched_out {N : Set X} (hm : MeasurableSet N) (c : ℝ≥0) (K : Kernel X X)
    {x : X} (hx : x ∉ N) : patched hm c K x = K x := by
  simp [patched,Kernel.piecewise_apply,hx]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem patched_comp_out {N : Set X} (hm : MeasurableSet N) (c d : ℝ≥0)
    (K L : Kernel X X) {x : X} (hx : x ∉ N) (hKN : K x N = 0) :
    (patched hm d L ∘ₖ patched hm c K) x = (L ∘ₖ K) x := by
  simp only [Kernel.comp_apply,patched_out hm c K hx]
  exact Measure.bind_congr_right ((show ∀ᵐ y ∂K x, y ∉ N from ae_iff.mpr (by simpa using hKN)).mono fun y hy =>
    patched_out hm d L hy)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem patched_comp_in {N : Set X} (hm : MeasurableSet N) (c d : ℝ≥0)
    (K L : Kernel X X) {x : X} (hx : x ∈ N) :
    (patched hm d L ∘ₖ patched hm c K) x = ((c:ℝ≥0∞)*d) • Measure.dirac x := by
  rw [Kernel.comp_apply,patched_in hm c K hx,Measure.bind_smul _ _ (patched hm d L).aemeasurable,
    Measure.dirac_bind (patched hm d L).measurable,patched_in hm d L hx,smul_smul]

private def invRate (a : PositiveRate) : ℝ≥0 := ⟨a.val⁻¹,inv_nonneg.mpr a.property.le⟩

private theorem coe_invRate (a : PositiveRate) :
    (invRate a : ℝ≥0∞) = ENNReal.ofReal a.val⁻¹ := by rw [← ENNReal.ofReal_coe_nnreal]; rfl

/-- Strict rational laws with an invariant Borel complement. A chosen
conservative input retains all of its row masses. -/
theorem strict_rational_kernels (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) (K : F.AnalyticKernels)
    {A : Set X} (hA : F.cap A = 0) :
    ∃ J : F.AnalyticKernels, ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ A ⊆ N ∧
      (∀ x ∉ N, ∀ q, J.p (ratTime q) x N = 0 ∧ J.r (ratRate q) x N = 0) ∧
      (∀ x t s a b, J.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x) ∧
      ((∀ t x, K.p t x univ = 1) → ∀ t x, J.p t x univ = 1) ∧
      ((∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹) →
        ∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) := by
  classical
  obtain ⟨N,hm,hn,ha,hx⟩ := F.rational_invariant_set hD hreg K hA
  let J : F.AnalyticKernels := {
    p := fun t => patched hm 1 (K.p t)
    r := fun a => patched hm (invRate a) (K.r a)
    p_zero := by ext1 x; by_cases h : x ∈ N <;> simp [patched,Kernel.piecewise_apply,h,scaleRows,K.p_zero]
    p_mass := fun t x => by
      by_cases h : x ∈ N
      · simp [patched_in hm 1 _ h]
      · rw [patched_out hm 1 _ h]; exact K.p_mass t x
    r_mass := fun a x => by
      by_cases h : x ∈ N
      · simp [patched_in hm (invRate a) _ h,coe_invRate,Measure.smul_apply]
      · rw [patched_out hm _ _ h]; exact K.r_mass a x
    p_rep := fun t ht => F.rep_modify hD hn (K.p_rep t ht) (fun _ h => (patched_out hm _ _ h).symm)
    r_rep := fun a => F.rep_modify hD hn (K.r_rep a) (fun _ h => (patched_out hm _ _ h).symm) }
  refine ⟨J,N,hm,hn,ha,?_,?_,?_,?_⟩
  · intro x h q
    simpa only [J,patched_out _ _ _ h] using (hx x h).2 q
  · intro x t s a b
    by_cases h : x ∈ N
    · simp only [AnalyticKernels.LawsAt,J,patched_comp_in _ _ _ _ _ h,patched_in _ _ _ h,
        ENNReal.coe_one,one_mul,mul_one,one_smul,coe_invRate,smul_smul]
      refine ⟨trivial, by rw [mul_comm], ?_, trivial, ?_⟩
      · intro hab
        rw [← add_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (ratRate a).property.le),
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), ← ENNReal.ofReal_add (inv_nonneg.mpr (ratRate b).property.le)
            (mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg (inv_nonneg.mpr (ratRate a).property.le)
              (inv_nonneg.mpr (ratRate b).property.le)))]
        congr 2
        field_simp [(ratRate a).property.ne',(ratRate b).property.ne']
        ring
      · intro B
        simp only [Measure.smul_apply, smul_eq_mul]
        apply mul_le_mul_left
        apply mul_le_of_le_one_left zero_le
        exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ratRate a).property.le) (ratTime t).property))
    · have hv := (hx x h).2
      simpa only [AnalyticKernels.LawsAt,J,patched_comp_out _ _ _ _ _ h (hv _).1,
        patched_comp_out _ _ _ _ _ h (hv _).2,patched_out _ _ _ h] using (hx x h).1 t s a b
  · intro hall t x
    by_cases h : x ∈ N <;> simp [J,patched,Kernel.piecewise_apply,h,scaleRows,hall]
  · intro hall a x
    by_cases h : x ∈ N <;> simp [J,patched,Kernel.piecewise_apply,h,scaleRows,hall,coe_invRate,Measure.smul_apply]

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [IsFiniteMeasure μ] [MetrizableSpace X] in
/-- The polar seed required when the compact state space comes from P6. -/
theorem representation_seed [StandardBorelSpace X] (c : Coordinates X) (K : ℕ → Set X)
    (h : F.IsRegularRepresentation c K) :
    MeasurableSet (⋃ n, c.embed '' K n)ᶜ ∧
      (F.pushForm c.measurableEmbedding_embed).cap (⋃ n, c.embed '' K n)ᶜ = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_,hn⟩ := h
  exact ⟨(MeasurableSet.iUnion fun n => (hc n).isClosed.measurableSet).compl,hn⟩

/-! ## Increasing limits of rational resolvents -/

private def incMeasure (m : ℕ → Measure X) (hm : Monotone m) : Measure X :=
  Measure.ofMeasurable (fun A _ => ⨆ n, m n A) (by simp) (by
    intro f hf hd
    simp_rw [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_nat]
    rw [iSup_comm]
    congr 1
    funext k
    exact ENNReal.finsetSum_iSup_of_monotone (fun j n l h => hm h (f j)) |>.symm)

private def incKernel (k : ℕ → Kernel X X) (hm : ∀ x, Monotone fun n => k n x) : Kernel X X :=
  ⟨fun x => incMeasure (fun n => k n x) (hm x), Measure.measurable_of_measurable_coe _ (by
    intro A hA
    simp only [incMeasure, Measure.ofMeasurable_apply _ hA]
    exact .iSup fun n => (k n).measurable_coe hA)⟩

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem inc_apply (k : ℕ → Kernel X X) (hm : ∀ x, Monotone fun n => k n x)
    (x : X) {A : Set X} (hA : MeasurableSet A) :
    incKernel k hm x A = ⨆ n, k n x A := by
  simp only [incKernel, Kernel.coe_mk, incMeasure, Measure.ofMeasurable_apply _ hA]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem inc_tendsto (k : ℕ → Kernel X X) (hm : ∀ x, Monotone fun n => k n x)
    (x : X) {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n => k n x A) atTop (𝓝 (incKernel k hm x A)) := by
  rw [inc_apply _ _ _ hA]
  exact tendsto_atTop_iSup fun i j hij => hm x hij A

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
/-- Monotone convergence in both kernel slots, along the same diagonal sequence. -/
private theorem inc_comp (k l : ℕ → Kernel X X)
    (hk : ∀ x, Monotone fun n => k n x) (hl : ∀ x, Monotone fun n => l n x)
    (x : X) {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n => (l n ∘ₖ k n) x A) atTop
      (𝓝 ((incKernel l hl ∘ₖ incKernel k hk) x A)) := by
  simp only [Kernel.comp_apply' _ _ _ hA,inc_apply _ _ _ hA]
  rw [Dyn.MonoClose.lintegral_eq_iSup_of_monotone_measure (hk x) (fun s hs => inc_apply _ _ x hs)
    (Measurable.iSup fun n => (l n).measurable_coe hA)]
  simp_rw [lintegral_iSup (fun n => (l n).measurable_coe hA) (fun i j hij y => hl y hij A)]
  let u := fun i j => ∫⁻ y, l j y A ∂k i x
  have hmono {i j m n : ℕ} (him : i ≤ m) (hjn : j ≤ n) : u i j ≤ u m n :=
    lintegral_mono' (hk x him) (fun y => hl y hjn A)
  change Tendsto (fun n => u n n) _ (𝓝 (⨆ i, ⨆ j, u i j))
  have he : (⨆ i, ⨆ j, u i j) = ⨆ n, u n n := le_antisymm
    (iSup_le fun i => iSup_le fun j => (hmono (le_max_left i j) (le_max_right i j)).trans
      (le_iSup (fun n => u n n) _)) (iSup_le fun i => le_iSup_of_le i (le_iSup _ i))
  rw [he]
  exact tendsto_atTop_iSup fun i j hij => hmono hij hij

private theorem ratApprox_exists (a : PositiveRate) :
    ∃ u : ℕ → PositiveRat, Antitone (fun n => ratRate (u n)) ∧
      (∀ n, a < ratRate (u n)) ∧ Tendsto (fun n => (ratRate (u n)).val) atTop (𝓝 a.val) := by
  obtain ⟨u,hm,ha,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a.val
  have hp n : 0 < u n := by exact_mod_cast (a.property.trans (ha n))
  refine ⟨fun n => ⟨u n,hp n⟩,fun i j h => ?_,ha,ht⟩
  change (u j : ℝ) ≤ u i
  exact_mod_cast hm.antitone h

private def higherRat (a : PositiveRate) := (ratApprox_exists a).choose
private theorem approx_spec (a : PositiveRate) :
    Antitone (fun n => ratRate (higherRat a n)) ∧ (∀ n, a < ratRate (higherRat a n)) ∧
    Tendsto (fun n => (ratRate (higherRat a n)).val) atTop (𝓝 a.val) := (ratApprox_exists a).choose_spec

private def StrictRat (K : F.AnalyticKernels) :=
  ∀ x t s a b, K.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x
private def qOne : PositiveRat := ⟨1,one_pos⟩

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem ratAnti (K : F.AnalyticKernels) (h : StrictRat F K) (q b : PositiveRat)
    (hab : ratRate q ≤ ratRate b) (x : X) : K.r (ratRate b) x ≤ K.r (ratRate q) x := by
  rw [((h x qOne qOne q b).2.2.1 hab)]
  exact le_add_of_nonneg_right bot_le

private def seqR (K : F.AnalyticKernels) (a : PositiveRate) (n : ℕ) := K.r (ratRate (higherRat a n))

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem seqMono (K : F.AnalyticKernels) (h : StrictRat F K) (a : PositiveRate) (x : X) :
    Monotone fun n => seqR F K a n x := fun _ _ hij => ratAnti F K h _ _ ((approx_spec a).1 hij) x

private def extendR (K : F.AnalyticKernels) (h : StrictRat F K) (a : PositiveRate) :=
  incKernel (seqR F K a) (seqMono F K h a)

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem extendR_mass (K : F.AnalyticKernels) (h : StrictRat F K) (a : PositiveRate) :
    massLE (extendR F K h a) (ENNReal.ofReal a.val⁻¹) := by
  intro x
  rw [extendR,inc_apply _ _ _ MeasurableSet.univ]
  exact iSup_le fun n => (K.r_mass _ x).trans (ENNReal.ofReal_le_ofReal
    (inv_anti₀ a.property ((approx_spec a).2.1 n).le))

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem comp_bound {k l : Kernel X X} {c d : ℝ≥0∞} (hk : massLE k c) (hl : massLE l d)
    (x : X) {A : Set X} (hA : MeasurableSet A) : (l ∘ₖ k) x A ≤ d*c := by
  rw [Kernel.comp_apply' _ _ _ hA]
  calc ∫⁻ y, l y A ∂k x ≤ ∫⁻ _, d ∂k x := lintegral_mono fun y => (measure_mono (subset_univ A)).trans (hl y)
    _ ≤ d*c := by rw [lintegral_const]; exact mul_le_mul_right (hk x) d

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
/-- At a point satisfying the countably many comparison identities, the
setwise limit agrees with the original row on every Borel set. -/
private theorem extendR_eq_of_row (K : F.AnalyticKernels) (h : StrictRat F K) (a : PositiveRate)
    (x : X) (he : ∀ n, let b := ratRate (higherRat a n)
      K.r a x = K.r b x + ENNReal.ofReal (b.val-a.val) • (K.r b ∘ₖ K.r a) x) :
    K.r a x = extendR F K h a x := by
  ext A hA
  let c := ENNReal.ofReal a.val⁻¹
  have hq n := (approx_spec a).2.1 n
  have hh n : (K.r a x) A = seqR F K a n x A + ENNReal.ofReal ((ratRate (higherRat a n)).val-a.val) *
      (seqR F K a n ∘ₖ K.r a) x A := congrArg (fun m : Measure X => m A) (he n)
  have hle n : (seqR F K a n ∘ₖ K.r a) x A ≤ c*c := comp_bound (K.r_mass a)
    (fun y => (K.r_mass _ y).trans (ENNReal.ofReal_le_ofReal (inv_anti₀ a.property (hq n).le))) x hA
  have hc : Tendsto (fun n => ENNReal.ofReal ((ratRate (higherRat a n)).val-a.val)) atTop (𝓝 0) := by
    simpa [higherRat] using ENNReal.tendsto_ofReal ((approx_spec a).2.2.sub_const a.val)
  have herr : Tendsto (fun n => ENNReal.ofReal ((ratRate (higherRat a n)).val-a.val) *
      (seqR F K a n ∘ₖ K.r a) x A) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le) (fun n => mul_le_mul_right (hle n) _)
    simpa using ENNReal.Tendsto.mul_const hc (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top : c*c ≠ ⊤))
  have hl := (inc_tendsto _ (seqMono F K h a) x hA).add herr
  simp only [← hh, add_zero] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

private theorem extendR_rep (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (K : F.AnalyticKernels) (h : StrictRat F K) (a : PositiveRate) :
    F.RepresentsQC (F.resolvent a.val a.property) (extendR F K h a) := by
  have he (n : ℕ) := F.kernel_laws_qe hD hreg K 1 1 one_pos one_pos a (ratRate (higherRat a n))
  have hqe : ∀ᶠ x in F.qFilter hD, K.r a x = extendR F K h a x := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact extendR_eq_of_row F K h a x fun n => (hx n).2.2.1 ((approx_spec a).2.1 n).le
  exact F.rep_modify hD (ae_iff.mp hqe : F.cap {x | K.r a x ≠ extendR F K h a x} = 0)
    (K.r_rep a) fun _ hx => not_not.mp hx

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem extendR_rat (K : F.AnalyticKernels) (h : StrictRat F K) (q : PositiveRat) :
    extendR F K h (ratRate q) = K.r (ratRate q) := by
  ext1 x
  exact (extendR_eq_of_row F K h _ x fun n =>
    (h x qOne qOne q _).2.2.1 ((approx_spec (ratRate q)).2.1 n).le).symm

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem extendR_conservative (K : F.AnalyticKernels) (h : StrictRat F K)
    (hm : ∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹) (a : PositiveRate) (x : X) :
    extendR F K h a x univ = ENNReal.ofReal a.val⁻¹ := by
  apply tendsto_nhds_unique (inc_tendsto _ (seqMono F K h a) x MeasurableSet.univ)
  simpa only [seqR,hm,higherRat] using ENNReal.tendsto_ofReal ((approx_spec a).2.2.inv₀ a.property.ne')

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem extendR_laws (K : F.AnalyticKernels) (h : StrictRat F K) (a b : PositiveRate) (x : X) :
    let r := extendR F K h
    (r b ∘ₖ r a) x = (r a ∘ₖ r b) x ∧
    (a ≤ b → r a x = r b x + ENNReal.ofReal (b.val-a.val) • (r b ∘ₖ r a) x) := by
  dsimp only
  have hc := fun (a b : PositiveRate) {A : Set X} (hA : MeasurableSet A) =>
    inc_comp _ _ (seqMono F K h a) (seqMono F K h b) x hA
  constructor
  · ext A hA
    apply tendsto_nhds_unique (hc a b hA)
    exact (hc b a hA).congr fun n => congrArg (fun m : Measure X => m A)
      (h x qOne qOne (higherRat a n) (higherRat b n)).2.1
  · intro hab
    rcases hab.eq_or_lt with he | hlt
    · subst b; simp
    ext A hA
    have hav := inc_tendsto _ (seqMono F K h a) x hA
    have hbv := inc_tendsto _ (seqMono F K h b) x hA
    have hd := ENNReal.tendsto_ofReal ((approx_spec b).2.2.sub (approx_spec a).2.2)
    have hfin : (extendR F K h b ∘ₖ extendR F K h a) x A ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (comp_bound (extendR_mass F K h a) (extendR_mass F K h b) x hA)
    have he := hbv.add (ENNReal.Tendsto.mul hd (.inr hfin) (hc a b hA) (.inr ENNReal.ofReal_ne_top))
    apply tendsto_nhds_unique hav
    apply he.congr'
    filter_upwards [((approx_spec a).2.2).eventually_lt (approx_spec b).2.2 (show a.val < b.val from hlt)] with n hn
    exact (congrArg (fun m : Measure X => m A) ((h x qOne qOne _ _).2.2.1 hn.le)).symm

/-- Every positive real rate satisfies the resolvent identity at every point.
The Borel polar enlargement retains the prescribed seed, its complement is
invariant, and the rational transition and mixed laws hold everywhere. -/
theorem strict_resolvent_kernels (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (K : F.AnalyticKernels) {A : Set X} (hA : F.cap A = 0) :
    ∃ J : F.AnalyticKernels, ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ A ⊆ N ∧
      (∀ x ∉ N, (∀ q, J.p (ratTime q) x N = 0) ∧ ∀ a, J.r a x N = 0) ∧
      (∀ x t s a b, J.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x) ∧
      (∀ x a b, (J.r b ∘ₖ J.r a) x = (J.r a ∘ₖ J.r b) x ∧
        (a ≤ b → J.r a x = J.r b x + ENNReal.ofReal (b.val-a.val) • (J.r b ∘ₖ J.r a) x)) ∧
      ((∀ t x, K.p t x univ = 1) → ∀ t x, J.p t x univ = 1) ∧
      ((∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹) → ∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) := by
  obtain ⟨L,N,hm,hn,ha,hv,h,hmP,hmR⟩ := F.strict_rational_kernels hD hreg K hA
  let J : F.AnalyticKernels := { L with
    r := extendR F L h
    r_mass := extendR_mass F L h
    r_rep := extendR_rep F hD hreg L h }
  refine ⟨J,N,hm,hn,ha,?_,?_,fun x a b => extendR_laws F L h a b x,hmP,fun H => extendR_conservative F L h (hmR H)⟩
  · intro x hx
    refine ⟨fun q => (hv x hx q).1,fun a => ?_⟩
    change incKernel _ _ x N = 0
    simp only [inc_apply _ _ _ hm,seqR,fun q => (hv x hx q).2, iSup_const]
  · intro x t s a b
    simpa only [AnalyticKernels.LawsAt,J,extendR_rat F L h] using h x t s a b

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem comp_scaled_right (c : ℝ≥0) (P Q : Kernel X X) :
    P ∘ₖ scaleRows c Q = scaleRows c (P ∘ₖ Q) := by
  ext1 x
  exact Measure.bind_smul _ _ P.aemeasurable

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
private theorem power_mass (P : Kernel X X) {c : ℝ≥0∞} (hm : massLE P c) (n : ℕ) :
    massLE (P^n) (c^n) := by
  induction n with
  | zero => intro x; simp only [pow_zero]; change Measure.dirac x univ ≤ 1; simp
  | succ n ih =>
    intro x
    rw [pow_succ,pow_succ]
    exact comp_bound hm ih x MeasurableSet.univ

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
/-- Kernel-valued positive Neumann expansion. Any upper rate can be used,
including every rational b>a. The remainder is uniformly bounded in row
mass by ((b-a)/b)^n/a. -/
theorem resolvent_power_series (K : F.AnalyticKernels) (a b : PositiveRate) (hab : a < b)
    (hid : ∀ x, K.r a x = K.r b x + ENNReal.ofReal (b.val-a.val) • (K.r b ∘ₖ K.r a) x) :
    K.r a = Kernel.sum (fun n : ℕ =>
      scaleRows ((b.val-a.val).toNNReal^n) (K.r b ^ (n+1))) := by
  let P := K.r b
  let Q := K.r a
  let d := (b.val-a.val).toNNReal
  let c := ENNReal.ofReal b.val⁻¹
  let v := ENNReal.ofReal a.val⁻¹
  have hd : (d:ℝ≥0∞) = ENNReal.ofReal (b.val-a.val) := rfl
  have hkernel : Q = P + scaleRows d (P ∘ₖ Q) := by
    ext1 x; exact hid x
  have hstep (n : ℕ) : (P^n) ∘ₖ Q = P^(n+1) + scaleRows d ((P^(n+1)) ∘ₖ Q) := by
    calc (P^n) ∘ₖ Q = (P^n) ∘ₖ (P + scaleRows d (P ∘ₖ Q)) := congrArg _ hkernel
      _ = _ := by rw [Kernel.comp_add_right,comp_scaled_right,← Kernel.comp_assoc]; rfl
  have hratio : (d:ℝ≥0∞)*c < 1 := by
    rw [hd,← ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), ENNReal.ofReal_lt_one]
    rw [← div_eq_mul_inv,div_lt_one b.property]
    exact sub_lt_self _ a.property
  ext x A hA
  let tail := fun n : ℕ => ((P^n) ∘ₖ Q) x A
  let term := fun n : ℕ => (d:ℝ≥0∞)^n * (P^(n+1)) x A
  have hs (n : ℕ) : tail n = (P^(n+1)) x A + (d:ℝ≥0∞)*tail (n+1) :=
    congrArg (fun k : Kernel X X => k x A) (hstep n)
  have hsum (n : ℕ) : Q x A = ∑ j ∈ Finset.range n, term j + (d:ℝ≥0∞)^n * tail n := by
    induction n with
    | zero => simp [tail,show (1:Kernel X X) = Kernel.id from rfl]
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hs n, mul_add, add_assoc]
      simp only [term, pow_succ, mul_assoc]
  have hrest : Tendsto (fun n => (d:ℝ≥0∞)^n * tail n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => ((d:ℝ≥0∞)*c)^n * v) ?_ (fun _ => bot_le) ?_
    · simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hratio)
        (Or.inr (ENNReal.ofReal_ne_top : v ≠ ∞))
    · intro n
      change (d:ℝ≥0∞)^n * tail n ≤ ((d:ℝ≥0∞)*c)^n*v
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_right (comp_bound (K.r_mass a) (power_mass P (K.r_mass b) n) x hA) _
  have hlim := (ENNReal.summable (f := term)).hasSum.tendsto_sum_nat.add hrest
  simp only [← hsum, add_zero] at hlim
  rw [Kernel.sum_apply' _ _ hA]
  simpa only [scaleRows,Kernel.coe_mk,Measure.smul_apply,smul_eq_mul,ENNReal.coe_pow]
    using (tendsto_nhds_unique tendsto_const_nhds hlim)

omit [CompactSpace X] [T2Space X] [BorelSpace X] [MetrizableSpace X] in
/-- Symmetry of a representing kernel as a measure on the product. -/
theorem RepresentsQC.symmetric_measure {T : V →L[ℝ] V} {K : Kernel X X} [IsFiniteKernel K]
    (hr : F.RepresentsQC T K) (hsym : ∀ f g, inner ℝ (T f) g = inner ℝ f (T g)) :
    (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K := by
  have hrect {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ((μ ⊗ₘ K) (A ×ˢ B)).toReal = inner ℝ (indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ))
        (T (indicatorConstLp 2 hB (measure_ne_top μ B) (1:ℝ))) := by
    let f := B.indicator (fun _ : X => (1:ℝ))
    have hf : MemLp f 2 μ := (memLp_const 1).indicator hB
    have hv := (hr f (measurable_const.indicator hB) ⟨1,fun x => by
      by_cases h : x ∈ B <;> simp [f,h]⟩ hf).2.2
    have he : hf.toLp f = indicatorConstLp 2 hB (measure_ne_top μ B) (1:ℝ) :=
      Lp.ext (hf.coeFn_toLp.trans indicatorConstLp_coeFn.symm)
    rw [he] at hv
    rw [Measure.compProd_apply_prod hA hB,L2.inner_indicatorConstLp_one,
      ← integral_toReal (K.measurable_coe hB).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hv] with x hx
    change _ = ∫ y, B.indicator (1 : X → ℝ) y ∂K x at hx
    rw [integral_indicator_one hB] at hx
    exact hx.symm
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [hrect hA hB,hrect hB hA,← hsym,real_inner_comm]

/-- The simultaneous analytic contract. Rational times have the transition
and mixed laws. The ordered resolvent identity and its positive power series
hold at every positive real rate, with all starts included. -/
structure AnalyticKernels.StrictLaws (K : F.AnalyticKernels) (N : Set X) : Prop where
  borel : MeasurableSet N
  polar : F.cap N = 0
  invariant : ∀ x ∉ N, (∀ q, K.p (ratTime q) x N = 0) ∧ ∀ a, K.r a x N = 0
  rational : ∀ x t s a b, K.LawsAt F (ratTime t) (ratTime s) (ratRate a) (ratRate b) x
  commute : ∀ a b, K.r b ∘ₖ K.r a = K.r a ∘ₖ K.r b
  identity : ∀ a b : PositiveRate, a ≤ b → ∀ x,
    K.r a x = K.r b x + ENNReal.ofReal (b.val-a.val) • (K.r b ∘ₖ K.r a) x
  series : ∀ a b : PositiveRate, a < b → K.r a = Kernel.sum
    (fun n : ℕ => scaleRows ((b.val-a.val).toNNReal^n) (K.r b ^ (n+1)))
  symmetric_p : ∀ t : ℝ≥0, (μ ⊗ₘ (K.p t)).map Prod.swap = μ ⊗ₘ (K.p t)
  symmetric_r : ∀ a, (μ ⊗ₘ (K.r a)).map Prod.swap = μ ⊗ₘ (K.r a)

/-- Choose compatible versions and saturate a prescribed polar set. -/
theorem kernel_laws (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (K : F.AnalyticKernels) {A : Set X} (hA : F.cap A = 0) :
    ∃ J : F.AnalyticKernels, ∃ N, A ⊆ N ∧ J.StrictLaws F N ∧
      ((∀ t x, K.p t x univ = 1) → ∀ t x, J.p t x univ = 1) ∧
      ((∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹) → ∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) := by
  obtain ⟨J,N,hm,hp,ha,hv,hq,hr,hpm,hrm⟩ := F.strict_resolvent_kernels hD hreg K hA
  refine ⟨J,N,ha,⟨hm,hp,hv,hq,?_,fun a b hab x => (hr x a b).2 hab,?_,?_,?_⟩,hpm,hrm⟩
  · intro a b; ext1 x; exact (hr x a b).1
  · exact fun a b hab => F.resolvent_power_series J a b hab (fun x => (hr x a b).2 hab.le)
  · intro t
    rcases eq_zero_or_pos t with h | h
    · subst t
      rw [J.p_zero,Measure.compProd_id,Measure.map_map measurable_swap (show Measurable (Function.diag : X → X × X) from measurable_id.prodMk measurable_id)]
      rfl
    · exact RepresentsQC.symmetric_measure F (J.p_rep t h) (F.semigroup_symm t)
  · exact fun a => RepresentsQC.symmetric_measure F (J.r_rep a) (F.resolvent_symm _ _)

/-- Existence on the compact regular state space with an arbitrary polar seed. -/
theorem exists_analytic_kernels_from (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {A : Set X} (hA : F.cap A = 0) :
    ∃ K : F.AnalyticKernels, ∃ N, A ⊆ N ∧ K.StrictLaws F N := by
  obtain ⟨L⟩ := F.exists_qc_kernel_family hD hreg
  obtain ⟨K,N,hS,hK,-,-⟩ := F.kernel_laws hD hreg L hA
  exact ⟨K,N,hS,hK⟩

/-- The same strict family has unit semigroup mass and normalized resolvent
mass at every point, including the exceptional set. -/
theorem conservative_kernels_from (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (u : D) (hu : F.incl u =ᵐ[μ] (1 : X → ℝ)) (hE : ∀ v, F.energy u v = 0)
    {A : Set X} (hA : F.cap A = 0) :
    ∃ K : F.AnalyticKernels, ∃ N, A ⊆ N ∧ K.StrictLaws F N ∧
      (∀ t x, K.p t x univ = 1) ∧ ∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹ := by
  obtain ⟨L,hp,hr⟩ := F.exists_unit_mass_versions hD hreg u hu hE
  obtain ⟨K,N,hS,hK,hp',hr'⟩ := F.kernel_laws hD hreg L hA
  exact ⟨K,N,hS,hK,hp' hp,hr' hr⟩

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] [IsFiniteMeasure μ] in
/-- For the P6 representation the common invariant complement is inside
the image of the original compact nest. -/
theorem representation_analytic_kernels [StandardBorelSpace X] (c : Coordinates X)
    (B : ℕ → Set X) (hr : F.IsRegularRepresentation c B) :
    let G := F.pushForm c.measurableEmbedding_embed
    ∃ K : G.AnalyticKernels, ∃ N, Nᶜ ⊆ ⋃ n, c.embed '' B n ∧ K.StrictLaws G N := by
  let G := F.pushForm c.measurableEmbedding_embed
  have hseed := (F.representation_seed c B hr).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd,hreg,_⟩ := hr
  obtain ⟨K,N,hs,hK⟩ := G.exists_analytic_kernels_from hd hreg hseed
  exact ⟨K,N,fun x hx => not_not.mp (fun h => hx (hs h)),hK⟩

/-- The analytic existence theorem without a prescribed exceptional subset. -/
theorem exists_analytic_kernels (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) :
    ∃ K : F.AnalyticKernels, ∃ N, K.StrictLaws F N := by
  obtain ⟨K,N,-,hK⟩ := F.exists_analytic_kernels_from hD hreg F.cap_empty
  exact ⟨K,N,hK⟩

/-- The conservative existence theorem without a prescribed exceptional subset. -/
theorem conservative_kernels (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (u : D) (hu : F.incl u =ᵐ[μ] (1 : X → ℝ)) (hE : ∀ v, F.energy u v = 0) :
    ∃ K : F.AnalyticKernels, ∃ N, K.StrictLaws F N ∧ (∀ t x, K.p t x univ = 1) ∧
      ∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹ := by
  obtain ⟨K,N,-,hK,hp,hr⟩ := F.conservative_kernels_from hD hreg u hu hE F.cap_empty
  exact ⟨K,N,hK,hp,hr⟩

/-- The semigroup law also covers either time equal to zero. -/
theorem transition_law_qe (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (K : F.AnalyticKernels) (t s : ℝ≥0) :
    ∀ᶠ x in F.qFilter hD, K.p (t+s) x = (K.p s ∘ₖ K.p t) x := by
  rcases eq_zero_or_pos t with h | ht
  · simp [h,K.p_zero]
  rcases eq_zero_or_pos s with h | hs
  · simp [h,K.p_zero]
  exact (F.kernel_laws_qe hD hreg K t s ht hs (ratRate qOne) (ratRate qOne)).mono fun _ h => h.1

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ] [MetrizableSpace X] in
/-- The row-mass formulation gives Markov kernels for the normalized family. -/
theorem AnalyticKernels.markov_of_mass (K : F.AnalyticKernels)
    (hp : ∀ t x, K.p t x univ = 1) (hr : ∀ a x, K.r a x univ = ENNReal.ofReal a.val⁻¹) :
    (∀ t, IsMarkovKernel (K.p t)) ∧
      ∀ a, IsMarkovKernel (scaleRows a.val.toNNReal (K.r a)) := by
  refine ⟨fun t => ⟨fun x => ⟨hp t x⟩⟩,fun a => ⟨fun x => ⟨?_⟩⟩⟩
  change ENNReal.ofReal a.val * (K.r a x) univ = 1
  rw [hr, ← ENNReal.ofReal_mul a.property.le, mul_inv_cancel₀ a.property.ne',ENNReal.ofReal_one]

end Ginibre.Dirichlet.ClosedForm
