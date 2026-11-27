import Ginibre.Dirichlet.QCRepresentatives
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-! A positive operator with a bounded form-domain lift has a kernel with
quasi-continuous row integrals on a compact regular representation. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

noncomputable section

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

/-- The bound holds for every row, including the rows on the polar exception. -/
def massLE (K : Kernel X X) (c : ℝ≥0∞) : Prop := ∀ x, K x univ ≤ c

/-- Integrate a real test against each row. For bounded Borel tests and finite rows,
all these Bochner integrals are integrals of integrable functions. -/
def act (K : Kernel X X) (f : X → ℝ) : X → ℝ := fun x => ∫ y, f y ∂K x

/-- The row integrals represent the value-space operator for all bounded Borel tests. -/
def RepresentsQC (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : Kernel X X) : Prop :=
  ∀ (f : X → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    ∀ hf : MemLp f 2 μ, F.IsQRep (T (hf.toLp f)) (act K f)

omit [TopologicalSpace X] in
theorem measurable_act (K : Kernel X X) {f : X → ℝ} (hf : Measurable f) :
    Measurable (act K f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable

omit [TopologicalSpace X] in
/-- An everywhere finite row bound gives a finite kernel. -/
theorem massLE.isFiniteKernel {K : Kernel X X} {c : ℝ≥0∞}
    (h : massLE K c) (hc : c < ∞) : IsFiniteKernel K :=
  ⟨⟨c, hc, h⟩⟩

private theorem cap_iUnion_countable {ι : Type*} [Countable ι]
    (hD : F.IsDirichlet) (A : ι → Set X) (hA : ∀ i, F.cap (A i) = 0) :
    F.cap (⋃ i, A i) = 0 := by
  simp only [← F.capacityOuterMeasure_apply hD] at *
  exact measure_iUnion_null hA

private theorem cap_union_null (hD : F.IsDirichlet) {A B : Set X}
    (hA : F.cap A = 0) (hB : F.cap B = 0) : F.cap (A ∪ B) = 0 := by
  refine le_antisymm ((F.cap_union_le hD A B).trans ?_) zero_le
  rw [hA, hB, zero_add]

private theorem qc_add (hD : F.IsDirichlet) {f g : X → ℝ}
    (hf : F.QuasiContinuous f) (hg : F.QuasiContinuous g) : F.QuasiContinuous (f + g) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  exact ⟨fun n => K n ∩ L n, F.capNest_inter hD hK hL,
    fun n => ((hf n).mono inter_subset_left).add ((hg n).mono inter_subset_right)⟩

section Compact

variable [CompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] [IsFiniteMeasure μ]

local notation "Cₓ" => C(X, ℝ)
local notation "V" => Lp ℝ 2 μ
local notation "ι₂" => ContinuousMap.toLp 2 μ ℝ

omit [SecondCountableTopology X] [T2Space X] in
private theorem ae_bound_on_continuous (U : V →L[ℝ] D) {c : ℝ}
    (hpos : ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ F.incl (U v) x)
    (hunit : ∀ v ∈ unitBox μ, ∀ᵐ x ∂μ, F.incl (U v) x ≤ c)
    (f : Cₓ) : ∀ᵐ x ∂μ, |F.incl (U (ι₂ f)) x| ≤ c * ‖f‖ := by
  have h1 : ι₂ (1 : Cₓ) ∈ unitBox μ :=
    (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (1 : Cₓ)).mono
      (fun x hx => show ι₂ (1 : Cₓ) x ∈ Icc (0 : ℝ) 1 by rw [hx]; exact ⟨zero_le_one, le_rfl⟩)
  have hfun (g : Cₓ) (hg : ∀ x, 0 ≤ g x) : ∀ᵐ x ∂μ, 0 ≤ F.incl (U (ι₂ g)) x :=
    hpos _ ((ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) g).mono fun x he => he ▸ hg x)
  have hp : ∀ᵐ x ∂μ, 0 ≤ F.incl (U (ι₂ (‖f‖ • (1 : Cₓ) + f))) x :=
    hfun _ (fun x => by
      change 0 ≤ ‖f‖ * 1 + f x
      have h := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).1
      linarith)
  have hn : ∀ᵐ x ∂μ, 0 ≤ F.incl (U (ι₂ (‖f‖ • (1 : Cₓ) - f))) x :=
    hfun _ (fun x => by
      change 0 ≤ ‖f‖ * 1 - f x
      have h := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).2
      linarith)
  simp only [map_add, map_sub, map_smul] at hp hn
  let v := F.incl (U (ι₂ (1 : Cₓ)))
  let w := F.incl (U (ι₂ f))
  filter_upwards [hp, hn, hunit _ h1, Lp.coeFn_add (‖f‖ • v) w,
    Lp.coeFn_sub (‖f‖ • v) w, Lp.coeFn_smul ‖f‖ v] with x hpx hnx hv ha hs hm
  change 0 ≤ (‖f‖ • v + w) x at hpx
  change 0 ≤ (‖f‖ • v - w) x at hnx
  rw [show (‖f‖ • v + w) x = (‖f‖ • v) x + w x from ha, hm] at hpx
  rw [show (‖f‖ • v - w) x = (‖f‖ • v) x - w x from hs, hm] at hnx
  change ‖f‖ * v x + w x ≥ 0 at hpx
  change ‖f‖ * v x - w x ≥ 0 at hnx
  have hb := mul_le_mul_of_nonneg_left hv (norm_nonneg f)
  rw [abs_le, mul_comm c]
  constructor <;> linarith

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_countable_dense_rational :
    ∃ H : Submodule ℚ Cₓ, Countable H ∧ Dense (H : Set Cₓ) ∧ (1 : Cₓ) ∈ H ∧
      Dense {f : Ici (0 : Cₓ) | (f : Cₓ) ∈ H} := by
  let s : Option (ℕ ⊕ ℕ) → Cₓ
    | none => 1
    | some (.inl n) => denseSeq Cₓ n
    | some (.inr n) => (denseSeq (Ici (0 : Cₓ)) n : Cₓ)
  let H := Submodule.span ℚ (range s)
  have h (n : ℕ) : denseSeq Cₓ n ∈ H :=
    Submodule.subset_span (mem_range_self (f := s) (some (Sum.inl n)))
  have hp (n : ℕ) : denseSeq (Ici (0 : Cₓ)) n ∈ {f : Ici (0 : Cₓ) | (f : Cₓ) ∈ H} :=
    Submodule.subset_span (mem_range_self (f := s) (some (Sum.inr n)))
  exact ⟨H, inferInstance, (denseRange_denseSeq Cₓ).mono (range_subset_iff.mpr h),
    Submodule.subset_span (mem_range_self (f := s) none),
    (denseRange_denseSeq _).mono (range_subset_iff.mpr hp)⟩

omit [SecondCountableTopology X] [T2Space X] in
private theorem exists_countable_reps (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (U : V →L[ℝ] D) {c : ℝ}
    (hpos : ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ F.incl (U v) x)
    (hunit : ∀ v ∈ unitBox μ, ∀ᵐ x ∂μ, F.incl (U v) x ≤ c)
    (H : Submodule ℚ Cₓ) [Countable H] :
    ∃ (u : H → X → ℝ) (N : Set X), MeasurableSet N ∧ F.cap N = 0 ∧
      (∀ h : H, F.IsQRep (F.incl (U (ι₂ (h : Cₓ)))) (u h)) ∧
      ∀ x ∉ N,
        (∀ h k, u (h + k) x = u h x + u k x) ∧
        (∀ h : H, |u h x| ≤ c * ‖(h : Cₓ)‖) ∧
        (∀ h : H, (∀ y, 0 ≤ (h : Cₓ) y) → 0 ≤ u h x) := by
  classical
  choose u hu using fun h : H => F.exists_qrep hD hreg.1 (U (ι₂ (h : Cₓ)))
  let A : H × H → Set X := fun p => {x | u (p.1 + p.2) x ≠ u p.1 x + u p.2 x}
  have hA (p : H × H) : F.cap (A p) = 0 := by
    apply F.quasiContinuous_unique hD (hu (p.1 + p.2)).2.1
      (qc_add F hD (hu p.1).2.1 (hu p.2).2.1)
    apply (hu (p.1 + p.2)).2.2.symm.trans
    simp only [Submodule.coe_add, map_add]
    exact (Lp.coeFn_add _ _).trans ((hu p.1).2.2.add (hu p.2).2.2)
  let B : H → Set X := fun h => {x | c * ‖(h : Cₓ)‖ < |u h x|}
  have hB (h : H) : F.cap (B h) = 0 := by
    have hqc : F.QuasiContinuous (fun x => c * ‖(h : Cₓ)‖ - |u h x|) :=
      QuasiContinuous.comp_continuous F (hu h).2.1
        ((continuous_const (y := c * ‖(h : Cₓ)‖)).sub continuous_abs)
    have hnonneg : ∀ᵐ x ∂μ, 0 ≤ c * ‖(h : Cₓ)‖ - |u h x| := by
      filter_upwards [F.ae_bound_on_continuous U hpos hunit (h : Cₓ), (hu h).2.2]
        with x hb hx
      exact sub_nonneg.mpr (hx ▸ hb)
    simpa only [B, sub_neg] using F.quasiContinuous_nonneg_qe hD hqc hnonneg
  let P := {h : H // ∀ y, 0 ≤ (h : Cₓ) y}
  let C : P → Set X := fun h => {x | u h x < 0}
  have hC (h : P) : F.cap (C h) = 0 := by
    apply F.quasiContinuous_nonneg_qe hD (hu h).2.1
    have hnonneg : ∀ᵐ x ∂μ, 0 ≤ ι₂ (h.1 : Cₓ) x :=
      (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (h.1 : Cₓ)).mono
        fun x hx => hx ▸ h.2 x
    filter_upwards [hpos _ hnonneg, (hu h).2.2] with x hp hx
    exact hx ▸ hp
  have hnull : F.cap ((⋃ p, A p) ∪ (⋃ h, B h) ∪ (⋃ h, C h)) = 0 :=
    cap_union_null F hD
      (cap_union_null F hD (cap_iUnion_countable F hD A hA) (cap_iUnion_countable F hD B hB))
      (cap_iUnion_countable F hD C hC)
  obtain ⟨N, hN, hsub, hcap⟩ := F.exists_borel_polar_superset hnull
  refine ⟨u, N, hN, hcap, hu, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · intro h k
    by_contra hbad
    exact hx (hsub (Or.inl (Or.inl (mem_iUnion.mpr ⟨(h, k), hbad⟩))))
  · intro h
    by_contra! hbad
    exact hx (hsub (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hbad⟩))))
  · intro h hh
    by_contra! hbad
    exact hx (hsub (Or.inr (mem_iUnion.mpr ⟨⟨h, hh⟩, hbad⟩)))

omit [MeasurableSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] in
private theorem extend_positive (H : Submodule ℚ Cₓ) (hd : Dense (H : Set Cₓ))
    (hdp : Dense {f : Ici (0 : Cₓ) | (f : Cₓ) ∈ H}) {c : ℝ} (hc : 0 ≤ c)
    (l : H → ℝ) (ha : ∀ h k, l (h + k) = l h + l k)
    (hb : ∀ h : H, |l h| ≤ c * ‖(h : Cₓ)‖)
    (hp : ∀ h : H, (∀ y, 0 ≤ (h : Cₓ) y) → 0 ≤ l h) :
    ∃ Λ : Cₓ →L[ℝ] ℝ, (∀ h : H, Λ (h : Cₓ) = l h) ∧
      (∀ f, |Λ f| ≤ c * ‖f‖) ∧ (∀ f : Cₓ, 0 ≤ f → 0 ≤ Λ f) := by
  have hzero : l 0 = 0 := by linarith [ha 0 0, show l (0 + 0) = l 0 by rw [add_zero]]
  let a : H →+ ℝ := {toFun := l, map_zero' := hzero, map_add' := ha}
  have hlip : LipschitzWith ⟨c, hc⟩ l := by
    apply LipschitzWith.of_dist_le_mul
    intro h k
    rw [Real.dist_eq, ← show l (h - k) = l h - l k from a.map_sub h k]
    rw [dist_eq_norm]
    exact hb (h - k)
  let g : Cₓ → ℝ := hd.extend l
  have hg : Continuous g := (hd.uniformContinuous_extend hlip.uniformContinuous).continuous
  have hind (h : H) : g (h : Cₓ) = l h := hd.extend_of_ind hlip.uniformContinuous h
  have hadd : ∀ f k : Cₓ, g (f + k) = g f + g k := by
    refine isClosed_property2 hd.denseRange_val (p := fun f k => g (f + k) = g f + g k) ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_fst.add continuous_snd))
        ((hg.comp continuous_fst).add (hg.comp continuous_snd))
    · intro f k
      change g ((f + k : H) : Cₓ) = _
      rw [hind, hind, hind, ha]
  let A : Cₓ →+ ℝ := {toFun := g, map_zero' := (hind 0).trans hzero, map_add' := hadd}
  refine ⟨A.toRealLinearMap hg, hind, ?_, ?_⟩
  · change ∀ f : Cₓ, |g f| ≤ c * ‖f‖
    refine isClosed_property hd.denseRange_val (p := fun f => |g f| ≤ c * ‖f‖) ?_ ?_
    · exact isClosed_le hg.abs (continuous_const.mul continuous_norm)
    · intro h
      rw [hind]
      exact hb h
  · intro f hf
    change 0 ≤ g f
    refine isClosed_property hdp.denseRange_val
      (p := fun k : Ici (0 : Cₓ) => 0 ≤ g (k : Cₓ))
      (isClosed_le continuous_const (hg.comp continuous_subtype_val)) ?_ ⟨f, hf⟩
    intro ⟨k, hk⟩
    change 0 ≤ g (k : Cₓ)
    rw [hind (⟨k, hk⟩ : H)]
    exact hp ⟨k, hk⟩ k.2

private def compactFunctional (Λ : Cₓ →L[ℝ] ℝ) (hΛ : ∀ f : Cₓ, 0 ≤ f → 0 ≤ Λ f) :
    C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := Λ f.toContinuousMap
  map_add' _ _ := Λ.map_add _ _
  map_smul' _ _ := Λ.map_smul _ _
  monotone' f g h := by
    have hp := hΛ (g.toContinuousMap - f.toContinuousMap) (sub_nonneg.mpr h)
    rwa [map_sub, sub_nonneg] at hp

omit [MeasurableSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] in
private theorem approximants (H : Submodule ℚ Cₓ) (hd : Dense (H : Set Cₓ)) (f : Cₓ) :
    ∃ h : ℕ → H, Tendsto (fun n => (h n : Cₓ)) atTop (𝓝 f) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (hd f)
  exact ⟨fun n => ⟨s n, hs n⟩, ht⟩

private theorem exists_row_functionals (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (U : V →L[ℝ] D) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ F.incl (U v) x)
    (hunit : ∀ v ∈ unitBox μ, ∀ᵐ x ∂μ, F.incl (U v) x ≤ c) :
    ∃ (Λ : X → Cₓ →L[ℝ] ℝ) (H : Submodule ℚ Cₓ), Countable H ∧ Dense (H : Set Cₓ) ∧
      (∀ x, ∀ f : Cₓ, 0 ≤ f → 0 ≤ Λ x f) ∧
      (∀ x f, |Λ x f| ≤ c * ‖f‖) ∧
      (∀ f, Measurable fun x => Λ x f) ∧
      ∀ h : H, F.IsQRep (F.incl (U (ι₂ (h : Cₓ)))) (fun x => Λ x (h : Cₓ)) := by
  classical
  obtain ⟨H, hcount, hd, -, hdp⟩ := exists_countable_dense_rational (X := X)
  let : Countable H := hcount
  obtain ⟨u, N, hN, hnull, hu, hgood⟩ := F.exists_countable_reps hD hreg U hpos hunit H
  let l (x : X) (h : H) : ℝ := Nᶜ.indicator (u h) x
  have hl (x : X) : ∃ Λ : Cₓ →L[ℝ] ℝ, (∀ h : H, Λ (h : Cₓ) = l x h) ∧
      (∀ f, |Λ f| ≤ c * ‖f‖) ∧ (∀ f : Cₓ, 0 ≤ f → 0 ≤ Λ f) := by
    by_cases hx : x ∈ N
    · refine ⟨0, fun h => ?_, fun f => ?_, fun _ _ => le_rfl⟩
      · simp [l, hx]
      · simpa using mul_nonneg hc (norm_nonneg f)
    · simpa only [l, indicator_of_mem (mem_compl hx)] using
        extend_positive H hd hdp hc (fun h => u h x) (hgood x hx).1
          (hgood x hx).2.1 (hgood x hx).2.2
  choose Λ hΛ hbound hnonneg using hl
  have hlm (h : H) : Measurable fun x => Λ x (h : Cₓ) := by
    simpa only [hΛ] using ((hu h).1.indicator hN.compl : Measurable (Nᶜ.indicator (u h)))
  have hm (f : Cₓ) : Measurable fun x => Λ x f := by
    obtain ⟨s, hs⟩ := approximants H hd f
    apply measurable_of_tendsto_metrizable (fun n => hlm (s n))
    exact tendsto_pi_nhds.mpr fun x => ((Λ x).continuous.tendsto f).comp hs
  refine ⟨Λ, H, hcount, hd, hnonneg, hbound, hm, fun h => ?_⟩
  apply IsQRep.congr_of_cap_eq_zero F hD hnull (hu h) (hlm h)
  intro x hx
  change u h x = Λ x (h : Cₓ)
  rw [hΛ, show l x h = Nᶜ.indicator (u h) x from rfl, indicator_of_mem hx]

omit [SecondCountableTopology X] [T2Space X] [IsFiniteMeasure μ] in
private theorem isQRep_of_pointwise_limit (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {u : ℕ → D} {v : D} (hu : Tendsto u atTop (𝓝 v))
    {g : ℕ → X → ℝ} {f : X → ℝ} (hg : ∀ n, F.IsQRep (F.incl (u n)) (g n))
    (hm : Measurable f) (hgf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    F.IsQRep (F.incl v) f := by
  obtain ⟨w, hw⟩ := F.exists_qrep hD hreg.1 v
  obtain ⟨k, hk, hcap⟩ := F.exists_qe_tendsto_subseq hD hu (fun n => (hg n).2.1)
      hw.2.1 (fun n => (hg n).2.2) hw.2.2
  apply IsQRep.congr_of_cap_eq_zero F hD hcap hw hm
  intro x hx
  have hkw : Tendsto (fun j => g (k j) x) atTop (𝓝 (w x)) :=
    not_not.mp hx
  exact tendsto_nhds_unique hkw ((hgf x).comp hk.tendsto_atTop)

variable [MetrizableSpace X]

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] in
private theorem measurable_measure_of_continuous_integrals (M : X → Measure X)
    [∀ x, IsFiniteMeasure (M x)]
    (hM : ∀ f : Cₓ, Measurable fun x => ∫ y, f y ∂M x) :
    Measurable M := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hclosed (s : Set X) (hs : IsClosed s) : Measurable fun x => M x s := by
    let φ (n : ℕ) : Cₓ :=
      ⟨fun y => (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) s y : ℝ),
        NNReal.continuous_coe.comp (thickenedIndicator _ s).continuous⟩
    have hm : Measurable fun x => (M x).real s := by
      apply measurable_of_tendsto_metrizable (fun n => hM (φ n))
      exact tendsto_pi_nhds.mpr fun x =>
        tendsto_integral_thickenedIndicator_of_isClosed (M x) hs
          (fun n => Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm.ennreal_ofReal
  exact Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun s hs => hclosed s hs) (hclosed univ isClosed_univ)

/-- The Riesz kernel with the prescribed bound and QC row action on every continuous test. -/
theorem exists_qcOperatorKernel_continuous (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (U : V →L[ℝ] D) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ F.incl (U v) x)
    (hunit : ∀ v ∈ unitBox μ, ∀ᵐ x ∂μ, F.incl (U v) x ≤ c) :
    ∃ K : Kernel X X, massLE K (ENNReal.ofReal c) ∧
      ∀ f : Cₓ, F.IsQRep (F.incl (U (ι₂ f))) (act K f) := by
  obtain ⟨Λ, H, -, hd, hp, hb, hm, hrep⟩ := F.exists_row_functionals hD hreg U hc hpos hunit
  let L (x : X) := compactFunctional (Λ x) (hp x)
  let M (x : X) : Measure X := RealRMK.rieszMeasure (L x)
  let (x : X) : IsFiniteMeasure (M x) := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (L x)))
  have hint (f : Cₓ) (x : X) : (∫ y, f y ∂M x) = Λ x f :=
    RealRMK.integral_rieszMeasure (L x) ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hM : Measurable M := measurable_measure_of_continuous_integrals M fun f => by
    simpa only [hint] using hm f
  let K : Kernel X X := ⟨M, hM⟩
  have hact (f : Cₓ) (x : X) : act K f x = Λ x f := hint f x
  refine ⟨K, fun x => ?_, fun f => ?_⟩
  · let o : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace (1 : Cₓ)⟩
    have hnorm : ‖(1 : Cₓ)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (fun _ => by simp)
    refine (RealRMK.rieszMeasure_le_of_eq_one (L x) (f := o)
      (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)).trans ?_
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      ((hb x 1).trans (by simpa using mul_le_mul_of_nonneg_left hnorm hc)))
  · obtain ⟨s, hs⟩ := approximants H hd f
    apply F.isQRep_of_pointwise_limit hD hreg (u := fun n => U (ι₂ (s n : Cₓ)))
      ((U.continuous.comp (ι₂).continuous).tendsto f |>.comp hs)
      (g := fun n => act K (s n : Cₓ))
    · intro n
      rw [show act K (s n : Cₓ) = fun x => Λ x (s n : Cₓ) from funext (hact _)]
      exact hrep (s n)
    · exact measurable_act K f.continuous.measurable
    · intro x
      simpa only [hact, Function.comp_def] using ((Λ x).continuous.tendsto f).comp hs

private def RepresentsTest (U : V →L[ℝ] D) (K : Kernel X X) (f : X → ℝ) : Prop :=
  ∀ hf : MemLp f 2 μ, F.IsQRep (F.incl (U (hf.toLp f))) (act K f)

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ]
  [MetrizableSpace X] in
private theorem RepresentsTest.add (hD : F.IsDirichlet) {U : V →L[ℝ] D}
    {K : Kernel X X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfi : ∀ x, Integrable f (K x)) (hgi : ∀ x, Integrable g (K x))
    (hF : F.RepresentsTest U K f) (hG : F.RepresentsTest U K g) :
    F.RepresentsTest U K (f + g) := by
  intro h
  have hv : h.toLp (f + g) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  have ha : act K (f + g) = act K f + act K g :=
    funext fun x => integral_add (hfi x) (hgi x)
  rw [hv, map_add, map_add, ha]
  exact ⟨(hF hf).1.add (hG hg).1, qc_add F hD (hF hf).2.1 (hG hg).2.1,
    (Lp.coeFn_add _ _).trans ((hF hf).2.2.add (hG hg).2.2)⟩

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ]
  [MetrizableSpace X] in
private theorem RepresentsTest.smul {U : V →L[ℝ] D} {K : Kernel X X} {f : X → ℝ}
    (hf : MemLp f 2 μ) (c : ℝ) (hF : F.RepresentsTest U K f) :
    F.RepresentsTest U K (c • f) := by
  intro h
  have hv : h.toLp (c • f) = c • hf.toLp f := MemLp.toLp_const_smul c hf
  have ha : act K (c • f) = c • act K f := funext fun x => integral_smul c f
  rw [hv, map_smul, map_smul, ha]
  have hqc : F.QuasiContinuous (c • act K f) :=
    QuasiContinuous.comp_continuous F (hF hf).2.1 (continuous_const.mul continuous_id)
  exact ⟨(hF hf).1.const_smul c, hqc,
    (Lp.coeFn_smul _ _).trans ((hF hf).2.2.fun_comp (c • ·))⟩

omit [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] in
private theorem representsTest_of_bounded_tendsto (hD : F.IsDirichlet)
    (hreg : F.RegularOnCompact) {U : V →L[ℝ] D} {K : Kernel X X} [IsFiniteKernel K]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (C : ℝ) (hC : ∀ n x, |f n x| ≤ C)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hr : ∀ n, F.RepresentsTest U K (f n)) : F.RepresentsTest U K g := by
  intro hpg
  have hpf (n : ℕ) : MemLp (f n) 2 μ :=
    MemLp.of_bound (hf n).aestronglyMeasurable C (ae_of_all _ (hC n))
  have hui : UnifIntegrable f 2 μ := by
    apply (unifIntegrable_const (ι := ℕ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num) (memLp_const (μ := μ) C)).ae_mono (fun n => (hpf n).aestronglyMeasurable)
    intro n
    exact ae_of_all _ fun x => by
      rw [enorm_le_iff_norm_le]
      exact (hC n x).trans (le_abs_self C)
  have hLp : Tendsto (fun n => (hpf n).toLp (f n)) atTop (𝓝 (hpg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hpf g hpg]
    exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (hpf n).aestronglyMeasurable) hpg hui (ae_of_all _ ht)
  refine F.isQRep_of_pointwise_limit hD hreg ((U.continuous.tendsto _).comp hLp)
    (fun n => hr n (hpf n)) (measurable_act K hg) ?_
  intro x
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hf n).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ (hC n)) (ae_of_all _ ht)

omit [SecondCountableTopology X] [T2Space X] [MetrizableSpace X] in
private theorem representsTest_continuous {U : V →L[ℝ] D} {K : Kernel X X}
    (hr : ∀ f : Cₓ, F.IsQRep (F.incl (U (ι₂ f))) (act K f)) (f : Cₓ) :
    F.RepresentsTest U K f := by
  intro hf
  have he : hf.toLp f = ι₂ f :=
    Lp.ext (hf.coeFn_toLp.trans (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) f).symm)
  rw [he]
  exact hr f

local notation "oneOn" => (fun s : Set X => Set.indicator s (1 : X → ℝ))

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X]
  [BorelSpace X] [MetrizableSpace X] in
private theorem memLp_oneOn {s : Set X} (hs : MeasurableSet s) :
    MemLp (oneOn s) 2 μ := (memLp_const (1 : ℝ)).indicator hs

omit [SecondCountableTopology X] [T2Space X] in
private theorem representsTest_oneOn (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {U : V →L[ℝ] D} {K : Kernel X X} [IsFiniteKernel K]
    (hr : ∀ f : Cₓ, F.IsQRep (F.incl (U (ι₂ f))) (act K f))
    {s : Set X} (hs : MeasurableSet s) : F.RepresentsTest U K (oneOn s) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hclosed (t : Set X) (ht : IsClosed t) : F.RepresentsTest U K (oneOn t) := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    let g (n : ℕ) : Cₓ := ⟨fun x => (thickenedIndicator (hp n) t x : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator _ t).continuous⟩
    have ht' := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hp
      (show Tendsto δ atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat) t)
    apply F.representsTest_of_bounded_tendsto hD hreg
      (f := fun n x => g n x) (fun n => (g n).continuous.measurable)
      (measurable_const.indicator ht.measurableSet) 1
    · intro n x
      change |(thickenedIndicator (hp n) t x : ℝ)| ≤ 1
      rw [abs_of_nonneg (NNReal.zero_le_coe)]
      exact_mod_cast thickenedIndicator_le_one (hp n) t x
    · intro x
      have hx := (NNReal.continuous_coe.tendsto _).comp (ht' x)
      change Tendsto (fun n => (thickenedIndicator (hp n) t x : ℝ)) atTop
        (𝓝 (((closure t).indicator (1 : X → ℝ≥0) x : ℝ≥0) : ℝ)) at hx
      have he : (((closure t).indicator (1 : X → ℝ≥0) x : ℝ≥0) : ℝ) = oneOn t x := by
        rw [ht.closure_eq]
        by_cases h : x ∈ t <;> simp [h]
      rw [he] at hx
      exact hx
    · exact fun n => F.representsTest_continuous hr (g n)
  have hone := F.representsTest_continuous hr (1 : Cₓ)
  have hzero : F.RepresentsTest U K (0 : X → ℝ) := by
    have he : oneOn (∅ : Set X) = (0 : X → ℝ) := by
      funext x
      exact indicator_of_notMem (notMem_empty x) _
    exact he ▸ hclosed ∅ isClosed_empty
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => F.RepresentsTest U K (oneOn t))
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (hclosed ∅ isClosed_empty) hclosed ?_ ?_ s hs
  · intro t ht hrep
    have hti (x : X) : Integrable (oneOn t) (K x) := (integrable_const _).indicator ht
    have he : oneOn tᶜ = (1 : X → ℝ) + (-1 : ℝ) • oneOn t := by
      ext x
      by_cases hx : x ∈ t <;> simp [hx]
    rw [he]
    exact RepresentsTest.add F hD (memLp_const (1 : ℝ))
      ((memLp_oneOn (μ := μ) ht).const_smul (-1 : ℝ))
      (fun _ => integrable_const _) (fun x => Integrable.smul (-1 : ℝ) (hti x))
      hone (RepresentsTest.smul F (memLp_oneOn ht) (-1) hrep)
  · intro t hdisj hmeas hall
    let g (n : ℕ) : X → ℝ := ∑ i ∈ Finset.range n, oneOn (t i)
    have hgm (n : ℕ) : Measurable (g n) := by
      have h : ∀ i ∈ Finset.range n, Measurable (oneOn (t i)) :=
        fun i _ => measurable_const.indicator (hmeas i)
      have hh := Finset.measurable_sum (Finset.range n) h
      change Measurable (fun x => g n x)
      simpa only [g, Finset.sum_apply] using hh
    have hgr (n : ℕ) : F.RepresentsTest U K (g n) := by
      induction n with
      | zero => simpa [g] using hzero
      | succ n ih =>
        rw [show g (n + 1) = g n + oneOn (t n) from Finset.sum_range_succ _ _]
        refine RepresentsTest.add F hD ?_ (memLp_oneOn (hmeas n)) ?_
          (fun _ => (integrable_const _).indicator (hmeas n)) ih (hall n)
        · exact memLp_finsetSum' _ fun i _ => memLp_oneOn (hmeas i)
        · intro x
          exact integrable_finsetSum' _ fun i _ => (integrable_const _).indicator (hmeas i)
    have hsingle {x : X} {i : ℕ} (hx : x ∈ t i) (n : ℕ) :
        g n x = if i < n then 1 else 0 := by
      simp only [g, Finset.sum_apply]
      by_cases hi : i < n
      · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
        · simp [hx]
        · intro j _ hj
          exact indicator_of_notMem (fun h => Set.disjoint_left.mp (hdisj hj) h hx) _
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j hj => indicator_of_notMem ?_ _
        intro h
        have hji : j ≠ i := fun hji => hi (hji ▸ Finset.mem_range.mp hj)
        exact Set.disjoint_left.mp (hdisj hji) h hx
    have hnone {x : X} (hx : x ∉ ⋃ i, t i) (n : ℕ) : g n x = 0 := by
      simp only [g, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) _
    refine F.representsTest_of_bounded_tendsto hD hreg hgm
      (measurable_const.indicator (MeasurableSet.iUnion hmeas)) 1 ?_ ?_ hgr
    · intro n x
      by_cases hx : x ∈ ⋃ i, t i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        rw [hsingle hi n]
        split <;> norm_num
      · simp [hnone hx n]
    · intro x
      change Tendsto (fun n => g n x) atTop (𝓝 ((⋃ i, t i).indicator (1 : X → ℝ) x))
      by_cases hx : x ∈ ⋃ i, t i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        rw [indicator_of_mem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop i] with n hn
        simp only [hsingle hi n, hn, ite_true, Pi.one_apply]
      · rw [indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun n => (hnone hx n).symm

omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X]
  [MetrizableSpace X] in
private theorem representsTest_simple (hD : F.IsDirichlet) {U : V →L[ℝ] D}
    {K : Kernel X X} [IsFiniteKernel K]
    (hr : ∀ t : Set X, MeasurableSet t → F.RepresentsTest U K (oneOn t))
    (f : SimpleFunc X ℝ) : F.RepresentsTest U K f := by
  induction f using SimpleFunc.induction with
  | const c hs =>
    rename_i s
    have h : (⇑(SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0))) =
        c • oneOn s := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [h]
    exact RepresentsTest.smul F (memLp_oneOn hs) c (hr s hs)
  | add _ hf hg =>
    rename_i f g
    exact RepresentsTest.add F hD
      (SimpleFunc.memLp_of_finite_measure_preimage 2 (fun _ _ => measure_lt_top _ _))
      (SimpleFunc.memLp_of_finite_measure_preimage 2 (fun _ _ => measure_lt_top _ _))
      (fun _ => SimpleFunc.integrable_iff.mpr (fun _ _ => measure_lt_top _ _))
      (fun _ => SimpleFunc.integrable_iff.mpr (fun _ _ => measure_lt_top _ _)) hf hg

/-- The same finite Riesz kernel represents the operator on every bounded Borel test. -/
theorem exists_qcOperatorKernel (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (U : V →L[ℝ] D) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ F.incl (U v) x)
    (hunit : ∀ v ∈ unitBox μ, ∀ᵐ x ∂μ, F.incl (U v) x ≤ c) :
    ∃ K : Kernel X X, massLE K (ENNReal.ofReal c) ∧ RepresentsQC F (F.incl.comp U) K := by
  classical
  obtain ⟨K, hK, hr⟩ := F.exists_qcOperatorKernel_continuous hD hreg U hc hpos hunit
  let : IsFiniteKernel K := hK.isFiniteKernel ENNReal.ofReal_lt_top
  refine ⟨K, hK, fun g hg ⟨C, hC⟩ => ?_⟩
  let s : Set ℝ := range g ∪ {0}
  have h0 : (0 : ℝ) ∈ s := Or.inr rfl
  let f (n : ℕ) := SimpleFunc.approxOn g hg s 0 h0 n
  exact F.representsTest_of_bounded_tendsto hD hreg (f := fun n => f n)
    (fun n => (f n).measurable) hg (C + C)
    (fun n x => (SimpleFunc.norm_approxOn_zero_le hg h0 x n).trans (add_le_add (hC x) (hC x)))
    (fun x => SimpleFunc.tendsto_approxOn hg h0 (subset_closure (Or.inl (mem_range_self x))))
    (fun n => F.representsTest_simple hD (fun _ hs => F.representsTest_oneOn hD hreg hr hs) (f n))

omit [SecondCountableTopology X] [T2Space X] [IsFiniteMeasure μ] [MetrizableSpace X] in
private theorem continuous_row_integral (ν : Measure X) [IsFiniteMeasure ν] :
    Continuous (fun f : Cₓ => ∫ y, f y ∂ν) := by
  let J := ContinuousMap.toLp (E := ℝ) 1 ν ℝ
  have he (f : Cₓ) : (∫ y, J f y ∂ν) = ∫ y, f y ∂ν :=
    integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) ν (𝕜 := ℝ) f)
  exact (continuous_integral.comp J.continuous).congr he

/-- Finite kernels representing the same operator have equal rows off one Borel polar set. -/
theorem representsQC_unique (hD : F.IsDirichlet) {T : V →L[ℝ] V}
    {K L : Kernel X X} [IsFiniteKernel K] [IsFiniteKernel L]
    (hK : RepresentsQC F T K) (hL : RepresentsQC F T L) :
    ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ ∀ x ∉ N, K x = L x := by
  obtain ⟨H, hcount, hd, _, _⟩ := exists_countable_dense_rational (X := X)
  let : Countable H := hcount
  let A (h : H) : Set X := {x | act K (h : Cₓ) x ≠ act L (h : Cₓ) x}
  have hA (h : H) : F.cap (A h) = 0 := by
    let f : Cₓ := h
    have hm : Measurable f := f.continuous.measurable
    have hb : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨‖f‖, f.norm_coe_le_norm⟩
    have hf : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable ‖f‖
      (ae_of_all _ f.norm_coe_le_norm)
    exact F.quasiContinuous_unique hD (hK f hm hb hf).2.1 (hL f hm hb hf).2.1
      ((hK f hm hb hf).2.2.symm.trans (hL f hm hb hf).2.2)
  obtain ⟨N, hm, hsub, hN⟩ := F.exists_borel_polar_superset (cap_iUnion_countable F hD A hA)
  refine ⟨N, hm, hN, fun x hx => ?_⟩
  have he (f : Cₓ) : (∫ y, f y ∂K x) = ∫ y, f y ∂L x := by
    refine isClosed_property hd.denseRange_val
      (p := fun f : Cₓ => (∫ y, f y ∂K x) = ∫ y, f y ∂L x)
      (isClosed_eq (continuous_row_integral (K x)) (continuous_row_integral (L x))) ?_ f
    intro h
    by_contra hne
    exact hx (hsub (mem_iUnion.mpr ⟨h, hne⟩))
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => he f.toContinuousMap

end Compact
end
end Ginibre.Dirichlet.ClosedForm
