import Ginibre.Fluct.PalmFactorialCore
import Ginibre.Dyn.FiniteOrbit

/-! Compact factorial approximations in the ordinary reduced Palm form. -/

namespace Ginibre.Fluct.Palm

open Filter Function Set MeasureTheory Finset
open scoped ContDiff ENNReal RealInnerProductSpace Topology
open Ginibre.ConfSpace (Conf ofTuple)
open GinibrePalm (palmLaw)
open Ginibre.Core (Csector IsLocal)
open Ginibre.Dyn
open RelativeForm (RelDom relativeForm)
open Ginibre.Static (IsL2)

noncomputable section

open private subsetConfig subsetConfig_measure subsetDifference subsetDifference_insert
  localCoeff localCoeff_eq orderedSubsetEquiv orderedSubsetEquiv_range
  from Ginibre.Dyn.FiniteOrbit

section Finite

variable {α : Type*} [DecidableEq α]

/-- Independent retention on the slots of a finite set, evaluated on a real test of
the retained subset. -/
def bernoulliSubsetAverage (f : Finset α → ℝ) (p : α → ℝ) (s : Finset α) : ℝ :=
  ∑ a ∈ s.powerset, (∏ i ∈ a, p i) * (∏ i ∈ s \ a, (1 - p i)) * f a

private theorem sum_retention_powerset_insert {i : α} {s : Finset α} (hi : i ∉ s)
    (g : Finset α → ℝ) :
    (∑ a ∈ (insert i s).powerset, g a) =
      (∑ a ∈ s.powerset, g a) + ∑ a ∈ s.powerset, g (insert i a) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact hi (mem_powerset.mp ha (mem_insert_self _ _))
  rw [Finset.powerset_insert, sum_union hd, sum_image]
  intro a ha b hb he
  apply congrArg (fun t : Finset α => t.erase i) at he
  have hia : i ∉ a := fun h => hi (mem_powerset.mp ha h)
  have hib : i ∉ b := fun h => hi (mem_powerset.mp hb h)
  simpa [erase_insert, erase_eq_of_notMem hia, erase_eq_of_notMem hib] using he

private theorem bernoulliSubsetAverage_insert {i : α} {s : Finset α} (hi : i ∉ s)
    (f : Finset α → ℝ) (p : α → ℝ) :
    bernoulliSubsetAverage f p (insert i s) =
      (1 - p i) * bernoulliSubsetAverage f p s +
      p i * bernoulliSubsetAverage (fun a => f (insert i a)) p s := by
  unfold bernoulliSubsetAverage
  rw [sum_retention_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have hia : i ∉ a := fun h => hi (mem_powerset.mp ha h)
    rw [show insert i s \ a = insert i (s \ a) by ext j; by_cases h : j = i <;> simp_all,
      Finset.prod_insert (fun h => hi (Finset.mem_sdiff.mp h).1)]
    ring
  · apply sum_congr rfl
    intro a ha
    have hia : i ∉ a := fun h => hi (mem_powerset.mp ha h)
    rw [Finset.prod_insert hia, show insert i s \ insert i a = s \ a by ext j; by_cases h : j = i <;> simp_all]
    ring

/-- The real Möbius coefficient of the retained-subset test. -/
def retentionDifference (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  (subsetDifference (fun a => (f a : ℂ)) s).re

omit [DecidableEq α] in
theorem retentionDifference_eq_sum (f : Finset α → ℝ) (s : Finset α) :
    retentionDifference f s = ∑ a ∈ s.powerset, (-1 : ℝ) ^ (s.card - a.card) * f a := by
  unfold retentionDifference subsetDifference
  have he (a : Finset α) :
      (-1 : ℂ) ^ (s.card - a.card) * (f a : ℂ) =
        ((-1 : ℝ) ^ (s.card - a.card) * f a : ℝ) := by push_cast; norm_num
  simp_rw [he, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem retentionDifference_insert {i : α} {s : Finset α} (hi : i ∉ s)
    (f : Finset α → ℝ) :
    retentionDifference f (insert i s) =
      retentionDifference (fun a => f (insert i a) - f a) s := by
  unfold retentionDifference
  rw [subsetDifference_insert hi]
  simp only [Complex.ofReal_sub]

private theorem bernoulliSubsetAverage_sub (f g : Finset α → ℝ) (p : α → ℝ) (s : Finset α) :
    bernoulliSubsetAverage (fun a => f a - g a) p s =
      bernoulliSubsetAverage f p s - bernoulliSubsetAverage g p s := by
  simp only [bernoulliSubsetAverage, mul_sub, sum_sub_distrib]

/-- Expanding the nonretention factors gives the finite Möbius expansion. -/
theorem bernoulliSubsetAverage_eq_expansion (f : Finset α → ℝ) (p : α → ℝ) (s : Finset α) :
    bernoulliSubsetAverage f p s = ∑ a ∈ s.powerset, (∏ i ∈ a, p i) * retentionDifference f a := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [bernoulliSubsetAverage, retentionDifference_eq_sum]
  | insert i s hi ih =>
    rw [bernoulliSubsetAverage_insert hi, sum_retention_powerset_insert hi]
    have he :
        (∑ a ∈ s.powerset, (∏ j ∈ insert i a, p j) * retentionDifference f (insert i a)) =
          p i * ∑ a ∈ s.powerset, (∏ j ∈ a, p j) *
            retentionDifference (fun a => f (insert i a) - f a) a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have hia : i ∉ a := fun h => hi (mem_powerset.mp ha h)
      rw [Finset.prod_insert hia, retentionDifference_insert hia]
      ring
    rw [he, ← ih f, ← ih (fun a => f (insert i a) - f a), bernoulliSubsetAverage_sub]
    ring

theorem bernoulliSubsetAverage_one (p : α → ℝ) (s : Finset α) :
    bernoulliSubsetAverage (fun _ => 1) p s = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [bernoulliSubsetAverage]
  | insert i s hi ih =>
    rw [bernoulliSubsetAverage_insert hi, ih]
    ring

theorem bernoulliSubsetAverage_mem_Icc {f : Finset α → ℝ} {p : α → ℝ} (s : Finset α)
    (hf : ∀ a ⊆ s, f a ∈ Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, p i ∈ Icc (0 : ℝ) 1) :
    bernoulliSubsetAverage f p s ∈ Icc (0 : ℝ) 1 := by
  have hw (a : Finset α) (ha : a ∈ s.powerset) :
      0 ≤ (∏ i ∈ a, p i) * ∏ i ∈ s \ a, (1 - p i) :=
    mul_nonneg (prod_nonneg fun i hi => (hp i (mem_powerset.mp ha hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2)
  refine ⟨sum_nonneg fun a ha => mul_nonneg (hw a ha) (hf a (mem_powerset.mp ha)).1, ?_⟩
  rw [← bernoulliSubsetAverage_one p s]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hf a (mem_powerset.mp ha)).2 (hw a ha)

end Finite

/-! ## Ordered retention kernels -/

/-- The subset test is zero when its number of retained slots exceeds the cutoff. -/
def retainAtMost (M : ℕ) (F : Conf → ℝ) (η : Conf) : ℝ :=
  if η.toMeasure univ ≤ (M : ℝ≥0∞) then F η else 0

private theorem retainAtMost_subsetConfig {α : Type*} (M : ℕ) (F : Conf → ℝ)
    (x : α → ℂ) (a : Finset α) :
    retainAtMost M F (subsetConfig x a) = if a.card ≤ M then F (subsetConfig x a) else 0 := by
  have h : (subsetConfig x a).toMeasure univ = (a.card : ℝ≥0∞) := by
    rw [subsetConfig_measure]
    simp [Measure.coe_finsetSum]
  simp [retainAtMost, h]

/-- The order-`k` kernel of (4.3), divided by `k!` for ordered occurrences. -/
def retentionOrderedKernel (M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) (k : ℕ)
    (x : Fin k → ℂ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * (∏ i, φ (x i)) *
    (localCoeff (fun η => (retainAtMost M F η : ℂ)) k x).re

theorem retentionOrderedKernel_eq (M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) (k : ℕ)
    (x : Fin k → ℂ) :
    retentionOrderedKernel M φ F k x =
      (k.factorial : ℝ)⁻¹ * (∏ i, φ (x i)) *
        ∑ a ∈ (univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ (k - a.card) * (if a.card ≤ M then F (subsetConfig x a) else 0) := by
  unfold retentionOrderedKernel localCoeff
  rw [← retentionDifference, retentionDifference_eq_sum]
  simp_rw [retainAtMost_subsetConfig, card_univ, Fintype.card_fin]

theorem retentionOrderedKernel_contDiff {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {F : Conf → ℝ} (hF : Ginibre.Core.FullSmooth F) (M k : ℕ) :
    ContDiff ℝ ∞ (retentionOrderedKernel M φ F k) := by
  classical
  have he := funext (retentionOrderedKernel_eq M φ F k)
  rw [he]
  apply ContDiff.mul
  · apply contDiff_const.mul
    exact contDiff_prod fun i _ => hφ.comp (contDiff_apply ℝ ℂ i)
  · refine ContDiff.sum fun a _ => contDiff_const.mul ?_
    split
    · unfold subsetConfig
      exact (hF a.card).comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℂ _)
    · exact contDiff_const

theorem retentionOrderedKernel_zero {φ : ℂ → ℝ} {k : ℕ} (M : ℕ) (F : Conf → ℝ)
    {x : Fin k → ℂ} {i : Fin k} (hi : φ (x i) = 0) :
    retentionOrderedKernel M φ F k x = 0 := by
  have h : (∏ j, φ (x j)) = 0 := prod_eq_zero (mem_univ i) hi
  simp [retentionOrderedKernel, h]

theorem retentionOrderedKernel_compactSupport {φ : ℂ → ℝ} (hφ : HasCompactSupport φ)
    (M : ℕ) (F : Conf → ℝ) (k : ℕ) :
    HasCompactSupport (retentionOrderedKernel M φ F k) := by
  apply HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin k => hφ.isCompact)
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ tsupport φ := by
    simpa only [mem_univ_pi, not_forall] using hx
  exact retentionOrderedKernel_zero M F (notMem_support.mp (fun h => hi (subset_tsupport _ h)))

private theorem sum_retentionOrderedKernel_subset {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) (k : ℕ) (x : α → ℂ) :
    (∑ i : Fin k ↪ α, retentionOrderedKernel M φ F k (x ∘ i)) =
      ∑ a ∈ (univ : Finset α).powersetCard k,
        (∏ i ∈ a, φ (x i)) * retentionDifference (fun b => retainAtMost M F (subsetConfig x b)) a := by
  classical
  rw [← (orderedSubsetEquiv α k).sum_comp (fun i => retentionOrderedKernel M φ F k (x ∘ i))]
  rw [Fintype.sum_prod_type]
  have he (a : Set.powersetCard α k) (σ : Equiv.Perm (Fin k)) :
      retentionOrderedKernel M φ F k (x ∘ orderedSubsetEquiv α k (a, σ)) =
        (k.factorial : ℝ)⁻¹ * ((∏ i ∈ a.val, φ (x i)) *
          retentionDifference (fun b => retainAtMost M F (subsetConfig x b)) a.val) := by
    unfold retentionOrderedKernel
    rw [localCoeff_eq, orderedSubsetEquiv_range]
    have hp : (∏ i : Fin k, φ ((x ∘ orderedSubsetEquiv α k (a, σ)) i)) = ∏ i ∈ a.val, φ (x i) := by
      rw [← orderedSubsetEquiv_range α k a σ, prod_map]
      rfl
    rw [hp, mul_assoc]
    rfl
  simp_rw [he]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hFac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp_rw [← mul_assoc, mul_inv_cancel₀ hFac, one_mul]
  exact (sum_subtype ((Finset.univ : Finset α).powersetCard k)
    (p := fun a => a.card = k) (fun _ => by simp [mem_powersetCard])
    (fun a => (∏ i ∈ a, φ (x i)) * retentionDifference (fun b => retainAtMost M F (subsetConfig x b)) a)).symm

/-- Order truncation at L uses all orders from 0 through L. -/
def retentionPartial (L M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) (η : Conf) : ℝ :=
  ∑ k ∈ range (L + 1), compactFactorialStatistic (retentionOrderedKernel M φ F k) η

/-- The pointwise finite sum over factorial orders. -/
def retentionLimit (M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) (η : Conf) : ℝ :=
  ∑' k, compactFactorialStatistic (retentionOrderedKernel M φ F k) η

private theorem retentionPartial_ofTuple (L M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) {n : ℕ}
    (x : Fin n → ℂ) :
    retentionPartial L M φ F (ofTuple x) =
      ∑ k ∈ range (L + 1), ∑ a ∈ (univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ a, φ (x i)) * retentionDifference (fun b => retainAtMost M F (subsetConfig x b)) a := by
  simp only [retentionPartial, compactFactorial_ofTuple, sum_retentionOrderedKernel_subset]

theorem retentionLimit_ofTuple (M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ) {n : ℕ}
    (x : Fin n → ℂ) :
    retentionLimit M φ F (ofTuple x) =
      bernoulliSubsetAverage (fun a => if a.card ≤ M then F (subsetConfig x a) else 0)
        (fun i => φ (x i)) univ := by
  classical
  unfold retentionLimit
  rw [tsum_eq_sum (s := range (n + 1))]
  · change retentionPartial n M φ F (ofTuple x) = _
    rw [retentionPartial_ofTuple, bernoulliSubsetAverage_eq_expansion]
    have hcard : card (univ : Finset (Fin n)) = n := by simp
    have hs : range (n + 1) = range ((univ : Finset (Fin n)).card + 1) := by rw [hcard]
    rw [hs, ← sum_disjiUnion _ _ ((univ : Finset (Fin n)).pairwise_disjoint_powersetCard.set_pairwise _),
      ← powerset_card_disjiUnion]
    simp_rw [retainAtMost_subsetConfig]
  · intro k hk
    rw [compactFactorial_ofTuple]
    have : IsEmpty (Fin k ↪ Fin n) := ⟨fun e => by
      have h := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin] at h
      have hlt : n < k := by simpa using hk
      omega⟩
    exact Finset.sum_of_isEmpty _

/-! ## Sector locality and order stabilization -/

private theorem retentionPartial_stable_ofTuple {n L M : ℕ} (hL : n ≤ L)
    (φ : ℂ → ℝ) (F : Conf → ℝ) (x : Fin n → ℂ) :
    retentionPartial L M φ F (ofTuple x) = retentionLimit M φ F (ofTuple x) := by
  classical
  unfold retentionLimit retentionPartial
  symm
  apply tsum_eq_sum
  intro k hk
  rw [compactFactorial_ofTuple]
  have : IsEmpty (Fin k ↪ Fin n) := ⟨fun e => by
    have h := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at h
    have hlt : L < k := by simpa using hk
    omega⟩
  exact Finset.sum_of_isEmpty _

private theorem retentionOrder_isLocal {φ : ℂ → ℝ} {R : ℝ}
    (hzero : ∀ z ∉ Metric.ball (0 : ℂ) R, φ z = 0)
    (M : ℕ) (F : Conf → ℝ) (k : ℕ) :
    IsLocal R (compactFactorialStatistic (retentionOrderedKernel M φ F k)) := by
  intro ξ η h
  exact compactFactorial_eq_of_restrict (fun x ⟨i, hi⟩ =>
    retentionOrderedKernel_zero M F (i := i) (hzero _ hi)) h

private theorem retentionPartial_isLocal {φ : ℂ → ℝ} {R : ℝ}
    (hzero : ∀ z ∉ Metric.ball (0 : ℂ) R, φ z = 0)
    (L M : ℕ) (F : Conf → ℝ) : IsLocal R (retentionPartial L M φ F) := by
  intro ξ η h
  apply sum_congr rfl
  intro k _
  exact retentionOrder_isLocal hzero M F k _ _ h

private theorem retentionLimit_isLocal {φ : ℂ → ℝ} {R : ℝ}
    (hzero : ∀ z ∉ Metric.ball (0 : ℂ) R, φ z = 0)
    (M : ℕ) (F : Conf → ℝ) : IsLocal R (retentionLimit M φ F) := by
  intro ξ η h
  apply tsum_congr
  intro k
  exact retentionOrder_isLocal hzero M F k _ _ h

theorem retentionPartial_mem_Csector {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {F : Conf → ℝ} (hF : Ginibre.Core.FullSmooth F) (L M : ℕ) :
    retentionPartial L M φ F ∈ Csector := by
  have hp k := compactFactorial_mem_Csector (retentionOrderedKernel_contDiff hφ hF M k)
    (retentionOrderedKernel_compactSupport hφc M F k)
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hz (z : ℂ) (h : z ∉ Metric.ball (0 : ℂ) R) : φ z = 0 :=
    notMem_support.mp fun hz => h (hR (subset_tsupport _ hz))
  exact ⟨Finset.measurable_sum _ (fun k _ => (hp k).1), ⟨R, retentionPartial_isLocal hz L M F⟩,
    fun n => ContDiff.sum fun k _ => (hp k).2.2 n⟩

theorem retentionLimit_mem_Csector {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {F : Conf → ℝ} (hF : Ginibre.Core.FullSmooth F) (M : ℕ) :
    retentionLimit M φ F ∈ Csector := by
  have hp k := compactFactorial_mem_Csector (retentionOrderedKernel_contDiff hφ hF M k)
    (retentionOrderedKernel_compactSupport hφc M F k)
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hz (z : ℂ) (h : z ∉ Metric.ball (0 : ℂ) R) : φ z = 0 :=
    notMem_support.mp fun hz => h (hR (subset_tsupport _ hz))
  have hl := retentionLimit_isLocal hz M F
  refine ⟨Measurable.tsum (fun k => (hp k).1), ⟨R, hl⟩, ?_⟩
  intro n
  have he : (fun x : Fin n → ℂ => retentionLimit M φ F (ofTuple x)) =
      fun x => retentionPartial n M φ F (ofTuple x) :=
    funext fun x => (retentionPartial_stable_ofTuple le_rfl φ F x).symm
  rw [he]
  exact (retentionPartial_mem_Csector hφ hφc hF n M).2.2 n

open private move_restrict_eq_tuple grad_eq_zero_outside eventuallyEq_shift_tuple windowFiberEquiv
  from Ginibre.Core.CoreSum
open Ginibre.ConfSpace.Campbell (Occ mult mult_cast)
open Metric (ball ball_subset_ball isBounded_ball)
open Ginibre.Static (tendsto_toLp_of_dominated)

private theorem palm_mark_is_atom : ∀ᵐ p ∂GinInst.νs, 1 ≤ p.1.toMeasure {p.2} := by
  apply (Measure.ae_compProd_iff (measurable_swap ConfSpace.Campbell.measurableSet_atomSet)).2
  exact ae_of_all _ fun ξ => by
    filter_upwards [show ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} from
      ae_iff.2 (ConfSpace.Campbell.measure_compl_atoms ξ)] with z hz
    obtain ⟨m, hm⟩ := ξ.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
    change 1 ≤ ξ.toMeasure {z}
    rw [hm] at hz ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < m)

private theorem chart_slot_of_atom {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {x : Fin n → ℂ} (hx : η.toMeasure.restrict B = Ginibre.Finite.conf x)
    {z : ℂ} (hzB : z ∈ B) (hz : 1 ≤ η.toMeasure {z}) : ∃ j, z = x j := by
  let E : Fin n ≃ {u : Occ η // u.1 ∈ B} := Equiv.ofFiberEquiv (windowFiberEquiv hB hx)
  have hm : 0 < mult η z := by
    have hz' := zero_lt_one.trans_le hz
    rw [← mult_cast] at hz'
    exact_mod_cast hz'
  let o : {u : Occ η // u.1 ∈ B} := ⟨⟨z, ⟨0, hm⟩⟩, hzB⟩
  let j := E.symm o
  refine ⟨j, ?_⟩
  have h := Equiv.ofFiberEquiv_map (windowFiberEquiv hB hx) j
  change (E j).1.1 = _ at h
  rwa [E.apply_symm_apply] at h

private theorem same_relative_derivatives {g f : Conf → ℝ} {R : ℝ}
    (hg : IsLocal R g) (hf : IsLocal R f) (η : Conf)
    {m : ℕ} {x : Fin m → ℂ} (hx : η.toMeasure.restrict (ball 0 (R+1)) = Ginibre.Finite.conf x)
    (he : ∀ y : Fin m → ℂ, g (ofTuple y) = f (ofTuple y)) :
    g η = f η ∧ GinInst.kin.D g η = GinInst.kin.D f η ∧
      ∀ z, 1 ≤ η.toMeasure {z} → GinInst.kin.grad g (η,z) = GinInst.kin.grad f (η,z) := by
  have hsub : ball (0 : ℂ) R ⊆ ball 0 (R+1) := ball_subset_ball (by linarith)
  have hr : η.toMeasure.restrict (ball 0 R) = (ofTuple x).toMeasure.restrict (ball 0 R) := by
    rw [← Measure.restrict_restrict_of_subset hsub, hx, ConfSpace.ofTuple_toMeasure]
  refine ⟨(hg _ _ hr).trans ((he x).trans (hf _ _ hr).symm), ?_, ?_⟩
  · have h : (fun a => g (GinInst.kin.shift a η)) =ᶠ[𝓝 (0 : ℂ)]
        fun a => f (GinInst.kin.shift a η) := by
      refine (eventuallyEq_shift_tuple hg η hx).trans ?_
      apply EventuallyEq.trans (Eventually.of_forall (fun a => he _))
      exact (eventuallyEq_shift_tuple hf η hx).symm
    exact h.gradient_eq
  · intro z hz
    by_cases hzB : z ∈ ball (0 : ℂ) (R+1)
    · obtain ⟨j, hz'⟩ := chart_slot_of_atom measurableSet_ball hx hzB hz
      rw [hz']
      have h : (fun a => g (GinInst.kin.move (η,x j) a)) =
          fun a => f (GinInst.kin.move (η,x j) a) := by
        funext a
        have hr' := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 R)) (move_restrict_eq_tuple hx j a)
        simp only [Measure.restrict_restrict_of_subset hsub] at hr'
        exact (hg _ _ hr').trans ((he _).trans (hf _ _ hr').symm)
      unfold Ginibre.Static.Kinematics.grad
      rw [h]
    · rw [grad_eq_zero_outside hg η hz hzB, grad_eq_zero_outside hf η hz hzB]

private theorem tendsto_dominated_stable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {g : ℕ → α → E} {f H : α → E}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ) (hf : AEStronglyMeasurable f μ)
    (hd : MemLp H 2 μ)
    (hbd : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ ‖H x‖)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, g n x = f x) :
    ∃ (hg : ∀ n, MemLp (g n) 2 μ) (hflp : MemLp f 2 μ),
      Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hflp.toLp f)) := by
  have hb := ae_all_iff.2 hbd
  have hb' : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖H x‖ := by
    filter_upwards [hb, he] with x hx he'
    obtain ⟨n, hn⟩ := he'.exists
    rw [← hn]
    exact hx n
  refine ⟨fun n => hd.of_le (hm n) (hbd n), hd.of_le hf hb', ?_⟩
  apply tendsto_toLp_of_dominated _ _ (hd.const_smul (2 : ℝ))
  · intro n
    filter_upwards [hbd n, hb'] with x hn hx
    calc
      _ ≤ ‖g n x‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Pi.smul_apply, norm_smul, Real.norm_two, two_mul]; exact add_le_add hn hx
  · filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hx)

private theorem physical_D_measurable {f : Conf → ℝ} (hf : f ∈ Csector) :
    AEStronglyMeasurable (GinInst.kin.D f) palmLaw :=
  (Ginibre.Core.measurable_D_kinD (Ginibre.Core.Csector_subset_Cdist hf)).aestronglyMeasurable.congr
    (Ginibre.Core.kinD_trial_ae_eq f).2.1

/-- Slotwise domination and stabilization on each finite sector imply convergence in the
form domain, using the same locality radius for the approximants and the limit. -/
theorem tendsto_sectorVector_of_stable {g : ℕ → Conf → ℝ} {f : Conf → ℝ} {R : ℝ}
    (hg : ∀ n, g n ∈ Csector) (hf : f ∈ Csector)
    (hgLoc : ∀ n, IsLocal R (g n)) (hfLoc : IsLocal R f)
    (he : ∀ m, ∀ᶠ n in atTop, ∀ x : Fin m → ℂ, g n (ofTuple x) = f (ofTuple x))
    {V : Conf → ℝ} {T : Conf → ℂ} {P : Conf × ℂ → ℂ}
    (hV : MemLp V 2 palmLaw) (hT : MemLp T 2 palmLaw) (hP : MemLp P 2 GinInst.νs)
    (hbV : ∀ n, ∀ᵐ η ∂palmLaw, ‖g n η‖ ≤ ‖V η‖)
    (hbT : ∀ n, ∀ᵐ η ∂palmLaw, ‖GinInst.kin.D (g n) η‖ ≤ ‖T η‖)
    (hbP : ∀ n, ∀ᵐ p ∂GinInst.νs, ‖GinInst.kin.grad (g n) p‖ ≤ ‖P p‖) :
    ∃ (hLg : ∀ n, IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf (g n)))
      (hLf : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f)),
      Tendsto (fun n => sectorVector (hg n) (hLg n)) atTop (𝓝 (sectorVector hf hLf)) := by
  have hst (η : Conf) : ∀ᶠ n in atTop,
      g n η = f η ∧ GinInst.kin.D (g n) η = GinInst.kin.D f η ∧
        ∀ z, 1 ≤ η.toMeasure {z} → GinInst.kin.grad (g n) (η,z) = GinInst.kin.grad f (η,z) := by
    obtain ⟨m, x, hx, _⟩ := ConfSpace.exists_tuple_restrict η measurableSet_ball isBounded_ball
      (S := ball 0 (R+1))
    exact (he m).mono fun n hn => same_relative_derivatives (hgLoc n) hfLoc η hx hn
  obtain ⟨hvg, hvf, hv⟩ := tendsto_dominated_stable
    (fun n => (hg n).1.aestronglyMeasurable) hf.1.aestronglyMeasurable hV hbV
    (ae_of_all _ fun η => (hst η).mono fun _ hn => hn.1)
  obtain ⟨htg, htf, ht⟩ := tendsto_dominated_stable
    (fun n => physical_D_measurable (hg n)) (physical_D_measurable hf) hT hbT
    (ae_of_all _ fun η => (hst η).mono fun _ hn => hn.2.1)
  obtain ⟨hpg, hpf, hp⟩ := tendsto_dominated_stable
    (fun n => (UnmarkedCore.particleGrad_measurable (hg n)).aestronglyMeasurable)
    (UnmarkedCore.particleGrad_measurable hf).aestronglyMeasurable hP hbP
    (palm_mark_is_atom.mono fun p h => (hst p.1).mono fun _ hn => hn.2.2 p.2 h)
  refine ⟨fun n => ⟨hvg n, htg n, hpg n⟩, ⟨hvf, htf, hpf⟩, tendsto_of_triple_tendsto ?_⟩
  have heq (n : ℕ) : RelativeForm.tripleCLM (sectorVector (hg n) ⟨hvg n, htg n, hpg n⟩) =
      ((hvg n).toLp (g n), (htg n).toLp _, (hpg n).toLp _) := triple_sectorVector _ _
  have heq' : RelativeForm.tripleCLM (sectorVector hf ⟨hvf, htf, hpf⟩) =
      (hvf.toLp f, htf.toLp _, hpf.toLp _) := triple_sectorVector _ _
  simp_rw [heq, heq']
  exact hv.prodMk_nhds (ht.prodMk_nhds hp)

/-! ## Smooth count thinning -/

/-- The probability of at most M retained occurrences. -/
def retentionCount (M : ℕ) (φ : ℂ → ℝ) : Conf → ℝ :=
  retentionLimit M φ (fun _ => 1)

private theorem locality_larger {f : Conf → ℝ} {r R : ℝ} (h : IsLocal r f) (hle : r ≤ R) :
    IsLocal R f := by
  intro ξ η he
  apply h
  have h' := congrArg (fun m : Measure ℂ => m.restrict (ball 0 r)) he
  simpa only [Measure.restrict_restrict_of_subset (ball_subset_ball hle)] using h'

private theorem subsetConfig_matches_ofTuple {n : ℕ} (x : Fin n → ℂ) (a : Finset (Fin n))
    {r : ℝ} (ha : ∀ i ∉ a, x i ∉ ball 0 r) :
    (subsetConfig x a).toMeasure.restrict (ball 0 r) =
      (ofTuple x).toMeasure.restrict (ball 0 r) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, subsetConfig_measure,
    ConfSpace.ofTuple_toMeasure, Ginibre.Finite.conf]
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  apply sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Measure.dirac_apply' _ (hB.inter measurableSet_ball),
    indicator_of_notMem (fun h => ha i hi h.2)]

theorem retentionLimit_ofTuple_eq_mul {F : Conf → ℝ} {r : ℝ} (hF : IsLocal r F)
    {φ : ℂ → ℝ} (hφ : ∀ z ∈ ball (0 : ℂ) r, φ z = 1) (M : ℕ)
    {n : ℕ} (x : Fin n → ℂ) :
    retentionLimit M φ F (ofTuple x) = F (ofTuple x) * retentionCount M φ (ofTuple x) := by
  classical
  rw [retentionCount, retentionLimit_ofTuple, retentionLimit_ofTuple, bernoulliSubsetAverage, bernoulliSubsetAverage,
    mul_sum]
  apply sum_congr rfl
  intro a ha
  by_cases h : ∀ i ∉ a, x i ∉ ball 0 r
  · rw [hF _ _ (subsetConfig_matches_ofTuple x a h)]
    split <;> ring
  · push Not at h
    obtain ⟨i, hi, hir⟩ := h
    have hprod : (∏ j ∈ (univ : Finset (Fin n)) \ a, (1 - φ (x j))) = 0 :=
      prod_eq_zero (Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩) (by rw [hφ _ hir, sub_self])
    rw [hprod]
    ring

theorem retentionLimit_eq_mul {F : Conf → ℝ} {r R : ℝ} (hF : IsLocal r F) (hr : r ≤ R)
    {φ : ℂ → ℝ} (hone : ∀ z ∈ ball (0 : ℂ) r, φ z = 1)
    (hzero : ∀ z ∉ ball (0 : ℂ) R, φ z = 0) (M : ℕ) (η : Conf) :
    retentionLimit M φ F η = F η * retentionCount M φ η := by
  obtain ⟨n, x, hx, _⟩ := ConfSpace.exists_tuple_restrict η measurableSet_ball isBounded_ball
    (S := ball 0 R)
  have hr' : η.toMeasure.restrict (ball 0 R) = (ofTuple x).toMeasure.restrict (ball 0 R) := by
    rw [← Measure.restrict_restrict_of_subset (Subset.rfl : ball (0 : ℂ) R ⊆ ball 0 R), hx,
      ConfSpace.ofTuple_toMeasure]
  rw [retentionLimit_isLocal hzero M F _ _ hr', locality_larger hF hr _ _ hr',
    show retentionCount M φ η = retentionCount M φ (ofTuple x) from
      retentionLimit_isLocal hzero M (fun _ => 1) _ _ hr']
  exact retentionLimit_ofTuple_eq_mul hF hone M x

theorem retentionCount_mem_Icc {φ : ℂ → ℝ} {R : ℝ}
    (hφ : ∀ z, φ z ∈ Icc (0 : ℝ) 1) (hzero : ∀ z ∉ ball (0 : ℂ) R, φ z = 0)
    (M : ℕ) (η : Conf) : retentionCount M φ η ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨n, x, hx, _⟩ := ConfSpace.exists_tuple_restrict η measurableSet_ball isBounded_ball
    (S := ball 0 R)
  have he : η.toMeasure.restrict (ball 0 R) = (ofTuple x).toMeasure.restrict (ball 0 R) := by
    rw [← Measure.restrict_restrict_of_subset (Subset.rfl : ball (0 : ℂ) R ⊆ ball 0 R), hx,
      ConfSpace.ofTuple_toMeasure]
  rw [retentionCount, retentionLimit_isLocal hzero M (fun _ => 1) _ _ he, retentionLimit_ofTuple]
  apply bernoulliSubsetAverage_mem_Icc
  · intro a _
    split <;> simp
  · exact fun j _ => hφ (x j)

theorem retentionCount_ofTuple_eq_one {n M : ℕ} (h : n ≤ M) (φ : ℂ → ℝ)
    (x : Fin n → ℂ) : retentionCount M φ (ofTuple x) = 1 := by
  classical
  rw [retentionCount, retentionLimit_ofTuple]
  calc
    _ = bernoulliSubsetAverage (fun _ => 1) (fun i => φ (x i)) univ := by
      unfold bernoulliSubsetAverage
      apply sum_congr rfl
      intro a _
      have hc : a.card ≤ M := (card_le_univ a).trans (by simpa using h)
      simp [hc]
    _ = _ := bernoulliSubsetAverage_one _ _

private theorem bernoulliSubsetAverage_congr {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : Finset α → ℝ} {p q : α → ℝ}
    (hf : ∀ a ⊆ s, f a = g a) (hp : ∀ i ∈ s, p i = q i) :
    bernoulliSubsetAverage f p s = bernoulliSubsetAverage g q s := by
  apply sum_congr rfl
  intro a ha
  have h := mem_powerset.mp ha
  rw [hf a h, prod_congr rfl (fun i hi => hp i (h hi))]
  congr 2
  exact prod_congr rfl (fun i hi => congrArg (1 - ·) (hp i (Finset.mem_sdiff.mp hi).1))

/-- Varying a single retention probability changes the count cutoff by the negative
probability of retaining exactly M of the remaining slots. -/
theorem retentionCount_slot_formula {n : ℕ} (M : ℕ) (φ : ℂ → ℝ) (x : Fin n → ℂ)
    (j : Fin n) (a : ℂ) :
    retentionCount M φ (ofTuple (x + Pi.single j a)) =
      bernoulliSubsetAverage (fun t => if t.card ≤ M then 1 else 0)
        (fun i => φ (x i)) (univ.erase j) -
      φ (x j + a) * bernoulliSubsetAverage (fun t => if t.card = M then 1 else 0)
        (fun i => φ (x i)) (univ.erase j) := by
  classical
  let s := (univ : Finset (Fin n)).erase j
  let p (i : Fin n) := φ ((show Fin n → ℂ from x + Pi.single j a) i)
  let q (i : Fin n) := φ (x i)
  let A (t : Finset (Fin n)) : ℝ := if t.card ≤ M then 1 else 0
  let B (t : Finset (Fin n)) : ℝ := if t.card = M then 1 else 0
  have hj : j ∉ s := notMem_erase _ _
  have hp (i : Fin n) (hi : i ∈ s) : p i = q i := by
    simp [p, q, Pi.single_eq_of_ne (ne_of_mem_erase hi)]
  have hpj : p j = φ (x j + a) := by simp [p]
  have hu : insert j s = (Finset.univ : Finset (Fin n)) := insert_erase (mem_univ _)
  rw [retentionCount, retentionLimit_ofTuple]
  change bernoulliSubsetAverage A p univ =
    bernoulliSubsetAverage A q s - φ (x j + a) * bernoulliSubsetAverage B q s
  rw [← hu, bernoulliSubsetAverage_insert hj,
    bernoulliSubsetAverage_congr (fun _ _ => rfl) hp,
    bernoulliSubsetAverage_congr (fun _ _ => rfl) hp, hpj]
  have he : bernoulliSubsetAverage (fun t => A (insert j t)) q s =
      bernoulliSubsetAverage A q s - bernoulliSubsetAverage B q s := by
    rw [← bernoulliSubsetAverage_sub]
    apply bernoulliSubsetAverage_congr _ (fun _ _ => rfl)
    intro t ht
    have hjt : j ∉ t := fun h => hj (ht h)
    dsimp [A, B]
    rw [card_insert_of_notMem hjt]
    by_cases h : t.card < M
    · simp [show t.card+1 ≤ M by omega, h.le, h.ne]
    · by_cases h' : t.card = M
      · simp [h']
      · simp [show ¬t.card+1 ≤ M by omega, show ¬t.card ≤ M by omega, h']
  rw [he]
  ring

theorem retentionCount_slot_derivative {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ)
    {n : ℕ} (M : ℕ) (x : Fin n → ℂ) (j : Fin n) :
    HasFDerivAt (fun a : ℂ => retentionCount M φ (ofTuple (x + Pi.single j a)))
      (-(bernoulliSubsetAverage (fun t => if t.card = M then 1 else 0)
        (fun i => φ (x i)) (univ.erase j)) • fderiv ℝ φ (x j)) 0 := by
  let q := bernoulliSubsetAverage (fun t => if t.card = M then 1 else 0)
    (fun i => φ (x i)) (univ.erase j)
  let p := bernoulliSubsetAverage (fun t => if t.card ≤ M then 1 else 0)
    (fun i => φ (x i)) (univ.erase j)
  have hshift : HasFDerivAt (fun a : ℂ => x j + a) (.id ℝ ℂ) 0 :=
    (hasFDerivAt_id 0).const_add _
  have hbase : HasFDerivAt φ (fderiv ℝ φ (x j)) (x j + 0) := by
    simpa using (hφ (x j)).hasFDerivAt
  have hd : HasFDerivAt (fun a : ℂ => φ (x j + a)) (fderiv ℝ φ (x j)) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hbase.comp 0 hshift
  have he : (fun a : ℂ => retentionCount M φ (ofTuple (x + Pi.single j a))) =
      fun a => (-q) • φ (x j + a) + p := by
    funext a
    rw [retentionCount_slot_formula]
    dsimp [p, q]
    ring
  rw [he]
  exact (hd.const_smul (-q)).add_const p

theorem norm_fderiv_retentionCount_chart_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hp : ∀ z, φ z ∈ Icc (0 : ℝ) 1)
    {C : ℝ} (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) {n : ℕ} (M : ℕ) (x : Fin n → ℂ) :
    ‖fderiv ℝ (fun y : Fin n → ℂ => retentionCount M φ (ofTuple y)) x‖ ≤ C * (n : ℝ) := by
  let g (y : Fin n → ℂ) := retentionCount M φ (ofTuple y)
  let F := fderiv ℝ g x
  let S (j : Fin n) : ℂ →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.single ℝ (fun _ => ℂ) j
  have hg : ContDiff ℝ ∞ g :=
    (retentionLimit_mem_Csector hφ hc (fun _ => contDiff_const) M).2.2 n
  have hSj (j : Fin n) : ‖F.comp (S j)‖ ≤ C := by
    let q := bernoulliSubsetAverage (fun t => if t.card = M then 1 else 0)
      (fun i => φ (x i)) (univ.erase j)
    have hq : q ∈ Icc (0 : ℝ) 1 := by
      apply bernoulliSubsetAverage_mem_Icc
      · intro a _
        split <;> simp
      · exact fun i _ => hp (x i)
    have hbase : HasFDerivAt g F (x + S j 0) := by
      simpa only [map_zero, add_zero] using (hg.differentiable (by simp) x).hasFDerivAt
    have hd : HasFDerivAt (fun a : ℂ => retentionCount M φ (ofTuple (x + Pi.single j a)))
        (F.comp (S j)) 0 := by
      simpa only [Function.comp_def, g, S, ContinuousLinearMap.single_apply] using
        hbase.comp 0 ((S j).hasFDerivAt.const_add x)
    rw [hd.unique (retentionCount_slot_derivative (hφ.differentiable (by simp)) M x j)]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.2).trans (hC _)
  change ‖F‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans (hC 0)) (by positivity))
  intro v
  have hv : F v = ∑ j, F (S j (v j)) := by
    rw [← map_sum F]
    congr 1
    exact (Finset.univ_sum_single v).symm
  rw [hv]
  calc
    _ ≤ ∑ j, ‖F (S j (v j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, C * ‖v‖ := Finset.sum_le_sum fun j _ => by
      change ‖F.comp (S j) (v j)‖ ≤ _
      exact ((F.comp (S j)).le_opNorm _).trans
        (mul_le_mul (hSj j) (norm_le_pi_norm v j) (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
    _ = _ := by simp; ring

open private plain_D_mul from Ginibre.Dyn.IBPCore
open private particleGrad_mul from Ginibre.Dyn.UnmarkedDense
open private memLp_count_window_occ from Ginibre.Fluct.PalmFactorialCore

private theorem move_at_atom_zero (p : Conf × ℂ) (hp : 1 ≤ p.1.toMeasure {p.2}) :
    GinInst.kin.move p 0 = p.1 := by
  apply Conf.ext
  simpa only [GinInst.kin, add_zero, GinInst.addDirac] using
    (ConfSpace.Campbell.eraseAt_add p.1 p.2 hp).symm

/-- Count thinning converges in the full graph norm of the pinned relative form. -/
theorem tendsto_retention_graph {F : Conf → ℝ} (hF : F ∈ Csector)
    (hL : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf F)) {A : ℝ}
    (hA : ∀ η, ‖F η‖ ≤ A) {r R : ℝ} (hl : IsLocal r F) (hr : r ≤ R)
    {φ : ℂ → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hp : ∀ z, φ z ∈ Icc (0 : ℝ) 1)
    (hone : ∀ z ∈ ball (0 : ℂ) r, φ z = 1) (hz : ∀ z ∉ ball (0 : ℂ) R, φ z = 0) :
    ∃ (hG : ∀ M, IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf (retentionLimit M φ F))),
      Tendsto (fun M => sectorVector (retentionLimit_mem_Csector hs hc hF.2.2 M) (hG M))
        atTop (𝓝 (sectorVector hF hL)) := by
  let g M := retentionLimit M φ F
  let p M := retentionCount M φ
  let B := ball (0 : ℂ) (R+1)
  let N (η : Conf) := (η.toMeasure B).toReal
  have hg M := retentionLimit_mem_Csector hs hc hF.2.2 M
  have hpC (M : ℕ) : p M ∈ Csector :=
    retentionLimit_mem_Csector hs hc (fun _ => contDiff_const) M
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  have heq M : g M = F * p M := funext (retentionLimit_eq_mul hl hr hone hz M)
  have hbd M := sector_derivative_bounds_of_chart_bound (hpC M)
    (retentionLimit_isLocal hz M fun _ => 1)
    (k := 1) (by
      intro n x
      simpa only [pow_one] using norm_fderiv_retentionCount_chart_le hs hc hp hC M x)
  have hAn : 0 ≤ A := (norm_nonneg _).trans (hA (ofTuple (0 : Fin 0 → ℂ)))
  let V (η : Conf) := ‖F η‖
  let T (η : Conf) := ((‖GinInst.kin.D F η‖ + (A*C) * N η ^ 2 : ℝ) : ℂ)
  let P (q : Conf × ℂ) := ((‖GinInst.kin.grad F q‖ +
    (A*C) * B.indicator (fun _ => N q.1) q.2 : ℝ) : ℂ)
  have hNm : Measurable N := (ConfSpace.measurable_count measurableSet_ball).ennreal_toReal
  have hN : MemLp (fun η => N η ^ 2) 2 palmLaw :=
    (memLp_two_iff_integrable_sq_norm (hNm.pow_const 2).aestronglyMeasurable).2 (by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, Nat.reduceMul] using
        integrable_palm_count_pow 4 (B := B) measurableSet_ball isBounded_ball)
  have hPraw : MemLp (fun q : Conf × ℂ => B.indicator (fun _ => N q.1) q.2) 2 GinInst.νs := by
    change MemLp _ 2 (UnmarkedCore.particleMeasure palmLaw)
    simpa only [pow_one, N] using memLp_count_window_occ 1 (B := B) measurableSet_ball isBounded_ball
  have hT : MemLp T 2 palmLaw := (hL.2.1.norm.add (hN.const_mul (A*C))).ofReal
  have hP : MemLp P 2 GinInst.νs := (hL.2.2.norm.add (hPraw.const_mul (A*C))).ofReal
  have hNormP M η : ‖p M η‖ ≤ 1 := by
    have h := retentionCount_mem_Icc hp hz M η
    simpa only [p, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hvBd (M : ℕ) : ∀ᵐ η ∂palmLaw, ‖g M η‖ ≤ ‖V η‖ := by
    refine ae_of_all _ fun η => ?_
    rw [heq M, Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hNormP M η)).trans (Real.le_norm_self _)
  have htBd (M : ℕ) : ∀ᵐ η ∂palmLaw, ‖GinInst.kin.D (g M) η‖ ≤ ‖T η‖ := by
    refine ae_of_all _ fun η => ?_
    rw [heq M, plain_D_mul hF (hpC M)]
    refine (norm_add_le _ _).trans ?_
    dsimp only [T]
    rw [norm_smul, norm_smul, Complex.norm_real]
    apply le_trans _ (Real.le_norm_self _)
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hNormP M η)) ?_
    exact (mul_le_mul (hA η) ((hbd M).1 η) (norm_nonneg _) hAn).trans_eq (by
      simp only [N, B, Nat.reduceAdd, mul_assoc])
  have hpBd (M : ℕ) : ∀ᵐ q ∂GinInst.νs, ‖GinInst.kin.grad (g M) q‖ ≤ ‖P q‖ := by
    filter_upwards [palm_mark_is_atom] with q hq
    have hey : GinInst.kin.grad (F * p M) q =
        p M q.1 • GinInst.kin.grad F q + F q.1 • GinInst.kin.grad (p M) q := by
      simpa only [UnmarkedCore.particleGrad, move_at_atom_zero q hq] using particleGrad_mul hF (hpC M) q
    rw [heq M, hey]
    refine (norm_add_le _ _).trans ?_
    dsimp only [P]
    rw [norm_smul, norm_smul, Complex.norm_real]
    apply le_trans _ (Real.le_norm_self _)
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hNormP M q.1)) ?_
    refine (mul_le_mul (hA q.1) ((hbd M).2 q.1 q.2 hq) (norm_nonneg _) hAn).trans ?_
    by_cases hqB : q.2 ∈ B
    · simp [show ball (0 : ℂ) (R+1) = B from rfl, hqB, N, mul_assoc]
    · simp [show ball (0 : ℂ) (R+1) = B from rfl, hqB]
  obtain ⟨hG, _, hlim⟩ := tendsto_sectorVector_of_stable hg hF
    (fun M => retentionLimit_isLocal hz M F) (locality_larger hl hr)
    (fun m => (eventually_ge_atTop m).mono fun M hm x => by
      rw [retentionLimit_ofTuple_eq_mul hl hone M x, retentionCount_ofTuple_eq_one hm, mul_one])
    hL.1.norm hT hP hvBd htBd hpBd
  exact ⟨hG, hlim⟩

/-! ## Uniform bounds for truncation in factorial order -/

private theorem retentionPartial_ofTuple_eq_filter (L M : ℕ) (φ : ℂ → ℝ) (F : Conf → ℝ)
    {n : ℕ} (x : Fin n → ℂ) :
    retentionPartial L M φ F (ofTuple x) =
      ∑ a ∈ (univ : Finset (Fin n)).powerset.filter (fun a => a.card ≤ L),
        (∏ i ∈ a, φ (x i)) * retentionDifference (fun b => retainAtMost M F (subsetConfig x b)) a := by
  classical
  let orders := range (L + 1)
  let subsets (k : ℕ) := (univ : Finset (Fin n)).powersetCard k
  have hd : (orders : Set ℕ).PairwiseDisjoint subsets :=
    (univ : Finset (Fin n)).pairwise_disjoint_powersetCard.set_pairwise _
  rw [retentionPartial_ofTuple, ← sum_disjiUnion orders subsets hd]
  congr 1
  apply Finset.ext
  intro a
  rw [Finset.mem_disjiUnion, Finset.mem_filter]
  dsimp [orders, subsets]
  simp only [Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro ha
    exact ⟨a.card, by omega, rfl⟩

private theorem norm_fderiv_product_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖g x‖ * ‖fderiv ℝ f x‖ := by
  rw [fderiv_fun_mul hf hg]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul])

private theorem norm_fderiv_product_slots_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ z, ‖φ z‖ ≤ 1) {C : ℝ} (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    {n : ℕ} (a : Finset (Fin n)) (x : Fin n → ℂ) :
    ‖fderiv ℝ (fun y : Fin n → ℂ => ∏ i ∈ a, φ (y i)) x‖ ≤ C * a.card := by
  classical
  have hC0 := (norm_nonneg _).trans (hC 0)
  induction a using Finset.induction_on with
  | empty => simp
  | insert i a hi ih =>
    simp only [Finset.prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    let T : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      simpa only [one_mul, T, ContinuousLinearMap.proj_apply] using norm_le_pi_norm y i
    have hd : HasFDerivAt (fun y => φ (y i)) ((fderiv ℝ φ (x i)).comp T) x :=
      (hφ.differentiable (by simp) (x i)).hasFDerivAt.comp x T.hasFDerivAt
    have hg : DifferentiableAt ℝ (fun y : Fin n → ℂ => ∏ j ∈ a, φ (y j)) x := by
      exact (contDiff_prod fun j _ => hφ.comp (contDiff_apply ℝ ℂ j)).differentiable (by simp) x
    have hprod : ‖∏ j ∈ a, φ (x j)‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hp _)
    apply (norm_fderiv_product_le hd.differentiableAt hg).trans
    rw [hd.fderiv]
    have hdp : ‖(fderiv ℝ φ (x i)).comp T‖ ≤ C :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hT).trans (hC _))
    calc
      _ ≤ 1 * (C * a.card) + 1 * C :=
        add_le_add (mul_le_mul (hp _) ih (norm_nonneg _) zero_le_one)
          (mul_le_mul hprod hdp (norm_nonneg _) zero_le_one)
      _ = _ := by ring

private theorem fderiv_retainAtMost_subset_le {F : Conf → ℝ} (hf : Ginibre.Core.FullSmooth F)
    {R : ℝ} {M : ℕ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ m ≤ M, ∀ x : Fin m → ℂ, (∀ j, x j ∈ Metric.closedBall 0 R) →
      ‖fderiv ℝ (fun y : Fin m → ℂ => F (ofTuple y)) x‖ ≤ D)
    {n : ℕ} (a : Finset (Fin n)) (x : Fin n → ℂ) (hx : ∀ j, x j ∈ Metric.closedBall 0 R) :
    DifferentiableAt ℝ (fun y : Fin n → ℂ => retainAtMost M F (subsetConfig y a)) x ∧
    ‖fderiv ℝ (fun y : Fin n → ℂ => retainAtMost M F (subsetConfig y a)) x‖ ≤ D := by
  have he : (fun y : Fin n → ℂ => retainAtMost M F (subsetConfig y a)) =
      fun y => if a.card ≤ M then F (subsetConfig y a) else 0 :=
    funext fun y => retainAtMost_subsetConfig M F y a
  rw [he]
  by_cases ha : a.card ≤ M
  · simp only [ha, ite_true]
    let T : (Fin n → ℂ) →L[ℝ] (Fin a.card → ℂ) :=
      ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj ((a.equivFin.symm j).val))
    have hT : ‖T‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        simpa only [one_mul, T, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply] using
          norm_le_pi_norm y (a.equivFin.symm j).val
    let g (y : Fin a.card → ℂ) := F (ofTuple y)
    have hd : HasFDerivAt (fun y : Fin n → ℂ => F (subsetConfig y a))
        ((fderiv ℝ g (T x)).comp T) x := ((hf a.card).differentiable (by simp) (T x)).hasFDerivAt.comp
          x T.hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hT).trans (hD _ ha _ fun _ => hx _))
  · simp [ha, hD0]

private theorem subset_difference_bounds {F : Conf → ℝ} {M : ℕ} {A D R : ℝ}
    (hf : Ginibre.Core.FullSmooth F) (hA0 : 0 ≤ A) (hD0 : 0 ≤ D) (hA : ∀ ξ, ‖F ξ‖ ≤ A)
    (hD : ∀ m ≤ M, ∀ x : Fin m → ℂ, (∀ j, x j ∈ Metric.closedBall 0 R) →
      ‖fderiv ℝ (fun y : Fin m → ℂ => F (ofTuple y)) x‖ ≤ D)
    {n : ℕ} (a : Finset (Fin n)) (x : Fin n → ℂ) (hx : ∀ j, x j ∈ Metric.closedBall 0 R) :
    let g (y : Fin n → ℂ) := retentionDifference (fun b => retainAtMost M F (subsetConfig y b)) a
    DifferentiableAt ℝ g x ∧ ‖g x‖ ≤ A * (2 : ℝ)^n ∧ ‖fderiv ℝ g x‖ ≤ D * (2 : ℝ)^n := by
  classical
  let g (b : Finset (Fin n)) (y : Fin n → ℂ) :=
    (-1 : ℝ) ^ (a.card - b.card) * retainAtMost M F (subsetConfig y b)
  have hg' (b : Finset (Fin n)) := fderiv_retainAtMost_subset_le hf hD0 hD b x hx
  have hg (b : Finset (Fin n)) : HasFDerivAt (g b)
      ((-1 : ℝ) ^ (a.card-b.card) • fderiv ℝ (fun y : Fin n → ℂ =>
        retainAtMost M F (subsetConfig y b)) x) x :=
    (hg' b).1.hasFDerivAt.const_mul ((-1 : ℝ) ^ (a.card - b.card))
  change DifferentiableAt ℝ (fun y => retentionDifference _ _) x ∧ _ ∧ _
  have he : (fun y : Fin n → ℂ => retentionDifference (fun b => retainAtMost M F (subsetConfig y b)) a) =
      fun y => ∑ b ∈ a.powerset, g b y := by
    funext y
    exact retentionDifference_eq_sum _ _
  rw [he]
  have hcard : (a.powerset.card : ℝ) ≤ (2 : ℝ)^n := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ a)
  refine ⟨DifferentiableAt.fun_sum fun b _ => (hg b).differentiableAt, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ a.powerset, A := by
        apply sum_le_sum
        intro b _
        simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, retainAtMost]
        split
        · exact hA _
        · simpa only [norm_zero] using hA0
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hcard hA0
  · rw [fderiv_fun_sum (fun b _ => (hg b).differentiableAt)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ a.powerset, D := by
        apply sum_le_sum
        intro b _
        rw [(hg b).fderiv]
        simpa only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
          (fderiv_retainAtMost_subset_le hf hD0 hD b x hx).2
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hcard hD0

private theorem retentionPartial_chart_bounds {φ : ℂ → ℝ} {F : Conf → ℝ}
    {M : ℕ} {A C D R : ℝ} (hf : Ginibre.Core.FullSmooth F)
    (hφ : ContDiff ℝ ∞ φ) (hp : ∀ z, ‖φ z‖ ≤ 1) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (hA0 : 0 ≤ A) (hD0 : 0 ≤ D) (hA : ∀ ξ, ‖F ξ‖ ≤ A)
    (hD : ∀ m ≤ M, ∀ x : Fin m → ℂ, (∀ j, x j ∈ Metric.closedBall 0 R) →
      ‖fderiv ℝ (fun y : Fin m → ℂ => F (ofTuple y)) x‖ ≤ D)
    (L : ℕ) {n : ℕ} (x : Fin n → ℂ) (hx : ∀ j, x j ∈ Metric.closedBall 0 R) :
    ‖retentionPartial L M φ F (ofTuple x)‖ ≤ A * (4 : ℝ)^n ∧
      ‖fderiv ℝ (fun y : Fin n → ℂ => retentionPartial L M φ F (ofTuple y)) x‖ ≤
        (D + A * C * n) * (4 : ℝ)^n := by
  classical
  let s := (univ : Finset (Fin n)).powerset.filter (fun a => a.card ≤ L)
  let v (a : Finset (Fin n)) (y : Fin n → ℂ) := ∏ j ∈ a, φ (y j)
  let w (a : Finset (Fin n)) (y : Fin n → ℂ) :=
    retentionDifference (fun b => retainAtMost M F (subsetConfig y b)) a
  have he : (fun y : Fin n → ℂ => retentionPartial L M φ F (ofTuple y)) =
      fun y => ∑ a ∈ s, v a y * w a y :=
    funext (retentionPartial_ofTuple_eq_filter L M φ F)
  have hv (a : Finset (Fin n)) : DifferentiableAt ℝ (v a) x := by
    exact (contDiff_prod fun j _ => hφ.comp (contDiff_apply ℝ ℂ j)).differentiable (by simp) x
  have hvB (a : Finset (Fin n)) : ‖v a x‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hp _)
  have hw (a : Finset (Fin n)) := subset_difference_bounds hf hA0 hD0 hA hD a x hx
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hs : (s.card : ℝ) ≤ (2 : ℝ)^n := by
    have h := Finset.card_le_card (filter_subset (s := (univ : Finset (Fin n)).powerset)
      (fun a => a.card ≤ L))
    simpa only [card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_le]
      using (show (s.card : ℝ) ≤ ((univ : Finset (Fin n)).powerset.card : ℝ) by exact_mod_cast h)
  constructor
  · have h := congrFun he x
    rw [h]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ s, A * (2 : ℝ)^n := by
        apply sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hvB a)).trans (hw a).2.1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, show (4 : ℝ)^n = (2 : ℝ)^n * 2^n by rw [← mul_pow]; norm_num]
        nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ A * (2 : ℝ)^n by positivity)]
  · rw [he, fderiv_fun_sum (u := s) (A := fun a y => v a y * w a y) (fun a _ => (hv a).mul (hw a).1)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ s, (D + A * C * n) * (2 : ℝ)^n := by
        apply sum_le_sum
        intro a _
        refine (norm_fderiv_product_le (hv a) (hw a).1).trans ?_
        have ha : a.card ≤ n := by simpa using card_le_univ a
        have har : (a.card : ℝ) ≤ n := by exact_mod_cast ha
        have hdB := (norm_fderiv_product_slots_le hφ hp hC a x).trans
          (mul_le_mul_of_nonneg_left har hc0)
        have ht := add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hvB a)).trans (hw a).2.2)
          (mul_le_mul (hw a).2.1 hdB (norm_nonneg _) (by positivity : 0 ≤ A * (2 : ℝ)^n))
        exact ht.trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, show (4 : ℝ)^n = (2 : ℝ)^n * 2^n by rw [← mul_pow]; norm_num]
        nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (D + A * C * n) * (2 : ℝ)^n by positivity)]

private theorem exists_small_sector_bound {F : Conf → ℝ} (hf : Ginibre.Core.FullSmooth F)
    (R : ℝ) (M : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ m ≤ M, ∀ x : Fin m → ℂ, (∀ j, x j ∈ Metric.closedBall 0 R) →
      ‖fderiv ℝ (fun y : Fin m → ℂ => F (ofTuple y)) x‖ ≤ D := by
  have h (m : ℕ) : ∃ D : ℝ, ∀ x : Fin m → ℂ, (∀ j, x j ∈ Metric.closedBall 0 R) →
      ‖fderiv ℝ (fun y : Fin m → ℂ => F (ofTuple y)) x‖ ≤ D := by
    have hc := isCompact_univ_pi (fun _ : Fin m => isCompact_closedBall (0 : ℂ) R)
    obtain ⟨D, hd⟩ := hc.exists_bound_of_continuousOn ((hf m).continuous_fderiv (by simp)).continuousOn
    exact ⟨D, fun x hx => hd x (mem_univ_pi.mpr hx)⟩
  choose D hD using h
  let C := ∑ m ∈ range (M + 1), |D m|
  refine ⟨C, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro m hm x hx
  exact ((hD m x hx).trans (le_abs_self _)).trans
    (single_le_sum (fun i _ => abs_nonneg (D i)) (mem_range.mpr (by omega)))

private theorem norm_physical_chart_slots_le {g : Conf → ℝ} (hg : g ∈ Csector)
    {R : ℝ} (hl : IsLocal R g) (η : Conf) {n : ℕ} {x : Fin n → ℂ}
    (hx : η.toMeasure.restrict (ball 0 (R+1)) = Ginibre.Finite.conf x)
    {C : ℝ} (hC : ‖fderiv ℝ (fun y : Fin n → ℂ => g (ofTuple y)) x‖ ≤ C) :
    ‖GinInst.kin.D g η‖ ≤ C ∧
      ∀ z, 1 ≤ η.toMeasure {z} →
        ‖GinInst.kin.grad g (η, z)‖ ≤ (ball 0 (R+1)).indicator (fun _ => C) z := by
  let F (y : Fin n → ℂ) := g (ofTuple y)
  let T := fderiv ℝ F x
  have hA (S : ℂ →L[ℝ] (Fin n → ℂ)) :
      HasFDerivAt (fun a : ℂ => F (x + S a)) (T.comp S) 0 := by
    have hg' : HasFDerivAt F T (x + S 0) := by
      simpa only [map_zero, add_zero] using ((hg.2.2 n).differentiable (by simp) x).hasFDerivAt
    simpa only [Function.comp_def] using (hg'.comp (0 : ℂ) (S.hasFDerivAt.const_add x))
  have hb (S : ℂ →L[ℝ] (Fin n → ℂ)) (hS : ‖S‖ ≤ 1) :
      ‖gradient (fun a : ℂ => F (x + S a)) 0‖ ≤ C := by
    unfold gradient
    rw [(hA S).fderiv, LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hC)
  constructor
  · let S : ℂ →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℂ)
    have hS : ‖S‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl
    unfold Ginibre.Static.Kinematics.D
    rw [(eventuallyEq_shift_tuple hl η hx).gradient_eq]
    exact hb S hS
  · intro z hz
    by_cases hzB : z ∈ ball (0 : ℂ) (R+1)
    · rw [indicator_of_mem hzB]
      obtain ⟨j, rfl⟩ := chart_slot_of_atom measurableSet_ball hx hzB hz
      let S : ℂ →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.single ℝ (fun _ => ℂ) j
      have hS : ‖S‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro y
        simp [S, Pi.norm_single]
      have he : (fun a => g (GinInst.kin.move (η, x j) a)) = fun a => F (x + S a) := by
        funext a
        apply hl
        have hsub := ball_subset_ball (show R ≤ R+1 by linarith) (x := (0 : ℂ))
        have hr := congrArg (fun m : Measure ℂ => m.restrict (ball 0 R)) (move_restrict_eq_tuple hx j a)
        simpa only [S, ContinuousLinearMap.single_apply, Measure.restrict_restrict_of_subset hsub] using hr
      unfold Ginibre.Static.Kinematics.grad
      rw [he]
      exact hb S hS
    · rw [indicator_of_notMem hzB, grad_eq_zero_outside hl η hz hzB, norm_zero]

private def countExpEnvelope (B : Set ℂ) (p : ℕ) (t : ℝ) (η : Conf) : ℝ :=
  (1 + (η.toMeasure B).toReal)^p * Real.exp (t * (η.toMeasure B).toReal)

private theorem memLp_countExp_occ {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : Conf × ℂ => B.indicator (fun _ => countExpEnvelope B p t q.1) q.2) 2 GinInst.νs := by
  let H := countExpEnvelope B p t
  have hH : Measurable H := by
    have h := (ConfSpace.measurable_count hB).ennreal_toReal
    exact ((measurable_const.add h).pow_const p).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul h))
  let F := (Set.univ ×ˢ B).indicator (fun q : Conf × ℂ => H q.1)
  have hF : Measurable F := (hH.comp measurable_fst).indicator (MeasurableSet.univ.prod hB)
  have he : (fun q : Conf × ℂ => B.indicator (fun _ => H q.1) q.2) = F := by
    funext q
    by_cases h : q.2 ∈ B <;> simp [F, h]
  change MemLp (fun q : Conf × ℂ => B.indicator (fun _ => H q.1) q.2) 2 _
  rw [he, memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  refine ⟨(hF.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 ?_⟩
  rw [GinInst.νs, Measure.lintegral_compProd (hF.norm.pow_const 2).ennreal_ofReal]
  have hMp : MemLp (countExpEnvelope B (p+1) t) 2 palmLaw := memLp_count_exp_envelope (p+1) hB hb ht
  refine lt_of_le_of_lt (lintegral_mono fun η => ?_) (Ginibre.Static.lintegral_enorm_sq_lt_top hMp)
  rw [ConfSpace.Campbell.confKernel_apply]
  have hH0 : 0 ≤ H η := by unfold H countExpEnvelope; positivity
  have hh (z : ℂ) : ENNReal.ofReal (‖F (η,z)‖^2) =
      B.indicator (fun _ => ENNReal.ofReal (H η)^2) z := by
    by_cases hz : z ∈ B
    · have hq : (η,z) ∈ Set.univ ×ˢ B := ⟨Set.mem_univ _, hz⟩
      simp only [F, indicator_of_mem hq, indicator_of_mem hz, Real.norm_of_nonneg hH0,
        ENNReal.ofReal_pow hH0]
    · have hq : (η,z) ∉ Set.univ ×ˢ B := fun h => hz h.2
      simp only [F, indicator_of_notMem hq, indicator_of_notMem hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
        ENNReal.ofReal_zero]
  simp_rw [hh]
  rw [lintegral_indicator_const hB, ← ENNReal.ofReal_toReal (η.lt_top_of_bounded hb).ne,
    ← ENNReal.ofReal_pow hH0, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hup : (η.toMeasure B).toReal ≤ (1 + (η.toMeasure B).toReal)^2 := by
    nlinarith [ENNReal.toReal_nonneg (a := η.toMeasure B), sq_nonneg (η.toMeasure B).toReal]
  have heq : countExpEnvelope B (p+1) t η = H η * (1 + (η.toMeasure B).toReal) := by
    simp [H, countExpEnvelope, pow_succ]
    ring
  have hp0 : 0 ≤ countExpEnvelope B (p+1) t η := by unfold countExpEnvelope; positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_of_nonneg hp0, heq, mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hup (sq_nonneg _))

/-- At fixed count cutoff, the ordered factorial partial sums converge in all graph slots. -/
theorem tendsto_retention_order_graph {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hp : ∀ z, φ z ∈ Icc (0 : ℝ) 1) {R : ℝ} (hz : ∀ z ∉ ball (0 : ℂ) R, φ z = 0)
    {F : Conf → ℝ} (hF : Ginibre.Core.FullSmooth F)
    {A : ℝ} (hA : ∀ η, ‖F η‖ ≤ A) (M : ℕ) :
    ∃ (hP : ∀ L, IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf (retentionPartial L M φ F)))
      (hL : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf (retentionLimit M φ F))),
      Tendsto (fun L => sectorVector (retentionPartial_mem_Csector hφ hc hF L M) (hP L))
        atTop (𝓝 (sectorVector (retentionLimit_mem_Csector hφ hc hF M) hL)) := by
  let B := ball (0 : ℂ) (R+1)
  have hB : MeasurableSet B := measurableSet_ball
  have hb : Bornology.IsBounded B := isBounded_ball
  have hg L := retentionPartial_mem_Csector hφ hc hF L M
  have hl L := retentionPartial_isLocal hz L M F
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  obtain ⟨D, hD0, hD⟩ := exists_small_sector_bound hF (R+1) M
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (ofTuple (0 : Fin 0 → ℂ)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hφN z : ‖φ z‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp z).1] using (hp z).2
  let K := A + D + A*C
  have hK : 0 ≤ K := by unfold K; positivity
  let H := countExpEnvelope B 1 (Real.log 4)
  have ht0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLpH : MemLp H 2 palmLaw := memLp_count_exp_envelope _ hB hb ht0
  have hLpMark : MemLp (fun q : Conf × ℂ => B.indicator (fun _ => H q.1) q.2) 2 GinInst.νs :=
    memLp_countExp_occ hB hb _ ht0
  have hBounds (L : ℕ) (η : Conf) :
      ‖retentionPartial L M φ F η‖ ≤ K * H η ∧
        ‖GinInst.kin.D (retentionPartial L M φ F) η‖ ≤ K * H η ∧
        ∀ z, 1 ≤ η.toMeasure {z} → ‖GinInst.kin.grad (retentionPartial L M φ F) (η,z)‖ ≤
          B.indicator (fun _ => K * H η) z := by
    obtain ⟨n, x, hx, hxB⟩ := ConfSpace.exists_tuple_restrict η hB hb
    have hn : (η.toMeasure B).toReal = (n : ℝ) := by
      have hm := congrArg (fun ν : Measure ℂ => ν Set.univ) hx
      rw [Measure.restrict_apply_univ, ConfSpace.conf_apply_eq_card x MeasurableSet.univ] at hm
      simp at hm
      rw [hm, ENNReal.toReal_natCast]
    have he : H η = (1 + (n : ℝ)) * (4 : ℝ)^n := by
      unfold H countExpEnvelope
      rw [hn, pow_one, mul_comm (Real.log 4), Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hcoeff : D + A*C*n ≤ K * (1 + (n : ℝ)) := by
      unfold K
      nlinarith [mul_nonneg hA0 hC0, mul_nonneg hD0 (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg hA0 (Nat.cast_nonneg (α := ℝ) n)]
    have hm : (D + A*C*n) * (4 : ℝ)^n ≤ K * H η := by
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hvM : A * (4 : ℝ)^n ≤ K * H η := by
      rw [he, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold K
      nlinarith [mul_nonneg hA0 hC0, mul_nonneg hD0 (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg hA0 (Nat.cast_nonneg (α := ℝ) n)]
    have hst := retentionPartial_chart_bounds (M := M) hF hφ hφN hC hA0 hD0 hA hD L x
      (fun j => Metric.ball_subset_closedBall (hxB j))
    have hr : η.toMeasure.restrict (ball 0 R) =
        (ofTuple x).toMeasure.restrict (ball 0 R) := by
      have hsub : ball (0 : ℂ) R ⊆ B := ball_subset_ball (by linarith)
      rw [← Measure.restrict_restrict_of_subset hsub, hx, ConfSpace.ofTuple_toMeasure]
    have hBslots := norm_physical_chart_slots_le (hg L) (hl L) η hx (hst.2.trans hm)
    exact ⟨by rw [hl L _ _ hr]; exact hst.1.trans hvM, hBslots⟩
  have hVb (L : ℕ) : ∀ᵐ η ∂palmLaw, ‖retentionPartial L M φ F η‖ ≤ ‖K * H η‖ :=
    ae_of_all _ fun η => (hBounds L η).1.trans (Real.le_norm_self _)
  have hTb (L : ℕ) : ∀ᵐ η ∂palmLaw, ‖GinInst.kin.D (retentionPartial L M φ F) η‖ ≤
      ‖((K * H η : ℝ) : ℂ)‖ :=
    ae_of_all _ fun η => (hBounds L η).2.1.trans (by rw [Complex.norm_real]; exact Real.le_norm_self _)
  have hPb (L : ℕ) : ∀ᵐ q ∂GinInst.νs, ‖GinInst.kin.grad (retentionPartial L M φ F) q‖ ≤
      ‖((K * B.indicator (fun _ => H q.1) q.2 : ℝ) : ℂ)‖ := by
    filter_upwards [palm_mark_is_atom] with q hq
    refine ((hBounds L q.1).2.2 q.2 hq).trans ?_
    by_cases hin : q.2 ∈ B
    · simp only [indicator_of_mem hin, Complex.norm_real]; exact Real.le_norm_self _
    · simp only [indicator_of_notMem hin, mul_zero, Complex.ofReal_zero, norm_zero, le_refl]
  exact tendsto_sectorVector_of_stable hg (retentionLimit_mem_Csector hφ hc hF M)
    hl (retentionLimit_isLocal hz M F)
    (fun n => (eventually_ge_atTop n).mono fun _ hL x => retentionPartial_stable_ofTuple hL φ F x)
    (hLpH.const_mul K) (hLpH.const_mul K).ofReal (hLpMark.const_mul K).ofReal hVb hTb hPb

private theorem sectorVector_retentionPartial_mem_span {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {F : Conf → ℝ} (hF : Ginibre.Core.FullSmooth F) (L M : ℕ)
    (hL : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf (retentionPartial L M φ F))) :
    sectorVector (retentionPartial_mem_Csector hφ hc hF L M) hL ∈
      Submodule.span ℝ compactFactorialVectors := by
  let v k := compactFactorialVector (retentionOrderedKernel_contDiff hφ hF M k)
    (retentionOrderedKernel_compactSupport hc M F k)
  have hv k : v k ∈ compactFactorialVectors := compactFactorialVector_mem _ _
  suffices he : sectorVector (retentionPartial_mem_Csector hφ hc hF L M) hL =
      ∑ k ∈ range (L+1), v k by
    rw [he]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span (hv k)
  apply relativeForm.injective
  rw [map_sum]
  apply Lp.ext
  have he k : relativeForm.incl (v k) =ᵐ[palmLaw] compactFactorialStatistic (retentionOrderedKernel M φ F k) := by
    let h := compactFactorialMembership k (retentionOrderedKernel M φ F k)
      (retentionOrderedKernel_contDiff hφ hF M k) (retentionOrderedKernel_compactSupport hc M F k)
    exact value_sectorVector_ae h.1.1 ⟨h.1.2.1, h.2, h.1.2.2⟩
  filter_upwards [value_sectorVector_ae (retentionPartial_mem_Csector hφ hc hF L M) hL,
    Lp.coeFn_finsetSum (range (L+1)) (fun k => relativeForm.incl (v k)), ae_all_iff.2 he] with η hp hs h
  rw [hp, hs, Finset.sum_apply]
  exact sum_congr rfl (fun k _ => (h k).symm)

private theorem bounded_sectorVector_mem_factorial_closure {F : Conf → ℝ}
    (hF : F ∈ Csector) (hL : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf F))
    {A : ℝ} (hA : ∀ η, ‖F η‖ ≤ A) :
    sectorVector hF hL ∈ closure (Submodule.span ℝ compactFactorialVectors : Set RelDom) := by
  obtain ⟨r, hl⟩ := hF.2.1
  let R := r+1
  obtain ⟨φ, hφ, hφ01, hφS, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := ball (0 : ℂ) R) (t := Metric.closedBall (0 : ℂ) r)
    Metric.isOpen_ball Metric.isClosed_closedBall (Metric.closedBall_subset_ball (by dsimp [R]; linarith))
  have hz (z : ℂ) (hz : z ∉ ball (0 : ℂ) R) : φ z = 0 := notMem_support.mp (hφS ▸ hz)
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun z hz' => hz z (fun h => hz' (Metric.ball_subset_closedBall h)))
  have hφprob z := hφ01 (mem_range_self z)
  have hone z (hz' : z ∈ ball (0 : ℂ) r) := (hφ1 z).mp (Metric.ball_subset_closedBall hz')
  obtain ⟨hG, hlim⟩ := tendsto_retention_graph hF hL hA hl (by dsimp [R]; linarith)
    hφ hc hφprob hone hz
  apply isClosed_closure.mem_of_tendsto hlim
  refine Eventually.of_forall fun M => ?_
  obtain ⟨hP, hGL, hlim'⟩ := tendsto_retention_order_graph hφ hc hφprob hz hF.2.2 hA M
  exact isClosed_closure.mem_of_tendsto hlim' (Eventually.of_forall fun L =>
    subset_closure (sectorVector_retentionPartial_mem_span hφ hc hF.2.2 L M (hP L)))

open Ginibre.Core (kinD kinD_trial_ae_eq guard_kin_Csector tanhClip_clip_mem_Csector)
open Ginibre.Static (coreGraph isL2_clip tanhClip tendsto_clip)
open private measurable_move_at from Ginibre.Dyn.UnmarkedCore

/-- The compact factorial tests are form-norm dense on the pinned ordinary relative domain. -/
theorem compactFactorialDensity : CompactFactorialDensity := by
  unfold CompactFactorialDensity
  apply dense_closure.mp
  apply RelativeForm.denseRange_coreEmbed.mono
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ coreGraph palmLaw GinInst.νs kinD Csector := x.property
  obtain ⟨_, ⟨f, hf, rfl⟩, hval, hd, hz⟩ := hx
  obtain ⟨hv', hd', hz'⟩ := kinD_trial_ae_eq f
  have hval := hval.trans hv'
  have hd := hd.trans hd'
  have hz := hz.trans hz'
  have hf2 : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f) :=
    ⟨(Lp.memLp x.val.1).ae_eq hval, (Lp.memLp x.val.2.1).ae_eq hd,
      (Lp.memLp x.val.2.2).ae_eq hz⟩
  have hmD : AEStronglyMeasurable (fun η => f (GinInst.kin.shift 0 η)) palmLaw := by
    simpa only [show GinInst.kin.shift = GinibrePalm.shift from rfl, GinibrePalm.shift_zero] using
      hf.1.aestronglyMeasurable
  have hmG : AEStronglyMeasurable (fun p => f (GinInst.kin.move p 0)) GinInst.νs :=
    (hf.1.comp (measurable_move_at 0)).aestronglyMeasurable
  let hclip := isL2_clip GinInst.kin tanhClip (guard_kin_Csector hf) hmD hmG hf2
  let u (n : ℕ) := sectorVector (tanhClip_clip_mem_Csector hf n) (hclip n)
  have htriple : (GinInst.kin.trialOf f).toH3 hf2 = x.val := by
    apply Prod.ext
    · exact Lp.ext (hf2.1.coeFn_toLp.trans hval.symm)
    · apply Prod.ext
      · exact Lp.ext (hf2.2.1.coeFn_toLp.trans hd.symm)
      · exact Lp.ext (hf2.2.2.coeFn_toLp.trans hz.symm)
  have ht : Tendsto u atTop (𝓝 (RelativeForm.coreEmbed x)) := by
    apply tendsto_of_triple_tendsto
    simpa only [u, triple_sectorVector, RelativeForm.triple_coreEmbed, htriple] using
      tendsto_clip GinInst.kin tanhClip (guard_kin_Csector hf) hmD hmG hf2
  apply isClosed_closure.mem_of_tendsto ht
  exact Eventually.of_forall fun n => by
    obtain ⟨A, hA⟩ := tanhClip.bounded n
    exact bounded_sectorVector_mem_factorial_closure (tanhClip_clip_mem_Csector hf n) (hclip n)
      (A := A) (fun η => by simpa only [Ginibre.Static.ClipFamily.clip, Real.norm_eq_abs] using hA (f η))

end

end Ginibre.Fluct.Palm
