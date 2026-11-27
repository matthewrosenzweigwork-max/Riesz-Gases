import Ginibre.Limit.IsGin

/-!
# Uniqueness of the infinite Ginibre law under the ordered factorial identities

`IsGin P` implies the rectangular factorial box moments `HasGinibreBoxMoments P`, so the
uniqueness half of `ginibre_existsUnique` (Theorem D) applies; existence is `ginInf_isGin`.
The occurrence-counting lemmas below are local copies of the (private) helpers of
`Ginibre.Limit.IsGin`, placed in the sub-namespace `GinibreLimit.IsGinUnique`.
-/

namespace GinibreLimit

open MeasureTheory ProbabilityTheory Set Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open Ginibre.Limit.Determine Ginibre.Limit.BoxOrder
open scoped ENNReal

noncomputable section

namespace IsGinUnique

theorem occIn_count (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S) :
    (ENat.card {u : Occ ξ // u.1 ∈ S} : ℝ≥0∞) = ξ.toMeasure S := by
  rw [← lintegral_indicator_one hS, lintegral_eq_tsum_occ]
  have he (u : Occ ξ) :
      S.indicator (1 : ℂ → ℝ≥0∞) u.1 =
        ({v : Occ ξ | v.1 ∈ S}).indicator (1 : Occ ξ → ℝ≥0∞) u := by
    by_cases hu : u.1 ∈ S <;> simp [Set.indicator, hu]
  calc
    _ = ∑' _ : {u : Occ ξ // u.1 ∈ S}, (1 : ℝ≥0∞) := ENNReal.tsum_one.symm
    _ = ∑' u : Occ ξ, ({v : Occ ξ | v.1 ∈ S}).indicator (1 : Occ ξ → ℝ≥0∞) u :=
      tsum_subtype {v : Occ ξ | v.1 ∈ S} (1 : Occ ξ → ℝ≥0∞)
    _ = _ := tsum_congr fun u => (he u).symm

theorem finite_occIn (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) : Finite {u : Occ ξ // u.1 ∈ S} := by
  apply ENat.card_lt_top.mp
  have h := ξ.lt_top_of_bounded hb
  rw [← occIn_count ξ hS] at h
  exact_mod_cast h

theorem card_occIn (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) [Fintype {u : Occ ξ // u.1 ∈ S}] :
    Fintype.card {u : Occ ξ // u.1 ∈ S} = countNat S ξ := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [countNat_cast hS hb ξ, ← occIn_count ξ hS, ENat.card_eq_coe_fintype_card]
  rfl

/-- Split an injection of occurrences into injections into disjoint windows. -/
def boxEmbeddingsEquiv (ξ : Conf) {k m : ℕ} {B : Fin m → Set ℂ} (n : Fin m → ℕ)
    (hd : Pairwise (Disjoint on B)) (e : Fin k ≃ (Σ i, Fin (n i))) :
    {ι : Fin k ↪ Occ ξ // ∀ j, tuple ξ ι j ∈ B (e j).1} ≃
      ((i : Fin m) → (Fin (n i) ↪ {u : Occ ξ // u.1 ∈ B i})) := by
  let toWindow (ι : {ι : Fin k ↪ Occ ξ // ∀ j, tuple ξ ι j ∈ B (e j).1})
      (i : Fin m) (a : Fin (n i)) : {u : Occ ξ // u.1 ∈ B i} :=
    ⟨ι.1 (e.symm ⟨i, a⟩), by simpa only [tuple, e.apply_symm_apply] using ι.2 (e.symm ⟨i, a⟩)⟩
  let back (f : (i : Fin m) → (Fin (n i) ↪ {u : Occ ξ // u.1 ∈ B i}))
      (v : Σ i, Fin (n i)) : Occ ξ := (f v.1 v.2).1
  have hb (f : (i : Fin m) → (Fin (n i) ↪ {u : Occ ξ // u.1 ∈ B i})) : Injective (back f) := by
    rintro ⟨i, a⟩ ⟨l, b⟩ he
    have hi : i = l := by
      by_contra hne
      have hi := (f i a).2
      have hl := (f l b).2
      change (f i a).1 = (f l b).1 at he
      rw [he] at hi
      exact (Set.disjoint_left.mp (hd hne)) hi hl
    subst l
    have hab : a = b := (f i).injective (Subtype.ext he)
    subst b
    rfl
  refine
    { toFun := fun ι i => ⟨toWindow ι i, ?_⟩
      invFun := fun f => ⟨⟨back f ∘ e, (hb f).comp e.injective⟩, fun j => (f (e j).1 (e j).2).2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a b h
    have hh := e.symm.injective (ι.1.injective (congrArg Subtype.val h))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · intro ι
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    change ι.1 (e.symm ⟨(e j).1, (e j).2⟩) = ι.1 j
    rw [Sigma.eta, e.symm_apply_apply]
  · intro f
    funext i
    apply Function.Embedding.ext
    intro a
    apply Subtype.ext
    change (back f (e (e.symm ⟨i, a⟩))) = (f i a).1
    rw [e.apply_symm_apply]

theorem occSum_box_eq (ξ : Conf) {k m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hd : Pairwise (Disjoint on B)) (n : Fin m → ℕ)
    (e : Fin k ≃ (Σ i, Fin (n i))) :
    (∑' ι : Fin k ↪ Occ ξ,
      (Set.pi univ (fun j => B (e j).1)).indicator 1 (tuple ξ ι)) =
      ENNReal.ofReal (factorialMonomial n (Moments.cntVec B ξ)) := by
  classical
  have (i : Fin m) : Finite {u : Occ ξ // u.1 ∈ B i} := finite_occIn ξ (hB i) (hb i)
  let windowFintype (i : Fin m) : Fintype {u : Occ ξ // u.1 ∈ B i} := Fintype.ofFinite _
  let E := boxEmbeddingsEquiv ξ n hd e
  let boxFintype : Fintype {ι : Fin k ↪ Occ ξ // ∀ j, tuple ξ ι j ∈ B (e j).1} :=
    Fintype.ofEquiv _ E.symm
  let W : Set (Fin k ↪ Occ ξ) := {ι | ∀ j, tuple ξ ι j ∈ B (e j).1}
  have he (ι : Fin k ↪ Occ ξ) :
      (Set.pi univ (fun j => B (e j).1)).indicator (1 : (Fin k → ℂ) → ℝ≥0∞) (tuple ξ ι) =
        W.indicator (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞) ι := by
    simp only [Set.indicator, Set.mem_univ_pi, W, mem_ofPred_eq, Pi.one_apply]
  calc
    _ = ∑' ι, W.indicator (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞) ι := tsum_congr he
    _ = ∑' _ : {ι : Fin k ↪ Occ ξ // ∀ j, tuple ξ ι j ∈ B (e j).1}, (1 : ℝ≥0∞) :=
      (tsum_subtype W (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞)).symm
    _ = _ := ?_
  rw [tsum_fintype, Finset.sum_const, nsmul_one, Finset.card_univ, Fintype.card_congr E,
    Fintype.card_pi, Nat.cast_prod, factorialMonomial,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_fin, card_occIn ξ (hB i) (hb i)]
  exact (ENNReal.ofReal_natCast _).symm

end IsGinUnique

/-- The ordered factorial identities imply the rectangular factorial box moments. -/
theorem isGin_hasGinibreBoxMoments {P : ProbabilityMeasure Conf} (hP : IsGin P) :
    HasGinibreBoxMoments P := by
  intro m B hB hb hd _ n
  let k := Fintype.card (Σ i, Fin (n i))
  let e : Fin k ≃ (Σ i, Fin (n i)) := (Fintype.equivFin _).symm
  have hS : MeasurableSet (Set.pi univ (fun j => B (e j).1)) :=
    MeasurableSet.pi countable_univ (fun j _ => hB (e j).1)
  have hF : Measurable ((Set.pi univ (fun j => B (e j).1)).indicator
      (1 : (Fin k → ℂ) → ℝ≥0∞)) := measurable_one.indicator hS
  have h := isGin_iff_lintegral.mp hP k _ hF
  simp_rw [IsGinUnique.occSum_box_eq _ hB hb hd n e] at h
  rw [Moments.factorialMoment_jointCountLaw _ hB, h, determinantBoxMoment_eq_of_equiv B n e,
    ← lintegral_indicator hS]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Set.pi univ (fun j => B (e j).1)
  · simp [Set.indicator_of_mem hz, ginibreDensity]
  · simp [Set.indicator_of_notMem hz]

/-- Existence and uniqueness of the infinite Ginibre law under the ordered factorial
identities `IsGin`. -/
theorem ginibre_isGin_existsUnique : ∃! μ : ProbabilityMeasure Conf, IsGin μ :=
  ⟨ginInf, ginInf_isGin, fun _ hν =>
    ginibre_existsUnique.unique (isGin_hasGinibreBoxMoments hν) ginInf_hasGinibreBoxMoments⟩

end

end GinibreLimit
