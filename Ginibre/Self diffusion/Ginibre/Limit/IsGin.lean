import Ginibre.Limit.TheoremD
import Ginibre.Conf.Campbell
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Ordered factorial moment measures of the infinite Ginibre law
-/

namespace GinibreLimit

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open Ginibre.Limit.Determine Ginibre.Limit.BoxOrder
open scoped ENNReal

noncomputable section

/-- The ordered factorial measure is the first marginal of reduced Campbell. -/
def factorialMarks (P : Measure Conf) (k : ℕ) : Measure (Fin k → ℂ) :=
  (Gamma P k).map Prod.fst

/-- Ordered Ginibre factorial density against product planar area. -/
def ginibreDensity (k : ℕ) (z : Fin k → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re

/-- The full ordered factorial identities of the Ginibre law. -/
def IsGin (P : ProbabilityMeasure Conf) : Prop :=
  ∀ k : ℕ, factorialMarks (P : Measure Conf) k = volume.withDensity (ginibreDensity k)

private theorem lintegral_factorialMarks (P : Measure Conf) (k : ℕ)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂factorialMarks P k =
      ∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι) ∂P := by
  rw [factorialMarks, lintegral_map hF measurable_fst]
  exact lintegral_Gamma P k (F ∘ Prod.fst) (hF.comp measurable_fst)

private theorem occIn_count (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S) :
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

private theorem finite_occIn (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) : Finite {u : Occ ξ // u.1 ∈ S} := by
  apply ENat.card_lt_top.mp
  have h := ξ.lt_top_of_bounded hb
  rw [← occIn_count ξ hS] at h
  exact_mod_cast h

private theorem card_occIn (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) [Fintype {u : Occ ξ // u.1 ∈ S}] :
    Fintype.card {u : Occ ξ // u.1 ∈ S} = countNat S ξ := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [countNat_cast hS hb ξ, ← occIn_count ξ hS, ENat.card_eq_coe_fintype_card]
  rfl

/-- Split an injection of occurrences into injections into disjoint windows. -/
private def boxEmbeddingsEquiv (ξ : Conf) {k m : ℕ} {B : Fin m → Set ℂ} (n : Fin m → ℕ)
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

private theorem occSum_box_eq (ξ : Conf) {k m : ℕ} {B : Fin m → Set ℂ}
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

private theorem factorialMarks_box_of_partition {k m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hd : Pairwise (Disjoint on B)) (hf : ∀ i, volume (frontier (B i)) = 0)
    (n : Fin m → ℕ) (e : Fin k ≃ (Σ i, Fin (n i))) :
    factorialMarks (ginInf : Measure Conf) k (Set.pi univ (fun j => B (e j).1)) =
      volume.withDensity (ginibreDensity k) (Set.pi univ (fun j => B (e j).1)) := by
  have hS : MeasurableSet (Set.pi univ (fun j => B (e j).1)) :=
    MeasurableSet.pi (countable_univ) (fun j _ => hB (e j).1)
  rw [← lintegral_indicator_one hS, lintegral_factorialMarks _ _ (measurable_one.indicator hS)]
  simp_rw [occSum_box_eq _ hB hb hd n e]
  rw [← Moments.factorialMoment_jointCountLaw _ hB, factorialMoment_ginInf hB hb hd hf n,
    determinantBoxMoment_eq_of_equiv B n e, withDensity_apply _ hS]
  rfl

private def windows : Set (Set ℂ) :=
  {B | MeasurableSet B ∧ Bornology.IsBounded B ∧ volume (frontier B) = 0}

private theorem nullFrontier_inter {S T : Set ℂ}
    (hS : volume (frontier S) = 0) (hT : volume (frontier T) = 0) :
    volume (frontier (S ∩ T)) = 0 :=
  measure_mono_null ((frontier_inter_subset S T).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hS hT)

private theorem nullFrontier_iUnion {ι : Type*} [Fintype ι] (B : ι → Set ℂ)
    (h : ∀ i, volume (frontier (B i)) = 0) :
    volume (frontier (⋃ i, B i)) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null h)
  simpa using (Finset.frontier_biUnion_subset Finset.univ B)

private theorem nullFrontier_iInter {ι : Type*} [Fintype ι] (B : ι → Set ℂ)
    (h : ∀ i, volume (frontier (B i)) = 0) :
    volume (frontier (⋂ i, B i)) = 0 := by
  rw [← frontier_compl (⋂ i, B i), compl_iInter]
  exact nullFrontier_iUnion (fun i => (B i)ᶜ) (fun i => by simpa only [frontier_compl] using h i)

private theorem ball_mem_windows (c : ℂ) (r : ℝ) : Metric.ball c r ∈ windows :=
  ⟨measurableSet_ball, Metric.isBounded_ball, Moments.volume_frontier_ball c r⟩

private theorem windows_piSystem : IsPiSystem windows :=
  fun _ hS _ hT _ =>
    ⟨hS.1.inter hT.1, hS.2.1.subset inter_subset_left, nullFrontier_inter hS.2.2 hT.2.2⟩

private theorem generateFrom_windows :
    MeasurableSpace.generateFrom windows = (inferInstance : MeasurableSpace ℂ) := by
  let balls : Set (Set ℂ) := {B | ∃ (c : ℂ) (r : ℝ), B = Metric.ball c r}
  have hBasis : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨c, r, rfl⟩
      exact Metric.isOpen_ball
    · intro x U hx hu
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun _ h => h.1
  · rw [BorelSpace.measurable_eq (α := ℂ), hBasis.borel_eq_generateFrom]
    exact MeasurableSpace.generateFrom_mono (by
      rintro _ ⟨c, r, rfl⟩
      exact ball_mem_windows c r)

private theorem factorialMarks_box_of_assignment {k m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, B i ∈ windows) (hd : Pairwise (Disjoint on B)) (a : Fin k → Fin m) :
    factorialMarks (ginInf : Measure Conf) k (Set.pi univ (fun j => B (a j))) =
      volume.withDensity (ginibreDensity k) (Set.pi univ (fun j => B (a j))) := by
  let n (i : Fin m) := Fintype.card {j : Fin k // a j = i}
  let e : Fin k ≃ (Σ i, Fin (n i)) :=
    (Equiv.sigmaFiberEquiv a).symm.trans (Equiv.sigmaCongrRight fun i => Fintype.equivFin _)
  have he (j : Fin k) : (e j).1 = a j := rfl
  simpa only [he] using
    (factorialMarks_box_of_partition (fun i => (hB i).1) (fun i => (hB i).2.1) hd
      (fun i => (hB i).2.2) n e)

private theorem factorialMarks_box_eq {k : ℕ} (C : Fin k → Set ℂ) (hC : ∀ i, C i ∈ windows) :
    factorialMarks (ginInf : Measure Conf) k (Set.pi univ C) =
      volume.withDensity (ginibreDensity k) (Set.pi univ C) := by
  classical
  let U := ⋃ i, C i
  let pattern (x : ℂ) (i : Fin k) : Bool := decide (x ∈ C i)
  let m := Fintype.card (Fin k → Bool)
  let e : Fin m ≃ (Fin k → Bool) := (Fintype.equivFin _).symm
  let A (j : Fin m) : Set ℂ := U ∩ pattern ⁻¹' {e j}
  have hA (j : Fin m) : A j ∈ windows := by
    let S (i : Fin k) := if e j i then C i else (C i)ᶜ
    have hset : pattern ⁻¹' {e j} = ⋂ i, S i := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, S]
      apply forall_congr'
      intro i
      cases e j i <;> simp [pattern]
    have hm (i : Fin k) : MeasurableSet (S i) := by
      cases hj : e j i
      · simpa [S, hj] using (hC i).1.compl
      · simpa [S, hj] using (hC i).1
    have hf (i : Fin k) : volume (frontier (S i)) = 0 := by
      cases hj : e j i <;> simpa [S, hj, frontier_compl] using (hC i).2.2
    have hbU : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr fun i => (hC i).2.1
    refine ⟨(MeasurableSet.iUnion fun i => (hC i).1).inter ?_, hbU.subset inter_subset_left, ?_⟩
    · rw [hset]
      exact MeasurableSet.iInter hm
    · apply nullFrontier_inter (nullFrontier_iUnion C (fun i => (hC i).2.2))
      rw [hset]
      exact nullFrontier_iInter S hf
  have hDisj : Pairwise (Disjoint on A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (e.injective (hi.2.symm.trans hj.2))
  let Assign := {a : Fin k → Fin m // ∀ i, e (a i) i = true}
  let T (a : Assign) := Set.pi univ (fun i => A (a.val i))
  have hcover : Set.pi univ C = ⋃ a : Assign, T a := by
    ext z
    constructor
    · intro hz
      have hz' := Set.mem_univ_pi.mp hz
      let a (i : Fin k) := e.symm (pattern (z i))
      have ha (i : Fin k) : e (a i) i = true := by
        simp [a, pattern, hz' i]
      apply mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      exact Set.mem_univ_pi.mpr fun i => ⟨mem_iUnion.mpr ⟨i, hz' i⟩, (e.apply_symm_apply _).symm⟩
    · intro hz
      obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      apply Set.mem_univ_pi.mpr
      intro i
      have heq : pattern (z i) = e (a.val i) := (Set.mem_univ_pi.mp ha i).2
      simpa [pattern] using (congrFun heq i).trans (a.property i)
  have hTd : Pairwise (Disjoint on T) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro z ha hb
    apply hab
    apply Subtype.ext
    funext i
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hne) (Set.mem_univ_pi.mp ha i) (Set.mem_univ_pi.mp hb i)
  have hTm (a : Assign) : MeasurableSet (T a) :=
    MeasurableSet.pi countable_univ (fun i _ => (hA (a.val i)).1)
  rw [hcover, measure_iUnion hTd hTm, measure_iUnion hTd hTm]
  exact tsum_congr fun a => factorialMarks_box_of_assignment hA hDisj a.val

private theorem ginibreDensity_measurable (k : ℕ) : Measurable (ginibreDensity k) :=
  (Complex.continuous_re.comp (Moments.continuous_det_Kinf k)).measurable.ennreal_ofReal

/-- Every ordered factorial moment measure of the infinite law has Ginibre density. -/
theorem factorialMarks_ginInf (k : ℕ) :
    factorialMarks (ginInf : Measure Conf) k = volume.withDensity (ginibreDensity k) := by
  let D (n : ℕ) : Set (Fin k → ℂ) := Set.pi univ (fun _ => Metric.ball 0 n)
  let boxes : Set (Set (Fin k → ℂ)) := Set.pi univ '' Set.pi univ (fun _ => windows)
  have hspan : IsCountablySpanning windows :=
    ⟨fun n => Metric.ball 0 n, fun n => ball_mem_windows 0 n, Metric.iUnion_ball_nat _⟩
  have hgen : (inferInstance : MeasurableSpace (Fin k → ℂ)) =
      MeasurableSpace.generateFrom boxes :=
    (generateFrom_eq_pi (fun _ => generateFrom_windows) (fun _ => hspan)).symm
  have hD : ⋃ n, D n = univ := by
    change (⋃ n : ℕ, Set.pi univ (fun _ : Fin k => Metric.ball (0 : ℂ) n)) = _
    rw [Set.iUnion_univ_pi_of_monotone (fun (_ : Fin k) n m h => Metric.ball_subset_ball (by exact_mod_cast h))]
    simp only [Metric.iUnion_ball_nat, Set.pi_univ]
  have hDB (n : ℕ) : D n ∈ boxes :=
    mem_image_of_mem _ (Set.mem_univ_pi.mpr fun _ => ball_mem_windows 0 n)
  have hfin (n : ℕ) : factorialMarks (ginInf : Measure Conf) k (D n) ≠ ⊤ := by
    have hDm : MeasurableSet (D n) :=
      MeasurableSet.pi countable_univ (fun _ _ => measurableSet_ball)
    rw [factorialMarks_box_eq _ (fun _ => ball_mem_windows 0 n), withDensity_apply _ hDm]
    exact ((det_Kinf_box_lintegral_le k (fun _ => Metric.ball 0 n)).trans_lt
      (ENNReal.prod_lt_top (fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))).ne
  refine Measure.ext_of_generateFrom_of_iUnion boxes D hgen (IsPiSystem.pi fun _ => windows_piSystem)
    hD hDB hfin ?_
  rintro _ ⟨C, hC, rfl⟩
  exact factorialMarks_box_eq C (Set.mem_univ_pi.mp hC)

theorem ginInf_isGin : IsGin ginInf := factorialMarks_ginInf

/-- The measure formulation of IsGin is equivalent to the ordered test identities. -/
theorem isGin_iff_lintegral {P : ProbabilityMeasure Conf} :
    IsGin P ↔ ∀ (k : ℕ) (F : (Fin k → ℂ) → ℝ≥0∞), Measurable F →
      (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι) ∂(P : Measure Conf)) =
        ∫⁻ z, F z * ginibreDensity k z := by
  constructor
  · intro h k F hF
    rw [← lintegral_factorialMarks _ k hF, h k,
      lintegral_withDensity_eq_lintegral_mul _ (ginibreDensity_measurable k) hF]
    simp only [Pi.mul_apply, mul_comm]
  · intro h k
    ext S hS
    let F := S.indicator (1 : (Fin k → ℂ) → ℝ≥0∞)
    have hF : Measurable F := measurable_one.indicator hS
    calc
      _ = ∫⁻ z, F z ∂factorialMarks (P : Measure Conf) k :=
        (lintegral_indicator_one hS).symm
      _ = ∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι) ∂(P : Measure Conf) :=
        lintegral_factorialMarks _ k hF
      _ = ∫⁻ z, F z * ginibreDensity k z := h k F hF
      _ = ∫⁻ z, F z ∂volume.withDensity (ginibreDensity k) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (ginibreDensity_measurable k) hF]
        simp only [Pi.mul_apply, mul_comm]
      _ = _ := lintegral_indicator_one hS

/-- The ordered factorial identity for every nonnegative Borel test of the marks. -/
theorem lintegral_ordered_ginInf (k : ℕ) {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι) ∂(ginInf : Measure Conf)) =
      ∫⁻ z, F z * ginibreDensity k z :=
  isGin_iff_lintegral.mp ginInf_isGin k F hF

private theorem fst_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) {S : Set α} (hS : MeasurableSet S) :
    (ρ.restrict (Prod.fst ⁻¹' S)).fst = ρ.fst.restrict S := by
  ext T hT
  rw [Measure.fst_apply hT, Measure.restrict_apply (measurable_fst hT),
    Measure.restrict_apply hT, Measure.fst_apply (hT.inter hS), Set.preimage_inter]

private theorem sum_restrict_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    Measure.sum (fun j => ρ.restrict (Prod.fst ⁻¹' disjointed (spanningSets ρ.fst) j)) = ρ := by
  have hd : Pairwise (Disjoint on fun j => (Prod.fst : α × β → α) ⁻¹'
      disjointed (spanningSets ρ.fst) j) :=
    fun _ _ hij => (disjoint_disjointed (spanningSets ρ.fst) hij).preimage Prod.fst
  rw [← Measure.restrict_iUnion hd (fun j =>
      measurable_fst (MeasurableSet.disjointed (measurableSet_spanningSets ρ.fst) j)),
    ← Set.preimage_iUnion, iUnion_disjointed, iUnion_spanningSets, Set.preimage_univ,
    Measure.restrict_univ]

private theorem combine_disintegrations {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (K : ℕ → Kernel α β)
    (hKmarkov : ∀ j, IsMarkovKernel (K j))
    (hpiece : ∀ j, (ρ.fst.restrict (disjointed (spanningSets ρ.fst) j)) ⊗ₘ K j =
      ρ.restrict (Prod.fst ⁻¹' disjointed (spanningSets ρ.fst) j)) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ρ.fst ⊗ₘ κ = ρ := by
  let μ := ρ.fst
  let S := disjointed (spanningSets μ)
  have hS (j : ℕ) : MeasurableSet (S j) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ) j
  have hK : Measurable fun p : ℕ × α => K p.1 p.2 :=
    measurable_from_prod_countable_right fun j => (K j).measurable
  let κ : Kernel α β := ⟨fun a => K (spanningSetsIndex μ a) a,
    hK.comp ((measurableSet_spanningSetsIndex μ).prodMk measurable_id)⟩
  have hk : IsMarkovKernel κ :=
    ⟨fun a => (hKmarkov (spanningSetsIndex μ a)).isProbabilityMeasure a⟩
  have hlocal (j : ℕ) : (μ.restrict (S j)) ⊗ₘ κ = ρ.restrict (Prod.fst ⁻¹' S j) := by
    have hcongr : (μ.restrict (S j)) ⊗ₘ κ = (μ.restrict (S j)) ⊗ₘ K j := by
      apply Measure.compProd_congr
      filter_upwards [ae_restrict_mem (hS j)] with a ha
      change K (spanningSetsIndex μ a) a = K j a
      rw [(spanningSetsIndex_eq_iff μ).2 ha]
    exact hcongr.trans (hpiece j)
  have (j : ℕ) : IsFiniteMeasure (μ.restrict (S j)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ j)
  refine ⟨κ, hk, ?_⟩
  change μ ⊗ₘ κ = ρ
  calc
    μ ⊗ₘ κ = (Measure.sum fun j => μ.restrict (S j)) ⊗ₘ κ := by
      have hsum : (Measure.sum fun j => μ.restrict (S j)) = μ :=
        sum_restrict_disjointed_spanningSets μ μ
      rw [hsum]
    _ = Measure.sum (fun j => (μ.restrict (S j)) ⊗ₘ κ) := Measure.compProd_sum_left
    _ = Measure.sum (fun j => ρ.restrict (Prod.fst ⁻¹' S j)) :=
      congrArg Measure.sum (funext hlocal)
    _ = ρ := sum_restrict_fst ρ

private theorem disintegrate_of_sigmaFinite_fst {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ρ.fst ⊗ₘ κ = ρ := by
  let S := disjointed (spanningSets ρ.fst)
  have hS (j : ℕ) : MeasurableSet (S j) :=
    MeasurableSet.disjointed (measurableSet_spanningSets ρ.fst) j
  let ρj (j : ℕ) := ρ.restrict (Prod.fst ⁻¹' S j)
  have (j : ℕ) : IsFiniteMeasure (ρj j) := by
    constructor
    change (ρ.restrict (Prod.fst ⁻¹' S j)) univ < ⊤
    rw [Measure.restrict_apply_univ, ← Measure.fst_apply (hS j)]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ρ.fst j)
  refine combine_disintegrations ρ (fun j => (ρj j).condKernel) (fun _ => inferInstance) fun j => ?_
  change (ρ.fst.restrict (S j)) ⊗ₘ (ρj j).condKernel = ρj j
  exact (congrArg (fun μ => μ ⊗ₘ (ρj j).condKernel) (fst_restrict_preimage ρ (hS j))).symm.trans
    ((ρj j).disintegrate (ρj j).condKernel)

/-- A jointly measurable Markov kernel of the erased remainder, conditional on the ordered marks. -/
theorem exists_ginInf_remainderKernel (k : ℕ) :
    ∃ κ : Kernel (Fin k → ℂ) Conf, IsMarkovKernel κ ∧
      (volume.withDensity (ginibreDensity k)) ⊗ₘ κ = Gamma (ginInf : Measure Conf) k := by
  have hfst : (Gamma (ginInf : Measure Conf) k).fst = volume.withDensity (ginibreDensity k) :=
    factorialMarks_ginInf k
  have : SigmaFinite ((Gamma (ginInf : Measure Conf) k).fst) := by
    rw [hfst]
    exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have : Nonempty Conf := ⟨ofTuple (fun i : Fin 0 => i.elim0)⟩
  obtain ⟨κ, hk, h⟩ := disintegrate_of_sigmaFinite_fst (Gamma (ginInf : Measure Conf) k)
  exact ⟨κ, hk, hfst ▸ h⟩

/-- The full ordered Campbell identity, including tests of the erased remainder. -/
theorem exists_ginInf_lintegral_Campbell (k : ℕ) :
    ∃ κ : Kernel (Fin k → ℂ) Conf, IsMarkovKernel κ ∧
      ∀ (F : (Fin k → ℂ) × Conf → ℝ≥0∞), Measurable F →
        (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, F (tuple ξ ι, erase ξ ι) ∂(ginInf : Measure Conf)) =
          ∫⁻ z, ginibreDensity k z * (∫⁻ ζ, F (z, ζ) ∂κ z) := by
  obtain ⟨κ, hk, h⟩ := exists_ginInf_remainderKernel k
  refine ⟨κ, hk, fun F hF => ?_⟩
  have : SigmaFinite (volume.withDensity (ginibreDensity k)) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  rw [← lintegral_Gamma _ k F hF, ← h, Measure.lintegral_compProd hF,
    lintegral_withDensity_eq_lintegral_mul _ (ginibreDensity_measurable k)
      (hF.lintegral_kernel_prod_right' (κ := κ))]
  rfl

end

end GinibreLimit
