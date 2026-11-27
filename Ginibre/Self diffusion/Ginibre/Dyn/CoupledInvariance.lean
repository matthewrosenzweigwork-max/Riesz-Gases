import Ginibre.Dyn.JointCoupledIdentification
import Ginibre.Dyn.MarkedCounted
import Ginibre.Dyn.SigmaFiniteSegments

/-! Detailed balance of the pinned coupled kernel on the infinite Campbell
intensity. Finite-mass indicator tests suffice for positive-time symmetry. -/

noncomputable section

namespace Ginibre.Dyn.CoupledInvariance

open Filter Set MeasureTheory ProbabilityTheory
open Ginibre.Dirichlet DiffusionUniqueness
open Ginibre.Dyn.CoupledCoordinates (M)
open Ginibre.Dyn.CoupledForm (coupledForm)
open Ginibre.Dyn.TaggedCore (Lab Γ)
open Ginibre.Dyn.JointCoupledIdentification (Pxy)
open Ginibre.Dyn.MarkedCounted (Qgin)
open scoped NNReal ENNReal ProbabilityTheory

theorem sigmaFinite_M : SigmaFinite M := by
  rw [← CoupledCoordinates.map_recentre_gamma]
  exact CoupledCoordinates.recentreHomeomorph.toMeasurableEquiv.sigmaFinite_map

theorem Pxy_competitor (hMarked : competitor TaggedForm.markedForm Qgin) :
    competitor coupledForm Pxy :=
  (JointCoupledIdentification.ginInf_coupled_pathTarget_of_markedCompetitor hMarked).1

theorem ae_Pxy_normal (hMarked : competitor TaggedForm.markedForm Qgin) :
    ∀ᵐ q ∂M, ∀ᵐ w ∂Pxy q, w 0 = q := by
  obtain ⟨_, Y, hY, _, _⟩ := Pxy_competitor hMarked
  have hae : ∀ᵐ q ∂M, q ∈ Y := ae_iff.mpr (measure_zero_of_polar coupledForm hY.2.1)
  exact hae.mono fun q hq => (hY.2.2 q hq).mono fun _ hw => hw.1

theorem Pxy_shiftLaw (hMarked : competitor TaggedForm.markedForm Qgin) :
    DiffusionReversal.ShiftLaw Pxy M := by
  obtain ⟨_, Y, hY, _, hWhole⟩ := Pxy_competitor hMarked
  have hae : ∀ᵐ q ∂M, q ∈ Y := ae_iff.mpr (measure_zero_of_polar coupledForm hY.2.1)
  intro t C hC
  filter_upwards [hae] with q hq
  change Pxy q (shift t ⁻¹' C) = ∫⁻ w, Pxy (ev t w) C ∂Pxy q
  simpa only [univ_inter, Measure.restrict_univ] using hWhole q hq t univ MeasurableSet.univ C hC

instance pt_Pxy_markov (t : ℝ≥0) : IsMarkovKernel (pt Pxy t) :=
  Kernel.IsMarkovKernel.map Pxy (ContinuousMap.measurable_eval t)

private theorem symmetric_measure_sigmaFinite
    {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    {μ : Measure X} [SigmaFinite μ] (F : ClosedForm (Lp ℝ 2 μ) D)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : Kernel X X} [IsMarkovKernel K]
    (hr : F.RepresentsQC T K) (hsym : ∀ f g, inner ℝ (T f) g = inner ℝ f (T g)) :
    (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K := by
  classical
  have hrect {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAf : μ A ≠ ⊤) (hBf : μ B ≠ ⊤) :
      ((μ ⊗ₘ K) (A ×ˢ B)).toReal =
        inner ℝ (indicatorConstLp 2 hA hAf (1 : ℝ)) (T (indicatorConstLp 2 hB hBf (1 : ℝ))) := by
    let f := B.indicator (1 : X → ℝ)
    have hf : MemLp f 2 μ := memLp_indicator_const 2 hB 1 (Or.inr hBf)
    have hv := (hr f (measurable_const.indicator hB) ⟨1, fun x => by
      by_cases hx : x ∈ B <;> simp [f, hx]⟩ hf).2.2
    have he : hf.toLp f = indicatorConstLp 2 hB hBf (1 : ℝ) :=
      Lp.ext (hf.coeFn_toLp.trans indicatorConstLp_coeFn.symm)
    rw [he] at hv
    rw [Measure.compProd_apply_prod hA hB, L2.inner_indicatorConstLp_one,
      ← integral_toReal (K.measurable_coe hB).aemeasurable
        (Eventually.of_forall fun x => measure_lt_top (K x) B)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hv] with x hx
    change _ = ∫ y, B.indicator (1 : X → ℝ) y ∂K x at hx
    rw [integral_indicator_one hB] at hx
    exact hx.symm
  have hfinite {A B : Set X} (hA : MeasurableSet A) (hAf : μ A ≠ ⊤) :
      (μ ⊗ₘ K) (A ×ˢ B) ≠ ⊤ := by
    have hle : (μ ⊗ₘ K) (A ×ˢ B) ≤ μ A := by
      calc
        _ ≤ (μ ⊗ₘ K) (A ×ˢ univ) := measure_mono (prod_mono Subset.rfl (subset_univ _))
        _ = μ A := by rw [Measure.compProd_apply_prod hA MeasurableSet.univ]; simp
    exact ne_top_of_le_ne_top hAf hle
  have hswap {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAf : μ A ≠ ⊤) (hBf : μ B ≠ ⊤) :
      (μ ⊗ₘ K) (A ×ˢ B) = (μ ⊗ₘ K) (B ×ˢ A) := by
    apply (ENNReal.toReal_eq_toReal_iff' (hfinite hA hAf) (hfinite hB hBf)).mp
    rw [hrect hA hB hAf hBf, hrect hB hA hBf hAf, ← hsym, real_inner_comm]
  let E := spanningSets μ
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_spanningSets μ n
  have hmE : Monotone E := monotone_spanningSets μ
  have hU : ⋃ n, E n = univ := iUnion_spanningSets μ
  have hEn (n : ℕ) : μ (E n) ≠ ⊤ := (measure_spanningSets_lt_top μ n).ne
  have cover (A B : Set X) : ⋃ n, ((A ∩ E n) ×ˢ (B ∩ E n)) = A ×ˢ B := by
    ext q
    simp only [mem_iUnion, mem_prod, mem_inter_iff]
    constructor
    · rintro ⟨_, ⟨⟨ha, _⟩, hb, _⟩⟩
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      have hmem (x : X) : ∃ n, x ∈ E n :=
        mem_iUnion.mp (hU ▸ mem_univ x)
      obtain ⟨n, hn⟩ := hmem q.1
      obtain ⟨j, hj⟩ := hmem q.2
      exact ⟨max n j, ⟨ha, hmE (le_max_left _ _) hn⟩, hb, hmE (le_max_right _ _) hj⟩
  have hrect_all {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (μ ⊗ₘ K) (A ×ˢ B) = (μ ⊗ₘ K) (B ×ˢ A) := by
    have hmono (A B : Set X) : Monotone fun n => (A ∩ E n) ×ˢ (B ∩ E n) :=
      fun _ _ hn => prod_mono (inter_subset_inter_right _ (hmE hn)) (inter_subset_inter_right _ (hmE hn))
    rw [← cover A B, ← cover B A, (hmono A B).measure_iUnion, (hmono B A).measure_iUnion]
    apply iSup_congr
    intro n
    exact hswap (hA.inter (hE n)) (hB.inter (hE n))
      (ne_top_of_le_ne_top (hEn n) (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top (hEn n) (measure_mono inter_subset_right))
  symm
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n => E n ×ˢ E n)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ (fun n => hfinite (hE n) (hEn n)) ?_
  · simpa only [univ_inter, univ_prod_univ] using cover univ univ
  · intro n
    exact ⟨E n, hE n, E n, hE n, rfl⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
    exact hrect_all hA hB

theorem ae_pt_Pxy_zero (hMarked : competitor TaggedForm.markedForm Qgin) :
    ∀ᵐ q ∂M, pt Pxy 0 q = Kernel.id q := by
  filter_upwards [ae_Pxy_normal hMarked] with q hq
  have he : Measurable (ev (X := Lab) 0) := ContinuousMap.measurable_eval 0
  rw [pt, Kernel.map_apply _ he, Kernel.id_apply]
  exact (Measure.map_congr hq).trans (by simp)

theorem Pxy_swap_symmetric (hMarked : competitor TaggedForm.markedForm Qgin) (t : ℝ≥0) :
    (M ⊗ₘ pt Pxy t).map Prod.swap = M ⊗ₘ pt Pxy t := by
  let : SigmaFinite M := sigmaFinite_M
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Measure.compProd_congr (ae_pt_Pxy_zero hMarked), Measure.compProd_id,
      Measure.map_map measurable_swap (measurable_id.prod measurable_id)]
    rfl
  · obtain ⟨_, _, _, hQC, _⟩ := Pxy_competitor hMarked
    exact symmetric_measure_sigmaFinite coupledForm (hQC t (pos_of_ne_zero ht))
      (coupledForm.semigroup_symm t)

theorem Pxy_stationary (hMarked : competitor TaggedForm.markedForm Qgin) (t : ℝ≥0) :
    M.bind (pt Pxy t) = M := by
  simpa only [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] using
    congrArg Measure.fst (Pxy_swap_symmetric hMarked t)

/-- The σ-finite path intensity of the pinned coupled kernel is reversible on each closed segment. -/
theorem Pxy_segment_reversal (hMarked : competitor TaggedForm.markedForm Qgin) (T : ℝ≥0) :
    (M.bind Pxy).map (DiffusionReversal.revSeg T) = (M.bind Pxy).map (DiffusionReversal.seg T) := by
  let : SigmaFinite M := sigmaFinite_M
  exact SigmaFiniteSegments.segment_reversal Pxy
    (ae_Pxy_normal hMarked) (Pxy_shiftLaw hMarked) (Pxy_swap_symmetric hMarked) T

end Ginibre.Dyn.CoupledInvariance
