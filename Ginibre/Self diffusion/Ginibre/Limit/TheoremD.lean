import Ginibre.Limit.Moments
import Ginibre.Limit.NullFront
import Ginibre.Limit.BoxOrder
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The unmarked infinite-volume Ginibre law

Compactness supplies a subsequential limit. The factorial box moments on continuity
windows characterize every such limit along indices tending to infinity.
-/

namespace GinibreLimit

open Filter MeasureTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.Finite
open Ginibre.Limit.Determine Ginibre.Limit.BoxOrder Ginibre.Limit.NullFront
open scoped ENNReal

noncomputable section

/-- The rectangular factorial characterization on bounded continuity windows. -/
def HasGinibreBoxMoments (μ : ProbabilityMeasure Conf) : Prop :=
  ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
    (∀ i, Bornology.IsBounded (B i)) → Pairwise (Disjoint on B) →
    (∀ i, volume (frontier (B i)) = 0) → ∀ k : Fin m → ℕ,
      factorialMoment (jointCountLaw (μ : Measure Conf) B) k = determinantBoxMoment B k

theorem hasGinibreBoxMoments_of_tendsto {s : ℕ → ℕ} {μ : ProbabilityMeasure Conf}
    (hs : Tendsto s atTop atTop) (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ)) :
    HasGinibreBoxMoments μ :=
  fun _ _ hB hb hd hfront k => Moments.factorialMoment_of_tendsto hs hμ hB hb hd hfront k

private theorem eq_of_hasGinibreBoxMoments {μ ν : ProbabilityMeasure Conf}
    (hμ : HasGinibreBoxMoments μ) (hν : HasGinibreBoxMoments ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact confLaw_eq_of_nullFrontier_determinantBoxMoments
    (fun m B hB hb hfront hd k => ⟨hμ m B hB hb hd hfront k, hν m B hB hb hd hfront k⟩)

/-- Existence and uniqueness for the rectangular factorial identities. -/
theorem ginibre_existsUnique : ∃! μ : ProbabilityMeasure Conf, HasGinibreBoxMoments μ := by
  obtain ⟨μ, _, t, ht, hμ⟩ := exists_tendsto_subseq_gin id
  have hbox := hasGinibreBoxMoments_of_tendsto ht.tendsto_atTop hμ
  exact ⟨μ, hbox, fun ν hν => eq_of_hasGinibreBoxMoments hν hbox⟩

/-- Infinite-volume Ginibre probability on counting configurations. -/
def ginInf : ProbabilityMeasure Conf :=
  Classical.choose ginibre_existsUnique.exists

theorem ginInf_hasGinibreBoxMoments : HasGinibreBoxMoments ginInf :=
  Classical.choose_spec ginibre_existsUnique.exists

theorem factorialMoment_ginInf {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hd : Pairwise (Disjoint on B)) (hfront : ∀ i, volume (frontier (B i)) = 0)
    (k : Fin m → ℕ) :
    factorialMoment (jointCountLaw (ginInf : Measure Conf) B) k = determinantBoxMoment B k :=
  ginInf_hasGinibreBoxMoments m B hB hb hd hfront k

/-- The full sequence of finite laws converges weakly to the infinite law. -/
theorem unmarked_tendsto : Tendsto gin atTop (𝓝 ginInf) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨μ, _, t, ht, hμ⟩ := exists_tendsto_subseq_gin s
  have h : μ = ginInf :=
    eq_of_hasGinibreBoxMoments
      (hasGinibreBoxMoments_of_tendsto (hs.comp ht.tendsto_atTop) hμ)
      ginInf_hasGinibreBoxMoments
  exact ⟨t, h ▸ hμ⟩

/-- The intensity upper bound, directly from weak convergence. -/
theorem lintegral_count_ginInf_le {B : Set ℂ} (hb : Bornology.IsBounded B) :
    ∫⁻ ξ, ξ.toMeasure B ∂(ginInf : Measure Conf) ≤ ENNReal.ofReal Real.pi⁻¹ * volume B :=
  Moments.lintegral_count_le_of_tendsto (s := id) unmarked_tendsto hb

private theorem lintegral_count_ginInf_of_nullFrontier {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (hfront : volume (frontier B) = 0) :
    ∫⁻ ξ, ξ.toMeasure B ∂(ginInf : Measure Conf) = ENNReal.ofReal Real.pi⁻¹ * volume B := by
  have h := factorialMoment_ginInf (B := fun _ : Fin 1 => B)
    (fun _ => hB) (fun _ => hb) (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
    (fun _ => hfront) (fun _ => 1)
  rw [Moments.factorialMoment_jointCountLaw _ (fun _ => hB), determinantBoxMoment_single] at h
  have hcount (ξ : Conf) :
      ENNReal.ofReal (factorialMonomial (fun _ : Fin 1 => 1)
        (Moments.cntVec (fun _ => B) ξ)) = ξ.toMeasure B := by
    simp only [factorialMonomial, Fin.prod_univ_one, Nat.descFactorial_one, Moments.cntVec,
      ENNReal.ofReal_natCast]
    exact countNat_cast hB hb ξ
  simp_rw [hcount, Matrix.det_fin_one, Matrix.of_apply, Kinf_diag, Complex.ofReal_re] at h
  rwa [setLIntegral_const, volume_pi_pi, Fin.prod_univ_one] at h

/-- The limiting intensity is planar area times the Ginibre density on bounded Borel sets. -/
theorem lintegral_count_ginInf {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ∫⁻ ξ, ξ.toMeasure B ∂(ginInf : Measure Conf) = ENNReal.ofReal Real.pi⁻¹ * volume B := by
  let I : Measure ℂ := (ginInf : Measure Conf).bind Conf.toMeasure
  let A : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)
  have hI {S : Set ℂ} (hS : MeasurableSet S) :
      I S = ∫⁻ ξ, ξ.toMeasure S ∂(ginInf : Measure Conf) :=
    Measure.bind_apply hS measurable_toMeasure.aemeasurable
  have hA (S : Set ℂ) : A S = ENNReal.ofReal Real.pi⁻¹ * volume S :=
    (Measure.smul_apply _ _ _).trans (smul_eq_mul _ _)
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
  let V := Metric.ball (0 : ℂ) R
  have hVB : V ∩ B = B := inter_eq_right.mpr (show B ⊆ V from hR)
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hIV : I V = A V := by
    rw [hI hV, hA]
    exact lintegral_count_ginInf_of_nullFrontier hV Metric.isBounded_ball
      (Moments.volume_frontier_ball 0 R)
  have hle {S : Set ℂ} (hS : MeasurableSet S) (hs : Bornology.IsBounded S) : I S ≤ A S := by
    rw [hI hS, hA]
    exact lintegral_count_ginInf_le hs
  have hfin : A (V \ B) ≠ ⊤ := by
    rw [hA]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)).ne
  have hadd (μ : Measure ℂ) : μ (V \ B) + μ B = μ V := by
    simpa only [hVB] using measure_sdiff_add_inter (μ := μ) V hB
  suffices he : I B = A B by
    rwa [hI hB, hA] at he
  refine le_antisymm (hle hB hb) (ENNReal.le_of_add_le_add_left hfin ?_)
  calc A (V \ B) + A B = A V := hadd A
    _ = I V := hIV.symm
    _ = I (V \ B) + I B := (hadd I).symm
    _ ≤ A (V \ B) + I B :=
      add_le_add_left (hle (hV.diff hB) (Metric.isBounded_ball.subset sdiff_subset)) _

/-- Uniform factorial count bound over all finite Ginibre laws and all Borel windows. -/
theorem lintegral_facCount_gin_le (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫⁻ ξ, Moments.facCount k B ξ ∂(gin N : Measure Conf) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume B) ^ k := by
  rw [Moments.lintegral_facCount_gin N k hB, mul_pow]
  exact Moments.setLIntegral_det_Kfin_le N k B

end

end GinibreLimit
