import Ginibre.Fluct.PalmGapEstimates
import Ginibre.Dyn.PoleTail
import Ginibre.Dyn.FiniteIBP

/-! Finite Palm integration and local convergence for the Palm-gap estimates. -/

namespace Ginibre.Fluct.Palm

open Filter Function MeasureTheory Set
open MeasureTheory.Measure (QuasiMeasurePreserving quasiMeasurePreserving_snd)
open scoped ENNReal NNReal Topology ComplexConjugate

open Ginibre.ConfSpace (Conf ofTuple measurable_ofTuple)
open Ginibre.Dyn.FiniteOrbit (orbitalMatrix shiftedFiniteLaw shiftedProcess shiftedFiniteLaw_apply
  localTest_tendsto)
open GinibrePalm (palmLaw)
open Ginibre.Finite (phi)

noncomputable section

/-! ## The finite-law density and slot deletion -/

private theorem continuous_orbitalDet (N : ℕ) :
    Continuous (fun x : Fin N → ℂ => (orbitalMatrix 1 N x).det) := by
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  have h : Continuous (phi (1 + j.val)) := by unfold phi; fun_prop
  exact h.comp (continuous_apply i)

private theorem continuous_palmGroundArea (N : ℕ) : Continuous (palmGroundArea N) :=
  (continuous_orbitalDet N).div_const _
/-- The normalized area ground wave gives the finite Palm probability density. -/
theorem shiftedFiniteLaw_eq_palmGroundArea (N : ℕ) :
    shiftedFiniteLaw 1 N = volume.withDensity (fun x => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)) := by
  ext A hA
  rw [shiftedFiniteLaw_apply _ _ hA, withDensity_apply _ hA]
  have hN : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h (x : Fin N → ℂ) : ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2) =
      (N.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖(orbitalMatrix 1 N x).det‖ ^ 2) := by
    unfold palmGroundArea
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hN.le, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  simp_rw [h]
  rw [lintegral_const_mul]
  exact ((continuous_orbitalDet N).norm.pow 2).measurable.ennreal_ofReal

/-- The first-coordinate deletion integral in area has exactly the normalized
finite Palm density as its weight. -/
theorem integral_shiftedFiniteLaw_eq_groundArea {N : ℕ} (F : (Fin N → ℂ) → ℝ) :
    (∫ x, F x ∂shiftedFiniteLaw 1 N) = ∫ x : Fin N → ℂ, ‖palmGroundArea N x‖ ^ 2 * F x := by
  have hm : Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)) :=
    ((continuous_palmGroundArea N).norm.pow 2).measurable.ennreal_ofReal
  rw [shiftedFiniteLaw_eq_palmGroundArea, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

private def palmSplit {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → ℂ) ≃ᵐ ℂ × (Fin n → ℂ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) i

private theorem palmSplit_measurePreserving {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (palmSplit i) volume
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
  volume_preserving_piFinSuccAbove (fun _ => ℂ) i

private theorem palmSplit_symm_apply {n : ℕ} (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    (palmSplit i).symm (z, y) = i.insertNth z y := rfl

private theorem palmSplit_zero_symm_apply {n : ℕ} (z : ℂ) (y : Fin n → ℂ) :
    (palmSplit (0 : Fin (n + 1))).symm (z, y) = Fin.cons z y :=
  Fin.insertNth_zero' z y

private def palmSlotPerm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := i.insertNth (α := fun _ : Fin (n + 1) => Fin (n + 1)) (0 : Fin (n + 1)) Fin.succ
  invFun := Fin.cons (α := fun _ : Fin (n + 1) => Fin (n + 1)) i i.succAbove
  left_inv j := by
    refine (i.forall_iff_succAbove (P := fun k =>
      Fin.cons (α := fun _ : Fin (n + 1) => Fin (n + 1)) i i.succAbove (i.insertNth (α := fun _ : Fin (n + 1) => Fin (n + 1)) (0 : Fin (n + 1)) Fin.succ k) = k)).mpr ⟨?_, ?_⟩ j
    · rw [Fin.insertNth_apply_same, Fin.cons_zero]
    · intro k
      rw [Fin.insertNth_apply_succAbove, Fin.cons_succ]
  right_inv j := by
    refine Fin.cases (motive := fun k =>
      i.insertNth (α := fun _ : Fin (n + 1) => Fin (n + 1)) (0 : Fin (n + 1)) Fin.succ (Fin.cons (α := fun _ : Fin (n + 1) => Fin (n + 1)) i i.succAbove k) = k) ?_ ?_ j
    · rw [Fin.cons_zero, Fin.insertNth_apply_same]
    · intro k
      rw [Fin.cons_succ, Fin.insertNth_apply_succAbove]

private theorem palmInsert_eq_cons_comp {n : ℕ} (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    i.insertNth z y = Fin.cons z y ∘ palmSlotPerm i := by
  funext j
  refine (i.forall_iff_succAbove (P := fun k =>
      i.insertNth (α := fun _ : Fin (n + 1) => ℂ) z y k = (Fin.cons z y ∘ palmSlotPerm i) k)).mpr ⟨?_, ?_⟩ j
  · simp only [Function.comp_apply, palmSlotPerm, Equiv.coe_fn_mk,
      Fin.insertNth_apply_same, Fin.cons_zero]
  · intro j
    simp only [Function.comp_apply, palmSlotPerm, Equiv.coe_fn_mk,
      Fin.insertNth_apply_succAbove, Fin.cons_succ]

private theorem ofTuple_comp_perm {n : ℕ} (x : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    ofTuple (x ∘ π) = ofTuple x := by
  apply Ginibre.ConfSpace.Conf.ext
  simp only [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.Finite.conf]
  exact Fintype.sum_equiv π (fun j => Measure.dirac (x (π j))) (fun j => Measure.dirac (x j))
    (fun _ => rfl)

private theorem groundArea_norm_comp_perm {n : ℕ} (x : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    ‖palmGroundArea n (x ∘ π)‖ = ‖palmGroundArea n x‖ := by
  have hmat : orbitalMatrix 1 n (x ∘ π) = (orbitalMatrix 1 n x).submatrix π id := by
    ext i j
    rfl
  unfold palmGroundArea
  rw [hmat, Matrix.det_permute, norm_div, norm_div, norm_mul]
  have hs : ‖(↑(Equiv.Perm.sign π) : ℂ)‖ = 1 := by
    have h := congrArg norm (Ginibre.Finite.Gaudin.sign_sq π)
    rw [norm_mul, norm_one] at h
    nlinarith [norm_nonneg (↑(Equiv.Perm.sign π) : ℂ)]
  rw [hs, one_mul]

/-- The individual summand of the labelled deletion-square statistic. -/
def palmWindowDeletionSlot {n : ℕ} (B : Set ℂ) (f : Conf → ℝ)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ) : ℝ :=
  open Classical in
  if x i ∈ B then (f (ofTuple x) - f (ofTuple (x ∘ i.succAbove))) ^ 2 else 0

private theorem deletionSlot_nonneg {n : ℕ} {B : Set ℂ} {f : Conf → ℝ}
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ) : 0 ≤ palmWindowDeletionSlot B f i x := by
  unfold palmWindowDeletionSlot
  split <;> positivity

private theorem deletionSlot_aemeasurable {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {f : Conf → ℝ}
    (hfull : AEMeasurable (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) volume)
    (hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume)
    (i : Fin (n + 1)) :
    AEMeasurable (palmWindowDeletionSlot B f i) (shiftedFiniteLaw 1 (n + 1)) := by
  classical
  have hdrop : QuasiMeasurePreserving (fun x : Fin (n + 1) → ℂ => x ∘ i.succAbove) volume volume :=
    (quasiMeasurePreserving_snd (μ := (volume : Measure ℂ))
      (ν := (volume : Measure (Fin n → ℂ)))).comp (palmSplit_measurePreserving i).quasiMeasurePreserving
  have hm : AEMeasurable (palmWindowDeletionSlot B f i) (volume : Measure (Fin (n + 1) → ℂ)) := by
    unfold palmWindowDeletionSlot
    exact ((hfull.sub (hsmall.comp_quasiMeasurePreserving hdrop)).pow_const 2).indicator
      ((measurable_pi_apply i) hB)
  apply hm.mono_ac
  rw [shiftedFiniteLaw_eq_palmGroundArea]
  exact withDensity_absolutelyContinuous _ _

private theorem deletionSlot_insert {n : ℕ} (B : Set ℂ) (f : Conf → ℝ)
    (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    palmWindowDeletionSlot B f i (i.insertNth z y) = palmWindowDeletionSlot B f 0 (Fin.cons z y) := by
  have hdel : (i.insertNth z y) ∘ i.succAbove = y := by
    funext j
    simp
  have hdel0 : (Fin.cons z y) ∘ (0 : Fin (n + 1)).succAbove = y := by
    funext j
    simp
  have hconf : ofTuple (i.insertNth z y) = ofTuple (Fin.cons z y) := by
    rw [palmInsert_eq_cons_comp]
    exact ofTuple_comp_perm _ _
  unfold palmWindowDeletionSlot
  rw [Fin.insertNth_apply_same, Fin.cons_zero, hdel, hdel0, hconf]

private theorem deletionSlot_integrable {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {f : Conf → ℝ}
    (hfull : AEMeasurable (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) volume)
    (hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume)
    (h : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)))
    (i : Fin (n + 1)) : Integrable (palmWindowDeletionSlot B f i) (shiftedFiniteLaw 1 (n + 1)) := by
  apply h.mono' (deletionSlot_aemeasurable hB hfull hsmall i).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (deletionSlot_nonneg i x)]
  change palmWindowDeletionSlot B f i x ≤ ∑ j : Fin (n + 1), palmWindowDeletionSlot B f j x
  exact Finset.single_le_sum (fun j _ => deletionSlot_nonneg j x) (Finset.mem_univ i)

private theorem integral_deletionSlot_eq_first {n : ℕ} (B : Set ℂ) (f : Conf → ℝ)
    (i : Fin (n + 1)) :
    (∫ x, palmWindowDeletionSlot B f i x ∂shiftedFiniteLaw 1 (n + 1)) =
      ∫ x, palmWindowDeletionSlot B f 0 x ∂shiftedFiniteLaw 1 (n + 1) := by
  rw [integral_shiftedFiniteLaw_eq_groundArea, integral_shiftedFiniteLaw_eq_groundArea]
  rw [← ((palmSplit_measurePreserving i).symm (palmSplit i)).integral_comp']
  rw [← ((palmSplit_measurePreserving (0 : Fin (n + 1))).symm (palmSplit 0)).integral_comp'
    (fun x => ‖palmGroundArea (n + 1) x‖ ^ 2 * palmWindowDeletionSlot B f 0 x)]
  apply integral_congr_ae
  exact ae_of_all _ fun ⟨z,y⟩ => by
    change ‖palmGroundArea (n + 1) ((palmSplit i).symm (z,y))‖ ^ 2 *
      palmWindowDeletionSlot B f i ((palmSplit i).symm (z,y)) =
      ‖palmGroundArea (n + 1) ((palmSplit (0 : Fin (n + 1))).symm (z,y))‖ ^ 2 *
        palmWindowDeletionSlot B f 0 ((palmSplit (0 : Fin (n + 1))).symm (z,y))
    rw [palmSplit_symm_apply, palmSplit_zero_symm_apply, deletionSlot_insert]
    rw [palmInsert_eq_cons_comp, groundArea_norm_comp_perm]

/-- The exact factor `N` converts one deleted slot into the full deletion
expectation in (4.8). -/
theorem palmWindowDeletionSquare_integral {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {f : Conf → ℝ}
    (hfull : AEMeasurable (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) volume)
    (hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume)
    (h : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1))) :
    (∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1)) =
      (n + 1 : ℝ) * ∫ x, palmWindowDeletionSlot B f 0 x ∂shiftedFiniteLaw 1 (n + 1) := by
  change (∫ x, ∑ i : Fin (n + 1), palmWindowDeletionSlot B f i x ∂shiftedFiniteLaw 1 (n + 1)) = _
  rw [integral_finsetSum _ (fun i _ => deletionSlot_integrable hB hfull hsmall h i)]
  simp_rw [integral_deletionSlot_eq_first B f]
  simp [nsmul_eq_mul]


/-! ## Local mean and variance -/

/-- Real local tests in labelled coordinates converge under the finite Palm
laws, with the same count growth as the unlabelled theorem. -/
theorem palmLocalRealIntegral_tendsto {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {f : Conf → ℝ} (hf : Measurable f)
    (hloc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → f ξ = f η)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ ξ, |f ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) :
    Tendsto (fun N => ∫ x, f (ofTuple x) ∂shiftedFiniteLaw 1 N) atTop
      (𝓝 (∫ ξ, f ξ ∂palmLaw)) := by
  have h := localTest_tendsto hB hb (F := fun ξ => (f ξ : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf)
    (fun ξ η he => congrArg ((↑) : ℝ → ℂ) (hloc ξ η he)) hC d
    (fun ξ => by simpa using hbound ξ)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] at hr
  convert hr using 1
  funext N
  change _ = ∫ ξ, f ξ ∂(shiftedFiniteLaw 1 N).map ofTuple
  rw [integral_map (measurable_ofTuple N).aemeasurable hf.aestronglyMeasurable]

/-- The centered second-moment expression for a count-polynomial local
statistic converges with exact normalization. -/
theorem palmLocalRealVariance_tendsto {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {f : Conf → ℝ} (hf : Measurable f)
    (hloc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → f ξ = f η)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ ξ, |f ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) :
    Tendsto (fun N => (∫ x, (f (ofTuple x)) ^ 2 ∂shiftedFiniteLaw 1 N) -
      (∫ x, f (ofTuple x) ∂shiftedFiniteLaw 1 N) ^ 2) atTop
        (𝓝 ((∫ ξ, f ξ ^ 2 ∂palmLaw) - (∫ ξ, f ξ ∂palmLaw) ^ 2)) := by
  have h1 := palmLocalRealIntegral_tendsto hB hb hf hloc hC d hbound
  have h2 := palmLocalRealIntegral_tendsto hB hb (f := fun ξ => f ξ ^ 2) (hf.pow_const _)
    (fun ξ η he => by rw [hloc ξ η he]) (C := C ^ 2) (sq_nonneg C) (d * 2) (by
      intro ξ
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hbound ξ) 2
      simpa only [sq_abs, mul_pow, pow_mul, abs_of_nonneg (sq_nonneg (f ξ))] using hh)
  exact h2.sub (h1.pow 2)

/-! ## Contraction estimates and high-orbital projection -/

private theorem memLp_area_phi (k : ℕ) : MemLp (phi k) 2 (volume : Measure ℂ) := by
  have h : Continuous (phi k) := by unfold phi; fun_prop
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simpa only [norm_mul, Complex.norm_conj, pow_two] using
    (Ginibre.Finite.Gaudin.integrable_phi_mul_conj k k).norm

private theorem prod_left_memLp_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {F : α × β → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) : ∀ᵐ y ∂ν, MemLp (fun z => F (z,y)) 2 μ := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_right,
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- Normalized contraction on the first area coordinate of a wave. -/
def palmAreaContraction {n : ℕ} (a : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ)
    (y : Fin n → ℂ) : ℂ :=
  (Real.sqrt (n + 1 : ℝ) : ℂ) * ∫ z : ℂ, F (Fin.cons z y) * conj (phi a z)

/-- The integrated support-window bound for any finite sum of high contractions
of the centered finite Palm ground wave. The right side is the full labelled
deletion expectation from (4.8). -/
theorem palmGround_high_contractions_integral_le {n : ℕ} {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {f : Conf → ℝ}
    (hfull : AEMeasurable (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) volume)
    (hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume) (c : ℝ)
    (hlocal : ∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove)))
    (hdel : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)))
    (F : (Fin (n + 1) → ℂ) → ℂ)
    (hF : F = fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x)
    (hF₂ : MemLp F 2 (volume : Measure (Fin (n + 1) → ℂ))) (S : Finset ℕ) :
    (∫ y : Fin n → ℂ, ∑ a ∈ S, ‖palmAreaContraction (n + 1 + 1 + a) F y‖ ^ 2) ≤
      palmOrbitalTailMass B (n + 1) *
        ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1) := by
  let μ : Measure (ℂ × (Fin n → ℂ)) := (volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))
  let wave := palmGroundArea (n + 1)
  let R : ℂ × (Fin n → ℂ) → ℂ := fun p => F (Fin.cons p.1 p.2)
  let D : ℂ × (Fin n → ℂ) → ℂ := fun p =>
    ((f (ofTuple (Fin.cons p.1 p.2)) - f (ofTuple p.2) : ℝ) : ℂ) * wave (Fin.cons p.1 p.2)
  let W : (Fin (n + 1) → ℂ) → ℝ := fun x =>
    ‖wave x‖ ^ 2 * palmWindowDeletionSlot B f 0 x
  let I : (Fin n → ℂ) → ℝ := fun y => ∫ z : ℂ, ‖D (z,y)‖ ^ 2
  let Q : (Fin n → ℂ) → ℝ := fun y => ∑ a ∈ S, ‖palmAreaContraction (n + 1 + 1 + a) F y‖ ^ 2
  let T := palmOrbitalTailMass B (n + 1)
  let e := palmSplit (0 : Fin (n + 1))
  have mp : MeasurePreserving e.symm μ (volume : Measure (Fin (n + 1) → ℂ)) :=
    (palmSplit_measurePreserving (0 : Fin (n + 1))).symm e
  have hR : MemLp R 2 μ := by
    have he : R = F ∘ e.symm := funext fun ⟨z,y⟩ => by simp [R, e, palmSplit_zero_symm_apply]
    rw [he]
    exact hF₂.comp_measurePreserving mp
  have hnorm (p : ℂ × (Fin n → ℂ)) : ‖D p‖ ^ 2 = W (e.symm p) := by
    obtain ⟨z,y⟩ := p
    have hrem : (Fin.cons z y) ∘ (0 : Fin (n + 1)).succAbove = y := by
      funext i
      simp
    have he : e.symm (z,y) = Fin.cons z y := palmSplit_zero_symm_apply z y
    rw [he]
    simp only [D, W, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      palmWindowDeletionSlot, hrem]
    by_cases hz : Fin.cons (α := fun _ : Fin (n + 1) => ℂ) z y 0 ∈ B
    · rw [ite_eq_left hz, mul_comm]
    · have hh := hlocal (Fin.cons z y) 0 hz
      rw [hrem] at hh
      rw [ite_eq_right hz, hh, sub_self, zero_pow (by decide), zero_mul, mul_zero]
  have hW : Integrable W (volume : Measure (Fin (n + 1) → ℂ)) := by
    have hw := deletionSlot_integrable hB hfull hsmall hdel 0
    rw [shiftedFiniteLaw_eq_palmGroundArea,
      integrable_withDensity_iff_integrable_smul'
        (show Measurable (fun x => ENNReal.ofReal (‖wave x‖ ^ 2)) from
          ((continuous_palmGroundArea _).norm.pow 2).measurable.ennreal_ofReal) (by simp)] at hw
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using hw
  have hDsq : Integrable (fun p => ‖D p‖ ^ 2) μ := by
    simp_rw [hnorm]
    exact (mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hW
  have hD : MemLp D 2 μ := by
    have hc : Measurable (fun p : ℂ × (Fin n → ℂ) => Fin.cons (α := fun _ : Fin (n + 1) => ℂ) p.1 p.2) := by
      convert e.symm.measurable using 1
      exact funext fun ⟨z,y⟩ => (palmSplit_zero_symm_apply z y).symm
    have hfcons : AEMeasurable (fun p : ℂ × (Fin n → ℂ) => f (ofTuple (Fin.cons p.1 p.2))) μ := by
      convert hfull.comp_quasiMeasurePreserving mp.quasiMeasurePreserving using 1
      exact funext fun ⟨z,y⟩ => by simp [e, Function.comp_apply, palmSplit_zero_symm_apply]
    have hfdel : AEMeasurable (fun p : ℂ × (Fin n → ℂ) => f (ofTuple p.2)) μ :=
      hsmall.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
    have hDmeas : AEMeasurable D μ :=
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (hfcons.sub hfdel)).mul
        ((continuous_palmGroundArea _).measurable.comp hc).aemeasurable
    exact (memLp_two_iff_integrable_sq_norm hDmeas.aestronglyMeasurable).mpr hDsq
  have hI : Integrable I (volume : Measure (Fin n → ℂ)) := hDsq.integral_prod_right
  have hIeq : (∫ y, I y) = ∫ x, palmWindowDeletionSlot B f 0 x ∂shiftedFiniteLaw 1 (n + 1) := by
    rw [integral_shiftedFiniteLaw_eq_groundArea]
    change (∫ y, I y) = ∫ x, W x
    rw [← mp.integral_comp' W]
    simp_rw [← hnorm]
    exact (integral_prod_symm _ hDsq).symm
  have hQmeas : AEStronglyMeasurable Q (volume : Measure (Fin n → ℂ)) := by
    unfold Q
    rw [← Finset.sum_fn]
    refine Finset.aestronglyMeasurable_sum _ fun a _ => ?_
    unfold palmAreaContraction
    have hphi := ((memLp_area_phi (n + 1 + 1 + a)).aestronglyMeasurable.comp_fst
      (ν := (volume : Measure (Fin n → ℂ)))).star
    have hi := (hR.aestronglyMeasurable.mul hphi).prod_swap.integral_prod_right'
    exact (hi.const_mul _).norm.pow 2
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQbound : Q ≤ᵐ[(volume : Measure (Fin n → ℂ))] fun y => (n + 1 : ℝ) * T * I y := by
    filter_upwards [prod_left_memLp_ae hR, prod_left_memLp_ae hD] with y hy hyD
    let g : ℂ → ℂ := fun z => ((f (ofTuple (Fin.cons z y)) - c : ℝ) : ℂ)
    let cy : ℂ := ((f (ofTuple y) - c : ℝ) : ℂ)
    have heD (z : ℂ) : (g z - cy) * wave (Fin.cons z y) = D (z,y) := by
      simp only [g, cy, D, Complex.ofReal_sub]
      ring
    have heC (z : ℂ) : cy * wave (Fin.cons z y) = R (z,y) - D (z,y) := by
      rw [show R (z,y) = g z * wave (Fin.cons z y) by simp only [R, hF, g, wave], ← heD]
      ring
    have hC : MemLp (fun z => cy * wave (Fin.cons z y)) 2 (volume : Measure ℂ) := by
      simp_rw [heC]
      exact hy.sub hyD
    have hloc (z : ℂ) (hz : z ∉ B) : g z = cy := by
      have hh := hlocal (Fin.cons z y) 0 (by simpa using hz)
      have hrem : (Fin.cons z y) ∘ (0 : Fin (n + 1)).succAbove = y := by
        funext i
        simp
      rw [hrem] at hh
      simp [g, cy, hh]
    have hDF : MemLp (fun z => (g z - cy) * wave (Fin.cons z y)) 2 (volume : Measure ℂ) := by
      simp_rw [heD]
      exact hyD
    have hconst := palmGroundContract_high_sq_le hB hb y g cy hloc hDF hC S
    have hsetI : (∫ z in B, ‖(g z - cy) * wave (Fin.cons z y)‖ ^ 2) = I y := by
      unfold I
      simp_rw [heD]
      rw [← integral_indicator hB]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ B
        · simp [hz]
        · rw [Set.indicator_of_notMem hz]
          dsimp only
          rw [← heD, hloc z hz, sub_self, zero_mul, norm_zero, zero_pow (by decide)]
    rw [hsetI] at hconst
    change Q y ≤ (n + 1 : ℝ) * T * I y
    unfold Q palmAreaContraction
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (n + 1 : ℝ)), ← Finset.mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hF, g, wave, T] using hconst
  have hmajor : Integrable (fun y => (n + 1 : ℝ) * T * I y) := hI.const_mul _
  have hQ : Integrable Q := hmajor.mono' hQmeas (hQbound.mono fun y hy => by
    simpa only [Real.norm_of_nonneg (hQ0 y)] using hy)
  calc
    _ ≤ ∫ y, (n + 1 : ℝ) * T * I y := integral_mono_ae hQ hmajor hQbound
    _ = _ := by
      rw [integral_const_mul, hIeq, palmWindowDeletionSquare_integral hB hfull hsmall hdel]
      unfold T
      ring


private theorem palmSlotPerm_eq_cycleRange {n : ℕ} (i : Fin (n + 1)) :
    palmSlotPerm i = i.cycleRange := by
  apply Equiv.ext
  intro j
  refine (i.forall_iff_succAbove (P := fun j => palmSlotPerm i j = i.cycleRange j)).mpr
    ⟨?_, ?_⟩ j
  · simp [palmSlotPerm]
  · intro j
    simp only [palmSlotPerm, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
    by_cases h : j.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, ← Fin.val_inj, Fin.coe_cycleRange_of_lt h]
      rfl
    · have hi : i < j.succ := lt_of_le_of_lt (le_of_not_gt h) (Fin.castSucc_lt_succ : j.castSucc < j.succ)
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.cycleRange_of_gt hi]

private theorem groundArea_insertNth {n : ℕ} (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    palmGroundArea (n + 1) (i.insertNth z y) =
      (-1 : ℂ) ^ i.val * palmGroundArea (n + 1) (Fin.cons z y) := by
  rw [palmInsert_eq_cons_comp]
  have hmat : orbitalMatrix 1 (n + 1) (Fin.cons z y ∘ palmSlotPerm i) =
      (orbitalMatrix 1 (n + 1) (Fin.cons z y)).submatrix (palmSlotPerm i) id := by
    ext j k
    rfl
  unfold palmGroundArea
  rw [hmat, Matrix.det_permute, palmSlotPerm_eq_cycleRange, Fin.sign_cycleRange]
  push_cast
  ring

/-- The centred area ground wave is alternating under row insertion. -/
theorem palmGroundTest_insertNth {n : ℕ} (f : Conf → ℝ) (c : ℝ)
    (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    ((f (ofTuple (i.insertNth z y)) - c : ℝ) : ℂ) * palmGroundArea (n + 1) (i.insertNth z y) =
      (-1 : ℂ) ^ i.val *
        (((f (ofTuple (Fin.cons z y)) - c : ℝ) : ℂ) * palmGroundArea (n + 1) (Fin.cons z y)) := by
  rw [groundArea_insertNth, show ofTuple (i.insertNth z y) = ofTuple (Fin.cons z y) from by
    rw [palmInsert_eq_cons_comp, ofTuple_comp_perm]]
  ring

/-- Slater area wavefunction normalized by the square root of its factorial. -/
def palmNormalizedSlater {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℂ) : ℂ :=
  (palmSlaterMatrix k x).det / (Real.sqrt (n.factorial : ℝ) : ℂ)

private theorem continuous_palmSlater {n : ℕ} (k : Fin n → ℕ) :
    Continuous (fun x : Fin n → ℂ => (palmSlaterMatrix k x).det) := by
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  have h : Continuous (phi (k j)) := by unfold phi; fun_prop
  exact h.comp (continuous_apply i)

private theorem memLp_palmSlater {n : ℕ} (k : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℂ => (palmSlaterMatrix k x).det) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_palmSlater k).aestronglyMeasurable]
  simpa only [norm_mul, Complex.norm_conj, pow_two] using (integrable_palmSlaterMatrix_pair k k).norm

private theorem memLp_palmNormalizedSlater {n : ℕ} (k : Fin n → ℕ) :
    MemLp (palmNormalizedSlater k) 2 volume := by
  unfold palmNormalizedSlater
  simp only [div_eq_mul_inv]
  exact (memLp_palmSlater k).mul_const _

/-- A normalized Slater wave as an area L² vector. -/
def palmNormalizedSlaterLp {n : ℕ} (k : Fin n → ℕ) : Lp ℂ 2 (volume : Measure (Fin n → ℂ)) :=
  (memLp_palmNormalizedSlater k).toLp (palmNormalizedSlater k)

private theorem sq_norm_palmNormalized_integral {n : ℕ} (k : Fin n → ℕ)
    (hk : Function.Injective k) :
    (∫ x : Fin n → ℂ, ‖palmNormalizedSlater k x‖ ^ 2) = 1 := by
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold palmNormalizedSlater
  simp_rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hn.le]
  rw [integral_div, palmSlaterMatrix_square_mass k hk, div_self hn.ne']

private theorem integral_palmNormalized_pair {n : ℕ} (k l : Fin n → ℕ)
    (hkl : Set.range k ≠ Set.range l) :
    (∫ x : Fin n → ℂ, palmNormalizedSlater k x * conj (palmNormalizedSlater l x)) = 0 := by
  have he (x : Fin n → ℂ) : palmNormalizedSlater k x * conj (palmNormalizedSlater l x) =
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * conj ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹)) *
        ((palmSlaterMatrix k x).det * conj ((palmSlaterMatrix l x).det)) := by
    simp only [palmNormalizedSlater, div_eq_mul_inv, map_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_palmSlaterMatrix_pair_eq_zero k l hkl, mul_zero]

private theorem inner_palmNormalizedSlater {n : ℕ} (k l : Fin n → ℕ) :
    inner ℂ (palmNormalizedSlaterLp k) (palmNormalizedSlaterLp l) =
      ∫ x : Fin n → ℂ, palmNormalizedSlater l x * conj (palmNormalizedSlater k x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_palmNormalizedSlater k),
    MemLp.coeFn_toLp (memLp_palmNormalizedSlater l)] with x hk hl
  change inner ℂ ((palmNormalizedSlaterLp k) x) ((palmNormalizedSlaterLp l) x) = _
  rw [show (palmNormalizedSlaterLp k) x = _ from hk,
    show (palmNormalizedSlaterLp l) x = _ from hl]
  rfl

/-- Increasing occupied lists give an orthonormal family of Slater waves. -/
theorem palmNormalizedSlater_orthonormal (n : ℕ) :
    Orthonormal ℂ (fun k : Fin n ↪o ℕ => palmNormalizedSlaterLp k) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_palmNormalizedSlater]
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl]
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal, sq_norm_palmNormalized_integral k k.injective, Complex.ofReal_one]
  · rw [ite_eq_right h]
    apply integral_palmNormalized_pair
    intro hr
    exact h ((OrderEmbedding.range_inj_of_wellFoundedLT.mp hr).symm)


private theorem memLp_conj_wave {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : MemLp g 2 μ) : MemLp (fun x => conj (g x)) 2 μ :=
  hg.congr_norm hg.aestronglyMeasurable.star (ae_of_all _ fun x => (Complex.norm_conj (g x)).symm)

private theorem memLp_mul_separated {f : ℂ → ℂ} {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) (hg : MemLp g 2 (volume : Measure (Fin n → ℂ))) :
    MemLp (fun p : ℂ × (Fin n → ℂ) => f p.1 * g p.2) 2 (volume.prod volume) := by
  have h : AEStronglyMeasurable (fun p : ℂ × (Fin n → ℂ) => f p.1 * g p.2)
      (volume.prod volume) := hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm h]
  simp only [norm_mul, mul_pow]
  exact hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq

/-- Pairing an alternating wave with a normalized Slater vector equals
pairing its normalized contraction with the wave omitting the selected
orbital, up to the cofactor sign. -/
theorem palmSlater_pairing_eq_contraction {n : ℕ} (k : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) (F : (Fin (n + 1) → ℂ) → ℂ) (hF : MemLp F 2 volume)
    (hAlt : ∀ i : Fin (n + 1), ∀ z : ℂ, ∀ y : Fin n → ℂ,
      F (i.insertNth z y) = (-1 : ℂ) ^ i.val * F (Fin.cons z y)) :
    (∫ x : Fin (n + 1) → ℂ, F x * conj (palmNormalizedSlater k x)) =
      (-1 : ℂ) ^ j.val *
        ∫ y : Fin n → ℂ, palmAreaContraction (k j) F y * conj (palmNormalizedSlater (k ∘ j.succAbove) y) := by
  let d : (Fin n → ℂ) → ℂ := fun y => (palmSlaterMatrix (k ∘ j.succAbove) y).det
  let U : ℂ × (Fin n → ℂ) → ℂ := fun p => F (Fin.cons p.1 p.2) * conj (phi (k j) p.1 * d p.2)
  let h : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ := fun i x =>
    (-1 : ℂ) ^ (i.val + j.val) * phi (k j) (x i) * d (x ∘ i.succAbove)
  have hh (i : Fin (n + 1)) : MemLp (h i) 2 (volume : Measure (Fin (n + 1) → ℂ)) := by
    have ht : MemLp (fun p : ℂ × (Fin n → ℂ) =>
        (-1 : ℂ) ^ (i.val + j.val) * (phi (k j) p.1 * d p.2)) 2 (volume.prod volume) :=
      (memLp_mul_separated (memLp_area_phi _) (memLp_palmSlater _)).const_mul _
    have hp := ht.comp_measurePreserving (palmSplit_measurePreserving i)
    convert hp using 1
    funext x
    change _ * _ * _ = _ * (_ * _)
    exact mul_assoc _ _ _
  have hU : Integrable U (volume.prod volume) := by
    have hf : MemLp (fun p : ℂ × (Fin n → ℂ) => F (Fin.cons p.1 p.2)) 2 (volume.prod volume) := by
      have hμ := (palmSplit_measurePreserving (0 : Fin (n + 1))).symm (palmSplit 0)
      convert hF.comp_measurePreserving hμ using 1
      exact funext fun ⟨z,y⟩ => (palmSplit_zero_symm_apply z y ▸ rfl)
    exact hf.integrable_mul (memLp_conj_wave
      (memLp_mul_separated (memLp_area_phi _) (memLp_palmSlater _)))
  have hdet (x : Fin (n + 1) → ℂ) : (palmSlaterMatrix k x).det = ∑ i, h i x := by
    rw [Matrix.det_succ_column _ j]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : (palmSlaterMatrix k x).submatrix i.succAbove j.succAbove =
        palmSlaterMatrix (k ∘ j.succAbove) (x ∘ i.succAbove) := by
      ext l m
      rfl
    rw [hm]
    rfl
  have hterm (i : Fin (n + 1)) :
      (∫ x : Fin (n + 1) → ℂ, F x * conj (h i x)) =
        (-1 : ℂ) ^ j.val * ∫ p, U p ∂((volume : Measure ℂ).prod volume) := by
    rw [← ((palmSplit_measurePreserving i).symm (palmSplit i)).integral_comp']
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ⟨z,y⟩ => by
      have hd : (i.insertNth z y) ∘ i.succAbove = y := by funext l; simp
      simp only [palmSplit_symm_apply, h, Fin.insertNth_apply_same, hd, hAlt, U, map_mul, map_pow,
        map_neg, map_one, pow_add]
      calc
        _ = (((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val) * (-1 : ℂ) ^ j.val) *
          (F (Fin.cons z y) * ((starRingEnd ℂ) (phi (k j) z) * (starRingEnd ℂ) (d y))) := by ring
        _ = _ := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  have hraw : (∫ x : Fin (n + 1) → ℂ, F x * conj ((palmSlaterMatrix k x).det)) =
      (n + 1 : ℂ) * ((-1 : ℂ) ^ j.val * ∫ p, U p ∂((volume : Measure ℂ).prod volume)) := by
    simp_rw [hdet, map_sum, Finset.mul_sum]
    have hInt (i : Fin (n + 1)) : Integrable (fun x => F x * conj (h i x)) :=
      hF.integrable_mul (memLp_conj_wave (hh i))
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    simp_rw [hterm]
    simp [nsmul_eq_mul]
  have hUeq : (∫ p, U p ∂((volume : Measure ℂ).prod volume)) =
      ∫ y : Fin n → ℂ, (∫ z : ℂ, F (Fin.cons z y) * conj (phi (k j) z)) * conj (d y) := by
    rw [integral_prod_symm _ hU]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      unfold U
      simp only [map_mul, ← mul_assoc, integral_mul_const]
  let s := Real.sqrt (n + 1 : ℝ)
  let v := Real.sqrt (n.factorial : ℝ)
  let w := Real.sqrt ((n + 1).factorial : ℝ)
  have hws : w = s * v := by
    dsimp [w, s, v]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsv : (s : ℂ) ^ 2 = (n + 1 : ℂ) := by
    rw [← Complex.ofReal_pow, show s ^ 2 = (n + 1 : ℝ) from Real.sq_sqrt (by positivity)]
    norm_cast
  have hv : 0 < v := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hL (x : Fin (n + 1) → ℂ) :
      F x * conj (palmNormalizedSlater k x) =
        ((w : ℂ)⁻¹) * (F x * conj ((palmSlaterMatrix k x).det)) := by
    simp only [palmNormalizedSlater, div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal, w]
    ring
  have hR (y : Fin n → ℂ) :
      palmAreaContraction (k j) F y * conj (palmNormalizedSlater (k ∘ j.succAbove) y) =
        ((s : ℂ) * (v : ℂ)⁻¹) *
          ((∫ z : ℂ, F (Fin.cons z y) * conj (phi (k j) z)) * conj (d y)) := by
    simp only [palmAreaContraction, palmNormalizedSlater, div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal,
      s, v, d]
    ring
  simp_rw [hL, hR, integral_const_mul, hraw, ← hUeq]
  rw [hws, Complex.ofReal_mul, ← hsv]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hv.ne']


private theorem area_phi_sq_integral (a : ℕ) : (∫ z : ℂ, ‖phi a z‖ ^ 2) = 1 := by
  have h := Ginibre.Finite.Gaudin.phi_orthonormal a a
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  simp only [integral_complex_ofReal, ite_true] at h
  exact_mod_cast h

/-- Normalized first-coordinate contractions are square-integrable on the
remaining coordinates. -/
theorem palmAreaContraction_memLp {n : ℕ} (a : ℕ) {F : (Fin (n + 1) → ℂ) → ℂ}
    (hF : MemLp F 2 volume) :
    MemLp (palmAreaContraction a F) 2 (volume : Measure (Fin n → ℂ)) := by
  let R : ℂ × (Fin n → ℂ) → ℂ := fun p => F (Fin.cons p.1 p.2)
  have hR : MemLp R 2 (volume.prod volume) := by
    have mp := (palmSplit_measurePreserving (0 : Fin (n + 1))).symm (palmSplit 0)
    convert hF.comp_measurePreserving mp using 1
    funext ⟨z,y⟩
    simp [R, Function.comp_apply, palmSplit_zero_symm_apply]
  have hφ := ((memLp_area_phi a).aestronglyMeasurable.comp_fst
    (ν := (volume : Measure (Fin n → ℂ)))).star
  have hm : AEStronglyMeasurable (palmAreaContraction a F) (volume : Measure (Fin n → ℂ)) :=
    (hR.aestronglyMeasurable.mul hφ).prod_swap.integral_prod_right'.const_mul _
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hI := ((memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR).integral_prod_right
  refine (hI.const_mul (n + 1 : ℝ)).mono' (hm.norm.pow 2) ?_
  filter_upwards [prod_left_memLp_ae hR] with y hy
  have hc := palmWindowCoefficient_sq_le hy (memLp_area_phi a)
  rw [area_phi_sq_integral, one_mul] at hc
  change ‖‖palmAreaContraction a F y‖ ^ 2‖ ≤ (n + 1 : ℝ) * ∫ z : ℂ, ‖R (z,y)‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold palmAreaContraction
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

private theorem norm_sq_areaLp {n : ℕ} (v : Lp ℂ 2 (volume : Measure (Fin n → ℂ))) :
    ‖v‖ ^ 2 = ∫ x : Fin n → ℂ, ‖v x‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have he (x : Fin n → ℂ) : inner ℂ (v x) (v x) = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [he, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

private theorem inner_slaterLp_eq_integral {n : ℕ} (k : Fin n → ℕ)
    (v : Lp ℂ 2 (volume : Measure (Fin n → ℂ))) :
    inner ℂ (palmNormalizedSlaterLp k) v =
      ∫ x : Fin n → ℂ, v x * conj (palmNormalizedSlater k x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_palmNormalizedSlater k)] with x hx
  change inner ℂ (palmNormalizedSlaterLp k x) (v x) = _
  rw [show palmNormalizedSlaterLp k x = _ from hx]
  rfl

private theorem inner_slaterLp_toLp_eq_integral {n : ℕ} (k : Fin n → ℕ)
    {F : (Fin n → ℂ) → ℂ} (hF : MemLp F 2 volume) :
    inner ℂ (palmNormalizedSlaterLp k) (hF.toLp F) =
      ∫ x : Fin n → ℂ, F x * conj (palmNormalizedSlater k x) := by
  rw [inner_slaterLp_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hF] with x hx
  rw [hx]

open private range_deleteOrbital palmParseval_sq from Ginibre.Fluct.PalmGapEstimates

private abbrev HighSlaterIndex (n : ℕ) := {k : Fin (n + 1) ↪o ℕ // ∃ j, n + 1 < k j}

private theorem palmHighSlater_span_eq (n : ℕ) :
    palmAreaHighSpace (n + 1) = (Submodule.span ℂ
      (Set.range fun k : HighSlaterIndex n => palmNormalizedSlaterLp (k.val : Fin (n + 1) → ℕ))).topologicalClosure := by
  unfold palmAreaHighSpace
  congr 1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨k, hk, hu⟩
    let v := palmNormalizedSlaterLp k
    have hv : v ∈ Submodule.span ℂ
        (Set.range fun l : HighSlaterIndex n => palmNormalizedSlaterLp (l.val : Fin (n + 1) → ℕ)) :=
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    let r := (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have he : u = r • v := by
      apply Lp.ext
      filter_upwards [hu, Lp.coeFn_smul r v, MemLp.coeFn_toLp (memLp_palmNormalizedSlater k)]
        with x hux hs hx
      change u x = (r • v) x
      rw [hux, hs]
      change _ = r * (palmNormalizedSlaterLp k) x
      rw [show palmNormalizedSlaterLp k x = _ from hx]
      unfold palmNormalizedSlater
      change _ = r * ((palmSlaterMatrix k x).det / r)
      field_simp
    rw [he]
    exact Submodule.smul_mem _ _ hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    let u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)) := (memLp_palmSlater k).toLp _
    have hu := MemLp.coeFn_toLp (memLp_palmSlater k)
    have hm : u ∈ Submodule.span ℂ {u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)) |
        ∃ k : Fin (n + 1) ↪o ℕ, (∃ i, n + 1 < k i) ∧
          (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume] (fun x => (palmSlaterMatrix k x).det)} :=
      Submodule.subset_span ⟨k, hk, hu⟩
    let r := (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹
    have he : palmNormalizedSlaterLp k = r • u := by
      apply Lp.ext
      filter_upwards [hu, Lp.coeFn_smul r u, MemLp.coeFn_toLp (memLp_palmNormalizedSlater k)]
        with x hux hs hx
      rw [show palmNormalizedSlaterLp k x = _ from hx, hs]
      change _ = r * u x
      rw [show u x = _ from hux]
      unfold palmNormalizedSlater r
      ring
    change palmNormalizedSlaterLp k ∈ _
    rw [he]
    exact Submodule.smul_mem _ _ hm

private theorem palmProjection_sq_le_of_finite_bounds {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : Submodule ℂ E) [CompleteSpace W]
    (v : ι → E) (hW : W = (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (hv : Orthonormal ℂ v) (u : E) {C : ℝ}
    (hC : ∀ S : Finset ι, (∑ i ∈ S, ‖inner ℂ (v i) u‖ ^ 2) ≤ C) :
    ‖W.starProjection u‖ ^ 2 ≤ C := by
  classical
  have hw_mem (i : ι) : v i ∈ W := by
    rw [hW]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)
  let w : ι → W := fun i => ⟨v i, hw_mem i⟩
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hv
  have htotal : ⊤ ≤ (Submodule.span ℂ (Set.range w)).topologicalClosure := by
    intro p _
    have he : Topology.IsEmbedding ((↑) : W → E) := Topology.IsEmbedding.subtypeVal
    have hr : Set.range v = Subtype.val '' Set.range w := by
      ext p
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨w a, ⟨a, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
    change p ∈ closure (Submodule.span ℂ (Set.range w) : Set W)
    rw [he.closure_eq_preimage_closure_image]
    change (p : E) ∈ closure (W.subtype '' (Submodule.span ℂ (Set.range w) : Set W))
    rw [← Submodule.map_coe, Submodule.map_span]
    change (p : E) ∈ closure (Submodule.span ℂ (Subtype.val '' Set.range w) : Set E)
    rw [← hr]
    exact (congrArg (fun K : Submodule ℂ E => (p : E) ∈ K) hW).mp p.property
  let b := HilbertBasis.mk hw htotal
  have hb : ⇑b = w := HilbertBasis.coe_mk hw htotal
  let p := W.orthogonalProjectionOnto u
  change ‖p‖ ^ 2 ≤ C
  rw [← palmParseval_sq b p]
  apply Real.tsum_le_of_sum_le (fun i => sq_nonneg _)
  intro S
  simp_rw [hb]
  refine le_trans ?_ (hC S)
  apply Finset.sum_le_sum
  intro i _
  change ‖inner ℂ (v i) (W.starProjection u)‖ ^ 2 ≤ ‖inner ℂ (v i) u‖ ^ 2
  rw [show inner ℂ (v i) (W.starProjection u) = inner ℂ (v i) u from
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w i) u]



/-- The high-orbital projection estimate for tests measurable a.e. in the two
labelled carriers used for insertion and deletion. -/
theorem palmHighOccupationEstimate_of_tuple_aeMeasurable {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {f : Conf → ℝ}
    (hfull : AEMeasurable (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) volume)
    (hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume) (c : ℝ)
    (hlocal : ∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove)))
    (hdel : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)))
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x)) :
    ‖(palmAreaHighSpace (n + 1)).starProjection u‖ ^ 2 ≤
      palmOrbitalTailMass B (n + 1) *
        ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1) := by
  classical
  let F : (Fin (n + 1) → ℂ) → ℂ := fun x =>
    ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x
  have hF : MemLp F 2 (volume : Measure (Fin (n + 1) → ℂ)) := (Lp.memLp u).ae_eq hu
  let j (k : HighSlaterIndex n) : Fin (n + 1) := k.property.choose
  let a (k : HighSlaterIndex n) : ℕ := k.val (j k) - (n + 1 + 1)
  let r (k : HighSlaterIndex n) : Fin n ↪o ℕ := (j k).succAboveOrderEmb.trans k.val
  have ha (k : HighSlaterIndex n) : k.val (j k) = n + 1 + 1 + a k := by
    have he := k.property.choose_spec
    change n + 1 < k.val (j k) at he
    dsimp [a]
    omega
  have hrange (k : HighSlaterIndex n) :
      Set.range (r k : Fin n → ℕ) = Set.range (k.val : Fin (n + 1) → ℕ) \ {k.val (j k)} :=
    range_deleteOrbital _ k.val.injective (j k)
  let D (m : ℕ) : Lp ℂ 2 (volume : Measure (Fin n → ℂ)) :=
    (palmAreaContraction_memLp (n + 1 + 1 + m) hF).toLp (palmAreaContraction (n + 1 + 1 + m) F)
  have hin (k : HighSlaterIndex n) :
      inner ℂ (palmNormalizedSlaterLp k.val) u =
        (-1 : ℂ) ^ (j k).val * inner ℂ (palmNormalizedSlaterLp (r k)) (D (a k)) := by
    rw [inner_slaterLp_eq_integral]
    have he : (∫ x, u x * conj (palmNormalizedSlater k.val x)) =
        ∫ x, F x * conj (palmNormalizedSlater k.val x) :=
      integral_congr_ae (hu.mono fun x hx => by dsimp only; rw [hx])
    rw [he, palmSlater_pairing_eq_contraction k.val (j k) F hF (palmGroundTest_insertNth f c)]
    rw [ha k]
    unfold D
    rw [inner_slaterLp_toLp_eq_integral]
    rfl
  refine palmProjection_sq_le_of_finite_bounds (palmAreaHighSpace (n + 1))
    (fun k : HighSlaterIndex n => palmNormalizedSlaterLp k.val) (palmHighSlater_span_eq n) ?_ u ?_
  · have hv := palmNormalizedSlater_orthonormal (n + 1)
    rw [orthonormal_iff_ite] at hv ⊢
    intro k l
    rw [hv]
    by_cases he : k = l
    · subst l
      simp
    · have hval : k.val ≠ l.val := fun h => he (Subtype.ext h)
      rw [ite_eq_right hval, ite_eq_right he]
  · intro S
    let A := S.image a
    have hmap : ∀ k ∈ S, a k ∈ A := fun k hk => Finset.mem_image_of_mem a hk
    rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := A) hmap]
    calc
      _ ≤ ∑ m ∈ A, ‖D m‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro m _
        let T := S.filter (fun k => a k = m)
        change (∑ k ∈ T, ‖inner ℂ (palmNormalizedSlaterLp k.val) u‖ ^ 2) ≤ _
        have h_inj : Set.InjOn r (T : Set (HighSlaterIndex n)) := by
          intro k hk l hl hkl
          have haeq : a k = a l := ((Finset.mem_filter.mp hk).2).trans ((Finset.mem_filter.mp hl).2).symm
          have hak : k.val (j k) = l.val (j l) := by rw [ha k, ha l, haeq]
          have he := congrArg (fun g : Fin n ↪o ℕ => Set.range (g : Fin n → ℕ)) hkl
          rw [hrange k, hrange l, ← hak] at he
          apply Subtype.ext
          apply OrderEmbedding.range_inj_of_wellFoundedLT.mp
          ext b
          by_cases h : b = k.val (j k)
          · subst b
            exact iff_of_true ⟨j k, rfl⟩ ⟨j l, hak.symm⟩
          · have he' := congrArg (fun A : Set ℕ => b ∈ A) he
            simpa [h] using Iff.of_eq he'
        have hsum : (∑ k ∈ T, ‖inner ℂ (palmNormalizedSlaterLp k.val) u‖ ^ 2) =
            ∑ k ∈ T, ‖inner ℂ (palmNormalizedSlaterLp (r k)) (D m)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hin, (Finset.mem_filter.mp hk).2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [hsum]
        calc
          _ = ∑ l ∈ T.image r, ‖inner ℂ (palmNormalizedSlaterLp l) (D m)‖ ^ 2 := by
            rw [Finset.sum_image (fun _ hk _ hl he => h_inj hk hl he)]
          _ ≤ _ := (palmNormalizedSlater_orthonormal n).sum_inner_products_le (D m)
      _ = ∫ y : Fin n → ℂ, ∑ m ∈ A, ‖palmAreaContraction (n + 1 + 1 + m) F y‖ ^ 2 := by
        have hsq (m : ℕ) :
            Integrable (fun y : Fin n → ℂ => ‖palmAreaContraction (n + 1 + 1 + m) F y‖ ^ 2) :=
          (palmAreaContraction_memLp _ hF).norm.integrable_sq
        rw [integral_finsetSum _ (fun m _ => hsq m)]
        apply Finset.sum_congr rfl
        intro m _
        rw [norm_sq_areaLp]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp (palmAreaContraction_memLp (n + 1 + 1 + m) hF)]
          with y hy
        rw [show D m y = _ from hy]
      _ ≤ _ := palmGround_high_contractions_integral_le hB hb hfull hsmall c hlocal hdel F rfl hF A


/-! ## Measurability from the finite ground wave -/

open Ginibre.Finite.Gaudin (cphi cphi_pos)
open private det_area_eq_gaussian_mul from Ginibre.Fluct.PalmGapResidual

private theorem palmGroundArea_ne_zero_of_regular {N : ℕ} {x : Fin N → ℂ}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) : palmGroundArea N x ≠ 0 := by
  unfold palmGroundArea
  rw [det_area_eq_gaussian_mul]
  have hm : (Matrix.of fun i j : Fin N => (cphi (1 + j.val) : ℂ) * x i ^ (1 + j.val)) =
      Matrix.diagonal x * Matrix.vandermonde x *
        Matrix.diagonal (fun j : Fin N => (cphi (1 + j.val) : ℂ)) := by
    ext i j
    simp [Matrix.vandermonde, Matrix.mul_apply, Matrix.diagonal_apply, pow_add, mul_assoc, mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  exact div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h0 i) hv)
      (Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (cphi_pos _).ne')))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne')

/-- The area ground wave is nonzero almost everywhere in the labelled volume,
including at particle count zero. -/
theorem palmGroundArea_ae_ne_zero (N : ℕ) :
    ∀ᵐ x : Fin N → ℂ ∂volume, palmGroundArea N x ≠ 0 := by
  cases N with
  | zero =>
    exact ae_of_all _ fun x => palmGroundArea_ne_zero_of_regular
      (fun _ _ _ => by exact Subsingleton.elim _ _) (fun i => Fin.elim0 i)
  | succ n =>
    have h0 : ∀ᵐ x : Fin (n + 1) → ℂ ∂volume, ∀ i, x i ≠ 0 := by
      rw [ae_all_iff]
      intro i
      have hm := Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => (volume : Measure ℂ)) i
      have hh : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff]
      exact hm.ae hh
    have hinj : ∀ᵐ x : Fin (n + 1) → ℂ ∂volume, Function.Injective x := by
      have H : ∀ᵐ x : Fin (n + 1) → ℂ ∂volume, ∀ i j, i ≠ j → x i ≠ x j := by
        rw [ae_all_iff]
        intro i
        rw [ae_all_iff]
        intro j
        by_cases hij : i = j
        · simp [hij]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
          subst j
          have Hp : ∀ᵐ p : ℂ × (Fin n → ℂ) ∂((volume : Measure ℂ).prod volume), p.1 ≠ p.2 k := by
            have hs : MeasurableSet {p : ℂ × (Fin n → ℂ) | p.1 ≠ p.2 k} :=
              by
                let l : ℂ × (Fin n → ℂ) → ℂ := Prod.fst
                let r : ℂ × (Fin n → ℂ) → ℂ := (fun y : Fin n → ℂ => y k) ∘ Prod.snd
                change MeasurableSet {p | l p ≠ r p}
                exact (measurableSet_eq_fun (show Measurable l from measurable_fst)
                  (show Measurable r from (measurable_pi_apply k).comp measurable_snd)).compl
            have he : ∀ᵐ p : (Fin n → ℂ) × ℂ ∂((volume : Measure (Fin n → ℂ)).prod volume),
                p.2 ≠ p.1 k := by
              apply (Measure.ae_prod_iff_ae_ae _).mpr
              · exact ae_of_all _ fun y => by simp [ae_iff]
              · exact hs.preimage measurable_swap
            exact (Measure.measurePreserving_swap (μ := (volume : Measure ℂ))
              (ν := (volume : Measure (Fin n → ℂ)))).quasiMeasurePreserving.ae he
          exact ((palmSplit_measurePreserving i).quasiMeasurePreserving.ae Hp).mono
            (fun x hx _ => hx)
      filter_upwards [H] with x hx
      intro i j hij
      by_contra! h
      exact hx i j h hij
    filter_upwards [hinj, h0] with x hx hzero
    exact palmGroundArea_ne_zero_of_regular hx hzero


/-- The projected high-orbital mass bound of (4.8) on the exact GAP3
finite-law proposition. Measurability of the two tuple tests follows from
the L² representative, nonvanishing of the ground, and deletion locality. -/
theorem palmHighOccupationEstimate : PalmHighOccupationEstimate := by
  intro n B hB hb f c hlocal hdel u hu
  let F : (Fin (n + 1) → ℂ) → ℝ := fun x => f (ofTuple x)
  let fmeas : (Fin (n + 1) → ℂ) → ℝ := fun x => (u x / palmGroundArea (n + 1) x).re + c
  have hFm : AEMeasurable fmeas (volume : Measure (Fin (n + 1) → ℂ)) :=
    (Complex.continuous_re.measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable u).aemeasurable.div
        (continuous_palmGroundArea _).measurable.aemeasurable)).add aemeasurable_const
  have hfull : AEMeasurable F (volume : Measure (Fin (n + 1) → ℂ)) := by
    apply hFm.congr
    filter_upwards [hu, palmGroundArea_ae_ne_zero (n + 1)] with x hx hn
    change (u x / palmGroundArea (n + 1) x).re + c = F x
    rw [hx]
    change ((↑(F x - c) * palmGroundArea (n + 1) x) / palmGroundArea (n + 1) x).re + c = _
    rw [mul_div_cancel_right₀ _ hn, Complex.ofReal_re, sub_add_cancel]
  have hprod : AEMeasurable (fun p : ℂ × (Fin n → ℂ) => F (Fin.cons p.1 p.2))
      ((volume : Measure ℂ).prod volume) := by
    have hM := (palmSplit_measurePreserving (0 : Fin (n + 1))).symm (palmSplit 0)
    convert hfull.comp_quasiMeasurePreserving hM.quasiMeasurePreserving using 1
    exact funext fun ⟨z,y⟩ => by simp [Function.comp_apply, palmSplit_zero_symm_apply]
  have ha : ∀ᵐ z : ℂ ∂volume, AEMeasurable (fun y : Fin n → ℂ => F (Fin.cons z y)) volume :=
    hprod.aestronglyMeasurable.prodMk_left.mono fun _ h => h.aemeasurable
  have hBtop : (volume : Measure ℂ) Bᶜ = ⊤ := by
    rw [Set.compl_eq_univ_sdiff]
    exact measure_sdiff_eq_top (measure_univ_of_isAddLeftInvariant _) hb.measure_lt_top.ne
  have he : ∃ z : ℂ, z ∉ B ∧ AEMeasurable (fun y : Fin n → ℂ => F (Fin.cons z y)) volume := by
    by_contra! he
    have hfilt : ∀ᵐ z : ℂ ∂volume, z ∈ B := ha.mono fun z hz => by
      by_contra hn
      exact he z hn hz
    have hnull : (volume : Measure ℂ) Bᶜ = 0 := ae_iff.mp hfilt
    rw [hnull] at hBtop
    exact ENNReal.zero_ne_top hBtop
  obtain ⟨z, hz, hzmeas⟩ := he
  have hsmall : AEMeasurable (fun y : Fin n → ℂ => f (ofTuple y)) volume := by
    apply hzmeas.congr
    exact ae_of_all _ fun y => by
      have h := hlocal (Fin.cons z y) 0 (by simpa using hz)
      have hrem : Fin.cons z y ∘ (0 : Fin (n + 1)).succAbove = y := by funext i; simp
      rwa [hrem] at h
  exact palmHighOccupationEstimate_of_tuple_aeMeasurable hB hb hfull hsmall c hlocal hdel u hu


/-! ## Convergence on annuli -/

open Ginibre.Dyn.Force (statistic poleIntegrand)

/-- Fixed-annulus reciprocal test using strict cutoffs at both radii. -/
def palmLocalPoleAnnulus (r R : ℝ) : ℂ → ℂ := fun z => poleIntegrand R z - poleIntegrand r z

private theorem statistic_window_eq {g : ℂ → ℂ} {B : Set ℂ} (hB : MeasurableSet B)
    (hs : ∀ z ∉ B, g z = 0) (ξ : Conf) :
    statistic g ξ = ∫ z in B, g z ∂ξ.toMeasure := by
  unfold statistic
  rw [← integral_indicator hB]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz, hs z hz]

/-- Local pairing convergence for reciprocal poles in a fixed annulus.
The growing factor may be any measurable local function of polynomial
window-count growth. -/
theorem palmAnnulus_pairing_tendsto {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {f : Conf → ℂ} (hf : Measurable f)
    (hloc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → f ξ = f η)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ ξ, ‖f ξ‖ ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hRB : Metric.ball (0 : ℂ) R ⊆ B) :
    Tendsto (fun N => ∫ x, f (ofTuple x) * (∑ i : Fin N, palmLocalPoleAnnulus r R (x i))
      ∂shiftedFiniteLaw 1 N) atTop
      (𝓝 (∫ ξ, f ξ * statistic (palmLocalPoleAnnulus r R) ξ ∂palmLaw)) := by
  let g := palmLocalPoleAnnulus r R
  have hg : Measurable g :=
    (Ginibre.Dyn.Force.measurable_poleIntegrand R).sub (Ginibre.Dyn.Force.measurable_poleIntegrand r)
  have hs : ∀ z ∉ B, g z = 0 := by
    intro z hz
    have hR : z ∉ Metric.ball (0 : ℂ) R := fun hzR => hz (hRB hzR)
    have hr' : z ∉ Metric.ball (0 : ℂ) r := fun hz' => hR (Metric.ball_subset_ball hrR hz')
    simp [g, palmLocalPoleAnnulus, poleIntegrand, hR, hr']
  have hgB (z : ℂ) : ‖g z‖ ≤ r⁻¹ := by
    by_cases hR : z ∈ Metric.ball (0 : ℂ) R
    · by_cases hr' : z ∈ Metric.ball (0 : ℂ) r
      · simp [g, palmLocalPoleAnnulus, poleIntegrand, hR, hr', inv_nonneg.mpr hr.le]
      · have hzr : r ≤ ‖z‖ := by
          apply le_of_not_gt
          intro hh
          apply hr'
          simpa [Metric.mem_ball, dist_zero_right] using hh
        simp only [g, palmLocalPoleAnnulus, poleIntegrand, Set.indicator_of_mem hR,
          Set.indicator_of_notMem hr', sub_zero, norm_inv]
        exact inv_anti₀ hr hzr
    · have hr' : z ∉ Metric.ball (0 : ℂ) r := fun hz => hR (Metric.ball_subset_ball hrR hz)
      simp [g, palmLocalPoleAnnulus, poleIntegrand, hR, hr', inv_nonneg.mpr hr.le]
  let test (ξ : Conf) := f ξ * statistic g ξ
  have hmeas : Measurable test := hf.mul (Ginibre.Dyn.FiniteIBP.measurable_statistic hg)
  have ht : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → test ξ = test η := by
    intro ξ η he
    unfold test
    rw [hloc ξ η he, statistic_window_eq hB hs, statistic_window_eq hB hs, he]
  have htb (ξ : Conf) : ‖test ξ‖ ≤ (C * r⁻¹) * (1 + (ξ.toMeasure B).toReal) ^ (d + 1) := by
    have : IsFiniteMeasure (ξ.toMeasure.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact ξ.lt_top_of_bounded hb⟩
    have hh : ‖statistic g ξ‖ ≤ r⁻¹ * (ξ.toMeasure B).toReal := by
      rw [statistic_window_eq hB hs]
      have h := norm_integral_le_of_norm_le_const (μ := ξ.toMeasure.restrict B) (ae_of_all _ hgB)
      rw [measureReal_restrict_apply_univ] at h
      exact h
    have hC' := mul_nonneg hC (inv_nonneg.mpr hr.le)
    unfold test
    rw [norm_mul]
    calc
      _ ≤ (C * (1 + (ξ.toMeasure B).toReal) ^ d) * (r⁻¹ * (ξ.toMeasure B).toReal) :=
        mul_le_mul (hbound ξ) hh (norm_nonneg _) (by positivity)
      _ ≤ (C * r⁻¹) * (1 + (ξ.toMeasure B).toReal) ^ (d + 1) := by
        rw [pow_succ]
        have hu : (ξ.toMeasure B).toReal ≤ 1 + (ξ.toMeasure B).toReal := by linarith
        calc
          _ = ((C * r⁻¹) * (1 + (ξ.toMeasure B).toReal) ^ d) * (ξ.toMeasure B).toReal := by ring
          _ ≤ ((C * r⁻¹) * (1 + (ξ.toMeasure B).toReal) ^ d) *
              (1 + (ξ.toMeasure B).toReal) := mul_le_mul_of_nonneg_left hu (by positivity)
          _ = _ := by ring
  have htend := localTest_tendsto hB hb hmeas ht (mul_nonneg hC (inv_nonneg.mpr hr.le)) (d + 1) htb
  convert htend using 1
  funext N
  change _ = ∫ ξ, test ξ ∂(shiftedFiniteLaw 1 N).map ofTuple
  rw [integral_map (measurable_ofTuple N).aemeasurable hmeas.aestronglyMeasurable]
  simp only [test, Ginibre.Dyn.FiniteIBP.statistic_ofTuple, g]


/-! ## Product Gaussian reference -/

private theorem palmLIntegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℂ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℂ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → ℂ, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ z, f i z ∂μ i := by
  induction n with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    let e := palmSplit (0 : Fin (n + 1))
    have hp : MeasurePreserving e (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    rw [← (hp.symm e).lintegral_comp_emb e.symm.measurableEmbedding]
    have hfactors (p : ℂ × (Fin n → ℂ)) :
        (∏ i, f i (e.symm p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      obtain ⟨z,y⟩ := p
      rw [show e.symm (z,y) = Fin.cons z y from palmSplit_zero_symm_apply z y,
        Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hfactors]
    have hM : Measurable (fun y : Fin n → ℂ => ∏ i : Fin n, f i.succ (y i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable hM.aemeasurable, ih, Fin.prod_univ_succ]
    exact fun i => hf i.succ

private theorem palmGaussianArea_isFinite : IsFiniteMeasure palmGaussianArea := by
  constructor
  unfold palmGaussianArea
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
    refine (Ginibre.Finite.Gaudin.integrable_Fm 0 0).norm.congr (ae_of_all _ fun z => ?_)
    simp only [Ginibre.Finite.Gaudin.Fm, pow_zero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact hi.lintegral_lt_top

/-- The finite Gaussian reference used in (4.7) is exactly the product of
the one-coordinate measures used for the Gaussian ladder. -/
theorem palmGaussianReference_eq_pi (N : ℕ) :
    palmGaussianReference N = Measure.pi (fun _ : Fin N => palmGaussianArea) := by
  have : IsFiniteMeasure palmGaussianArea := palmGaussianArea_isFinite
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  unfold palmGaussianReference
  rw [withDensity_apply _ hmeas]
  change (∫⁻ x : Fin N → ℂ, ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2))
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℂ)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have h (x : Fin N → ℂ) :
        ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2)) =
          ∏ i, ENNReal.ofReal (Real.exp (-‖x i‖ ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    intro i _
    exact Real.exp_nonneg _
  simp_rw [h]
  rw [palmLIntegral_fin_prod _ (fun (_ : Fin N) (z : ℂ) => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))
    (fun _ => by fun_prop)]
  apply Finset.prod_congr rfl
  intro i _
  rw [palmGaussianArea, withDensity_apply _ (hs i)]


/-! ## Exterior pole and deletion errors -/

/-- The exterior reciprocal pairing has the uniform finite Palm second-moment
constant from PoleTail, multiplied by the squared L² mass of the test. -/
theorem palmOuterPole_pairing_sq_le {N : ℕ} {R : ℝ} (hR : 0 < R)
    {F : (Fin N → ℂ) → ℂ} (hF : MemLp F 2 (shiftedFiniteLaw 1 N)) :
    ‖∫ x, F x * Ginibre.Dyn.PoleTail.outerPole R 1 x ∂shiftedFiniteLaw 1 N‖ ^ 2 ≤
      (Real.exp (-(R ^ 2)) + Real.sqrt 2 / R) * ∫ x, ‖F x‖ ^ 2 ∂shiftedFiniteLaw 1 N := by
  have h := palmWindowCoefficient_sq_le hF
    (memLp_conj_wave (Ginibre.Dyn.PoleTail.outerPole_memLp 1 N hR (by decide : 0 < 1)))
  simp only [Complex.conj_conj, Complex.norm_conj] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Ginibre.Dyn.PoleTail.outerPole_secondMoment_one_palm_le N hR)
    (integral_nonneg fun _ => sq_nonneg _))


private theorem count_ofTuple_delete_le {n : ℕ} (B : Set ℂ) (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (ofTuple (x ∘ i.succAbove)).toMeasure B ≤ (ofTuple x).toMeasure B := by
  simp only [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.Finite.conf]
  rw [Fin.sum_univ_succAbove _ i, Measure.add_apply]
  exact le_add_left le_rfl

private theorem deletionSquare_count_bound {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {f : Conf → ℝ} {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hf : ∀ ξ, |f ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) (x : Fin (n + 1) → ℂ) :
    palmWindowDeletionSquare B f x ≤
      4 * C ^ 2 * (1 + ((ofTuple x).toMeasure B).toReal) ^ (2 * d + 1) := by
  classical
  let m := ((ofTuple x).toMeasure B).toReal
  let L := C * (1 + m) ^ d
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcount : (ofTuple x).toMeasure B = ((Finset.univ.filter (fun i => x i ∈ B)).card : ℝ≥0∞) :=
    Ginibre.ConfSpace.conf_apply_eq_card x hB
  have hfin : (ofTuple x).toMeasure B ≠ ⊤ := by rw [hcount]; exact ENNReal.natCast_ne_top _
  unfold palmWindowDeletionSquare
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => x i ∈ B), (2 * L) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := ENNReal.toReal_mono hfin (count_ofTuple_delete_le B x i)
      have hmi : |f (ofTuple (x ∘ i.succAbove))| ≤ L :=
        (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_right hi 1) d) hC)
      have hsub : |f (ofTuple x) - f (ofTuple (x ∘ i.succAbove))| ≤ 2 * L := by
        rw [sub_eq_add_neg, two_mul]
        calc
          _ ≤ |f (ofTuple x)| + |-(f (ofTuple (x ∘ i.succAbove)))| := abs_add_le _ _
          _ ≤ L + L := by rw [abs_neg]; exact add_le_add (hf _) hmi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
    _ = m * (2 * L) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, m, hcount, ENNReal.toReal_natCast]
    _ ≤ _ := by
      have hL' : (2 * L) ^ 2 = 4 * C ^ 2 * (1 + m) ^ (2 * d) := by
        unfold L
        rw [mul_comm 2 d, pow_mul]
        ring
      rw [hL', pow_succ]
      have hm : m ≤ 1 + m := by linarith
      exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)

/-- Uniform polynomial-count control makes the error in (4.8) vanish on the
labelled finite Palm sequence. The deletion expectations are those of the
actual local statistic. -/
theorem tendsto_palmDeletion_error {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {f : Conf → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ ξ, |f ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) :
    Tendsto (fun n => palmOrbitalTailMass B (n + 1) *
      ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1)) atTop (𝓝 0) := by
  classical
  let H (ξ : Conf) := 4 * C ^ 2 * (1 + (ξ.toMeasure B).toReal) ^ (2 * d + 1)
  have hM : Measurable H :=
    (((Ginibre.ConfSpace.measurable_count hB).ennreal_toReal.const_add 1).pow_const _).const_mul _
  have hl (ξ η : Conf) (h : ξ.toMeasure.restrict B = η.toMeasure.restrict B) : H ξ = H η := by
    have he := congrArg (fun μ : Measure ℂ => μ Set.univ) h
    simp only [Measure.restrict_apply_univ] at he
    simp [H, he]
  have ht := palmLocalRealIntegral_tendsto hB hb hM hl (C := 4 * C ^ 2)
    (by positivity) (2 * d + 1) (by
      intro ξ
      rw [abs_of_nonneg (show 0 ≤ H ξ by dsimp [H]; positivity)])
  let M (n : ℕ) := ∫ x, H (ofTuple x) ∂shiftedFiniteLaw 1 n
  obtain ⟨U, hU⟩ : BddAbove (Set.range M) := (Metric.isBounded_range_of_tendsto M ht).bddAbove
  have hInt (n : ℕ) : Integrable (fun x : Fin (n + 1) → ℂ => H (ofTuple x)) (shiftedFiniteLaw 1 (n + 1)) := by
    refine (integrable_const (4 * C ^ 2 * (1 + (n + 1 : ℝ)) ^ (2 * d + 1))).mono'
      (hM.comp (measurable_ofTuple _)).aestronglyMeasurable ?_
    filter_upwards [] with x
    have hn : ((ofTuple x).toMeasure B).toReal ≤ (n + 1 : ℝ) := by
      rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.conf_apply_eq_card x hB,
        ENNReal.toReal_natCast]
      have hx : (Finset.univ.filter (fun i : Fin (n + 1) => x i ∈ B)).card ≤ n + 1 := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) (fun i => x i ∈ B)
      exact_mod_cast hx
    rw [Real.norm_of_nonneg (show 0 ≤ H (ofTuple x) by dsimp [H]; positivity)]
    dsimp only [H]
    gcongr
  let b (n : ℕ) := ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1)
  have hb0 (n : ℕ) : 0 ≤ b n := integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => deletionSlot_nonneg (B := B) (f := f) i x
  have hbU (n : ℕ) : b n ≤ U := by
    apply le_trans (b := M (n + 1)) _ (hU (Set.mem_range_self _))
    have hmeas : AEStronglyMeasurable (palmWindowDeletionSquare B f)
        (shiftedFiniteLaw 1 (n + 1)) := by
      change AEStronglyMeasurable (fun x => ∑ i : Fin (n + 1), palmWindowDeletionSlot B f i x) _
      rw [← Finset.sum_fn]
      exact Finset.aestronglyMeasurable_sum _ fun i _ =>
        (deletionSlot_aemeasurable hB (hf.comp (measurable_ofTuple _)).aemeasurable
          (hf.comp (measurable_ofTuple _)).aemeasurable i).aestronglyMeasurable
    have hdel : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)) := by
      apply (hInt n).mono' hmeas
      filter_upwards [] with x
      have hnn : 0 ≤ palmWindowDeletionSquare B f x := Finset.sum_nonneg
        fun i _ => deletionSlot_nonneg (B := B) (f := f) i x
      rw [Real.norm_of_nonneg hnn]
      exact deletionSquare_count_bound hB hC d hbound x
    exact integral_mono hdel (hInt n) fun x => deletionSquare_count_bound hB hC d hbound x
  have hT : Tendsto (fun n => palmOrbitalTailMass B (n + 1) * U) atTop (𝓝 0) := by
    have h := ((tendsto_palmOrbitalTailMass B hb).comp (tendsto_add_atTop_nat 1)).mul
      (tendsto_const_nhds (x := U))
    simpa only [zero_mul, Function.comp_def] using h
  exact squeeze_zero (fun n => mul_nonneg (palmOrbitalTailMass_nonneg _ _) (hb0 n))
    (fun n => mul_le_mul_of_nonneg_left (hbU n) (palmOrbitalTailMass_nonneg _ _)) hT


private def palmFirstHoleOrder (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  ((1 : Fin (n + 2)).succAbove i).val

private theorem palmFirstHoleOrder_injective (n : ℕ) : Function.Injective (palmFirstHoleOrder n) :=
  Fin.val_injective.comp Fin.succAbove_right_injective

private theorem reciprocal_ground_norm_sq_ae (n : ℕ) :
    (fun x : Fin (n + 1) → ℂ => ‖palmGroundArea (n + 1) x‖ ^ 2 * ‖∑ i, (x i)⁻¹‖ ^ 2)
      =ᵐ[volume] fun x => ‖palmNormalizedSlater (palmFirstHoleOrder n) x‖ ^ 2 := by
  have h0 : ∀ᵐ x : Fin (n + 1) → ℂ ∂volume, ∀ i, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℂ)) i 0
  filter_upwards [h0] with x hx
  have he : palmNormalizedSlater (palmFirstHoleOrder n) x = (∑ i, (x i)⁻¹) * palmGroundArea (n + 1) x := by
    unfold palmNormalizedSlater palmGroundArea
    change palmLowHoleDet 1 x / _ = _
    rw [palmLowHole_one_eq_stat_mul x hx, palmLowHoleDet_ground, mul_div_assoc]
  rw [he, norm_mul, mul_pow, mul_comm]

/-- The finite reciprocal sum on the shifted Palm ensemble is in L². -/
theorem palmFiniteReciprocal_memLp (n : ℕ) :
    MemLp (fun x : Fin (n + 1) → ℂ => ∑ i, (x i)⁻¹) 2 (shiftedFiniteLaw 1 (n + 1)) := by
  have hm : Measurable (fun x : Fin (n + 1) → ℂ => ∑ i, (x i)⁻¹) :=
    Finset.measurable_sum _ fun i _ => measurable_inv.comp (measurable_pi_apply i)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, shiftedFiniteLaw_eq_palmGroundArea]
  have hw : Measurable (fun x : Fin (n + 1) → ℂ => ENNReal.ofReal (‖palmGroundArea (n + 1) x‖ ^ 2)) :=
    ((continuous_palmGroundArea _).norm.pow 2).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hw (by simp)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  exact (memLp_palmNormalizedSlater (palmFirstHoleOrder n)).norm.integrable_sq.congr
    (reciprocal_ground_norm_sq_ae n).symm

/-- The finite reciprocal sum has squared norm exactly one for each positive
particle count, by the single-hole determinant. -/
theorem palmFiniteReciprocal_square_integral (n : ℕ) :
    (∫ x : Fin (n + 1) → ℂ, ‖∑ i, (x i)⁻¹‖ ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) = 1 := by
  rw [integral_shiftedFiniteLaw_eq_groundArea,
    integral_congr_ae (reciprocal_ground_norm_sq_ae n)]
  exact sq_norm_palmNormalized_integral (palmFirstHoleOrder n) (palmFirstHoleOrder_injective n)

end
end Ginibre.Fluct.Palm
