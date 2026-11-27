import Ginibre.Fluct.T3WindowLimit

/-! Finite evaluations of the same-clock moving-window laws. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)

namespace Ginibre.Fluct.T3

open private Ginibre.Fluct.T3.wiener_weighted_increment_law
  Ginibre.Fluct.T3.macroStepTest Ginibre.Fluct.T3.continuous_macroStepTest
  Ginibre.Fluct.T3.reference_macro_zero_ae Ginibre.Fluct.T3.prefix_grid_sum
  Ginibre.Fluct.T3.law_completed_map_eq from Ginibre.Fluct.T3ClockCLT

private theorem oneSidedStepLaw {P : ProbabilityMeasure ScalarPath}
    (hP : IsFullRealWiener P) {k : ℕ} (x : Fin (k+1) → ℝ≥0)
    (hx : Monotone x) (p : Fin k → ℝ) :
    (P : Measure ScalarPath).map (fun w => ∑ i : Fin k, p i * (w (x i.succ) - w (x i.castSucc))) =
      gaussianReal 0 (∑ i : Fin k, (p i ^ 2).toNNReal * (x i.succ - x i.castSucc)) := by
  let y : Fin ((k+1)+1) → ℝ≥0 := Fin.cons 0 x
  let q : Fin (k+1) → ℝ := Fin.cons 0 p
  have hy : Monotone y := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro j _
      simp [y]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        exact False.elim ((Nat.not_succ_le_zero i'.val) (show i'.val.succ ≤ 0 from h))
      · intro h
        simp only [y, Fin.cons_succ]
        exact hx (Fin.succ_le_succ_iff.mp h)
  have h := Ginibre.Fluct.T3.wiener_weighted_increment_law hP y hy (by simp [y]) q
  have he : (fun w : ScalarPath => ∑ i : Fin (k+1), q i * (w (y i.succ) - w (y i.castSucc))) =
      fun w => ∑ i : Fin k, p i * (w (x i.succ) - w (x i.castSucc)) := by
    funext w
    rw [Fin.sum_univ_succ]
    simp only [q,y,Fin.cons_zero,zero_mul,zero_add,Fin.cons_succ,← Fin.succ_castSucc]
  rw [he,Fin.sum_univ_succ] at h
  simpa only [y,q,Fin.cons_zero,zero_pow (by decide : 2 ≠ 0),Real.toNNReal_zero,
    zero_mul,zero_add,Fin.cons_succ,← Fin.succ_castSucc] using h

private def signedStep {k : ℕ} (x : Fin (k+1) → ℝ) (p : Fin k → ℝ) (w : TwoSidedPath) : ℝ :=
  ∑ i, p i * (w (x i.succ) - w (x i.castSucc))

private theorem continuous_signedStep {k : ℕ} (x : Fin (k+1) → ℝ) (p : Fin k → ℝ) :
    Continuous (signedStep x p) := by
  unfold signedStep
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_eval_const _).sub (continuous_eval_const _))

/-- All weighted signed increments on an ordered real grid have the
diagonal Gaussian variance. The negative branch is read in reverse order. -/
theorem twoSided_stepLaw {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {k : ℕ} (x : Fin (k+1) → ℝ) (hx : Monotone x) (p : Fin k → ℝ) :
    (twoSided P : Measure TwoSidedPath).map (signedStep x p) =
      gaussianReal 0 (∑ i : Fin k, (p i ^ 2).toNNReal * (x i.succ - x i.castSucc).toNNReal) := by
  let Q := oneSided P
  let a (i : Fin (k+1)) := (x i).toNNReal
  let b (i : Fin (k+1)) := (-x i.rev).toNNReal
  let q (i : Fin k) := -p i.rev
  let U (w : ScalarPath) := ∑ i : Fin k, p i * (w (a i.succ) - w (a i.castSucc))
  let V (w : ScalarPath) := ∑ i : Fin k, q i * (w (b i.succ) - w (b i.castSucc))
  let v₁ := ∑ i : Fin k, (p i ^ 2).toNNReal * (a i.succ-a i.castSucc)
  let v₂ := ∑ i : Fin k, (q i ^ 2).toNNReal * (b i.succ-b i.castSucc)
  have ha : Monotone a := fun _ _ hij => Real.toNNReal_mono (hx hij)
  have hb : Monotone b := fun _ _ hij => Real.toNNReal_mono (neg_le_neg (hx (Fin.rev_le_rev.mpr hij)))
  have hU : Measurable U := Finset.measurable_sum _ fun i _ =>
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  have hV : Measurable V := Finset.measurable_sum _ fun i _ =>
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  have hQ := isFullRealWiener_oneSided hP
  have h₁ : HasLaw (fun w : ScalarPath × ScalarPath => U w.1) (gaussianReal 0 v₁)
      ((Q : Measure ScalarPath).prod (Q : Measure ScalarPath)) := by
    refine ⟨(hU.comp measurable_fst).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map hU measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact oneSidedStepLaw hQ a ha p
  have h₂ : HasLaw (fun w : ScalarPath × ScalarPath => V w.2) (gaussianReal 0 v₂)
      ((Q : Measure ScalarPath).prod (Q : Measure ScalarPath)) := by
    refine ⟨(hV.comp measurable_snd).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map hV measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact oneSidedStepLaw hQ b hb q
  have hcomp : signedStep x p ∘ glue = (fun w : ScalarPath × ScalarPath => U w.1) + fun w => V w.2 := by
    funext w
    have hV' : V w.2 = ∑ i : Fin k, p i * (w.2 (-x i.succ).toNNReal - w.2 (-x i.castSucc).toNNReal) := by
      unfold V
      rw [← Equiv.sum_comp (Fin.revPerm (n := k)) (fun i => q i * (w.2 (b i.succ) - w.2 (b i.castSucc)))]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.revPerm_apply, q, b, Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ]
      ring
    simp only [Function.comp_apply, Pi.add_apply, signedStep, glue, ContinuousMap.coe_mk, U, a, hV',
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hv : v₁+v₂ = ∑ i : Fin k, (p i ^ 2).toNNReal * (x i.succ - x i.castSucc).toNNReal := by
    have hv₂ : v₂ = ∑ i : Fin k, (p i ^ 2).toNNReal *
        ((-x i.castSucc).toNNReal - (-x i.succ).toNNReal) := by
      unfold v₂
      rw [← Equiv.sum_comp (Fin.revPerm (n := k)) (fun i => (q i ^ 2).toNNReal * (b i.succ-b i.castSucc))]
      simp [q,b,Fin.revPerm_apply,Fin.rev_castSucc,Fin.rev_succ]
    rw [hv₂, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add]
    congr 1
    apply NNReal.coe_injective
    have hout := hx (Fin.castSucc_le_succ i)
    have hn : (-x i.succ).toNNReal ≤ (-x i.castSucc).toNNReal := Real.toNNReal_mono (neg_le_neg hout)
    rw [NNReal.coe_add, NNReal.coe_sub (ha (Fin.castSucc_le_succ i)), NNReal.coe_sub hn,
      Real.coe_toNNReal _ (sub_nonneg.mpr hout)]
    simp only [a, Real.coe_toNNReal', max_def]
    split_ifs <;> linarith
  rw [twoSided, ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_signedStep x p).measurable measurable_glue, hcomp]
  change Measure.map _ ((Q : Measure ScalarPath).prod (Q : Measure ScalarPath)) = _
  rw [gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hU hV) h₁ h₂, zero_add, hv]


open private Ginibre.Fluct.T3.quarterPow_inv_tendsto from Ginibre.Fluct.T3Windows

private def stepVariance {k : ℕ} (c : ClockData)
    (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ) (p q l : Fin k → ℝ) : ℝ≥0 :=
  (∑ i : Fin k, ((u i.succ-u i.castSucc : ℝ≥0) : ℝ) *
      ((p i)^2*d+(q i)^2*(8*K c)) +
    ∑ i : Fin k, if u i.castSucc = u i.succ then
      (x i.succ-x i.castSucc)*(l i)^2*d else 0).toNNReal

private def gridMartingaleStep {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (T : ℝ≥0) (p q l : Fin k → ℝ) (w : JointPath) : ℝ :=
  ∑ i : Fin k,
    let a := localTime T (u i.castSucc) (x i.castSucc)
    let b := localTime T (u i.succ) (x i.succ)
    ((halfPow T)⁻¹*p i+(quarterPow T)⁻¹*l i)*(M c b w-M c a w) +
      (halfPow T)⁻¹*q i*(N c b w-N c a w)

/-- A linear combination of macroscopic and local increments on the same
ordered grid. Local weights are supported on the within-centre cells. -/
theorem gridMartingaleStep_tendsto {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (hu : Monotone u) (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j)
    (h0 : ∀ i, u i = 0 → 0 ≤ x i)
    (p q l : Fin k → ℝ) (hl : ∀ i, u i.castSucc ≠ u i.succ → l i = 0)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _
      ⟨rootCompleted,⟨show root univ = 1 from measure_univ⟩⟩ (gridMartingaleStep c u x (T n) p q l))
      atTop (𝓝 (⟨gaussianReal 0 (stepVariance c u x p q l),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let a (i : Fin k × Fin 2) := if i.2 = 0 then p i.1 else q i.1
  let b (i : Fin k × Fin 2) := if i.2 = 0 then l i.1 else 0
  let v (n : ℕ) : EuclideanSpace ℝ (Fin k × Fin 2) := WithLp.toLp 2 fun i =>
    if u i.1.castSucc = u i.1.succ then (quarterPow (T n))⁻¹ * a i + b i else a i
  let v₀ : EuclideanSpace ℝ (Fin k × Fin 2) := WithLp.toLp 2 fun i =>
    if u i.1.castSucc = u i.1.succ then b i else a i
  have hv : Tendsto v atTop (𝓝 v₀) := by
    apply ((PiLp.continuous_toLp 2 (fun _ : Fin k × Fin 2 => ℝ)).tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : u i.1.castSucc = u i.1.succ
    · simpa only [hi, ite_true, zero_mul, zero_add, Function.comp_apply] using
        (((Ginibre.Fluct.T3.quarterPow_inv_tendsto.comp hT).mul_const (a i)).add_const (b i))
    · simpa only [hi, ite_false] using (tendsto_const_nhds (x := a i))
  have hvar : (∑ i, (v₀ i ^ 2).toNNReal * windowGridVariance c u x i) = stepVariance c u x p q l := by
    have hd : 0 ≤ d := Ginibre.Static.DS0.staticDS0.1.le.trans Ginibre.Static.DS0.staticDS0.2.2.2.1
    have hK : 0 ≤ K c := Ginibre.Dyn.RelativeForm.relativeForm.nonneg _
    have hloc (i : Fin k) (hi : u i.castSucc = u i.succ) : 0 ≤ x i.succ-x i.castSucc :=
      sub_nonneg.mpr (hx _ _ (Fin.castSucc_le_succ i) hi)
    have hm (i : Fin k) : 0 ≤ ((u i.succ-u i.castSucc : ℝ≥0) : ℝ) *
        ((p i)^2*d+(q i)^2*(8*K c)) := by positivity
    have hL (i : Fin k) : 0 ≤ if u i.castSucc = u i.succ then (x i.succ-x i.castSucc)*(l i)^2*d else 0 := by
      split
      · exact mul_nonneg (mul_nonneg (hloc _ (by assumption)) (sq_nonneg _)) hd
      · exact le_rfl
    apply NNReal.coe_injective
    unfold stepVariance
    rw [Real.coe_toNNReal _ (add_nonneg (Finset.sum_nonneg fun i _ => hm i) (Finset.sum_nonneg fun i _ => hL i))]
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    by_cases hi : u i.castSucc = u i.succ
    · simp only [v₀, a,b,windowGridVariance, windowCellDuration,hi, ite_true,
        Fin.isValue, one_ne_zero, ite_false,
        tsub_self, NNReal.coe_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0)]
      rw [Real.coe_toNNReal _ (hloc _ hi), Real.coe_toNNReal _ (mul_nonneg (hloc _ hi) hd)]
      ring
    · simp only [v₀, a,b,windowGridVariance, windowCellDuration,hi, ite_false,
        Fin.isValue, one_ne_zero, ite_true, add_zero]
      rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) hd),
        Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by norm_num) hK))]
      ring
  have h := window_grid_changing_weights hc hb u x hu hx h0 hT hv
  dsimp only at h
  have hA (n : ℕ) (hn : 0 < T n) (w : JointPath) :
      inner ℝ (windowGridArray c u x (T n) w) (v n) = gridMartingaleStep c u x (T n) p q l w := by
    have hQ : 0 < quarterPow (T n) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hn))
    have hH : 0 < halfPow (T n) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hn)
    have hsq : quarterPow (T n)^2 = halfPow (T n) := Real.sq_sqrt hH.le
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    unfold gridMartingaleStep
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    by_cases hi : u i.castSucc = u i.succ
    · simp only [v,windowGridArray,windowCellScale,a,b,Real.inner_apply,hi,ite_true,
        WithLp.ofLp_toLp, Fin.isValue, one_ne_zero,ite_false,add_zero]
      rw [show halfPow (NNReal.sqrt (T n)) = quarterPow (T n) from by simp only [halfPow, quarterPow, Real.coe_sqrt], ← hsq]
      field_simp
    · simp only [v,windowGridArray,windowCellScale,a,b,Real.inner_apply,hi,ite_false,
        WithLp.ofLp_toLp,Fin.isValue,one_ne_zero,ite_true,hl _ hi,mul_zero,add_zero]
      ring
  have hlim : Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _
      ⟨rootCompleted,⟨show root univ = 1 from measure_univ⟩⟩
        (fun w => inner ℝ (windowGridArray c u x (T n) w) (v n))) atTop
      (𝓝 (⟨gaussianReal 0 (stepVariance c u x p q l),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    simpa only [← hvar] using h
  refine hlim.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  rw [show (fun w => inner ℝ (windowGridArray c u x (T n) w) (v n)) =
    gridMartingaleStep c u x (T n) p q l from funext (hA n hn)]


private def referenceStep {k n : ℕ} (u : Fin (k+1) → ℝ≥0)
    (z : Fin n → Fin (k+1) → ℝ) (p q : Fin k → ℝ) (l : Fin n → Fin k → ℝ)
    (w : MacroPath × (Fin n → TwoSidedPath)) : ℝ :=
  Ginibre.Fluct.T3.macroStepTest u p q w.1 + ∑ j, signedStep (z j) (l j) (w.2 j)

private theorem continuous_referenceStep {k n : ℕ} (u : Fin (k+1) → ℝ≥0)
    (z : Fin n → Fin (k+1) → ℝ) (p q : Fin k → ℝ) (l : Fin n → Fin k → ℝ) :
    Continuous (referenceStep u z p q l) :=
  ((Ginibre.Fluct.T3.continuous_macroStepTest _ _ _).comp continuous_fst).add
    (continuous_finsetSum _ fun j _ => (continuous_signedStep _ _).comp
      ((continuous_apply j).comp continuous_snd))

private def macroVariance {k : ℕ} (c : ClockData)
    (u : Fin (k+1) → ℝ≥0) (p q : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ((u i.succ-u i.castSucc : ℝ≥0) : ℝ) * ((p i)^2*d+(q i)^2*(8*K c))

private def localVariance {k : ℕ} (z : Fin (k+1) → ℝ) (l : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (z i.succ-z i.castSucc)*(l i)^2*d

private theorem diffCoef_nonneg : 0 ≤ d :=
  Ginibre.Static.DS0.staticDS0.1.le.trans Ginibre.Static.DS0.staticDS0.2.2.2.1

private theorem macroVariance_nonneg {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (p q : Fin k → ℝ) : 0 ≤ macroVariance c u p q := by
  have hK : 0 ≤ K c := Ginibre.Dyn.RelativeForm.relativeForm.nonneg _
  unfold macroVariance
  positivity [diffCoef_nonneg]

private theorem localVariance_nonneg {k : ℕ} {z : Fin (k+1) → ℝ} (hz : Monotone z)
    (l : Fin k → ℝ) : 0 ≤ localVariance z l :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hz (Fin.castSucc_le_succ i))) (sq_nonneg _)) diffCoef_nonneg

/-- The reference projections sum independent centered normals, one
from the macro pair and one from each of the supplied two-sided windows. -/
theorem referenceStep_law {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (c : ClockData) {k n : ℕ} (u : Fin (k+1) → ℝ≥0) (z : Fin n → Fin (k+1) → ℝ)
    (hu : Monotone u) (h0 : u 0 = 0) (hz : ∀ j, Monotone (z j))
    (p q : Fin k → ℝ) (l : Fin n → Fin k → ℝ) :
    (movingWindowProduct c P n : Measure _).map (referenceStep u z p q l) =
      gaussianReal 0 (macroVariance c u p q + ∑ j, localVariance (z j) (l j)).toNNReal := by
  let U := Ginibre.Fluct.T3.macroStepTest u p q
  let f (j : Fin n) := signedStep (z j) (fun i => Real.sqrt d * l j i)
  let V (w : Fin n → TwoSidedPath) := ∑ j, f j (w j)
  let μ := (macroLaw P c : Measure MacroPath)
  let ν := (iidLaw n (twoSided P) : Measure (Fin n → TwoSidedPath))
  let v₁ := (macroVariance c u p q).toNNReal
  let v₂ (j : Fin n) := (localVariance (z j) (l j)).toNNReal
  have hf (j : Fin n) : Measurable (f j) := (continuous_signedStep _ _).measurable
  have hU : Measurable U := (Ginibre.Fluct.T3.continuous_macroStepTest _ _ _).measurable
  have hV : Measurable V := Finset.measurable_sum _ fun j _ => (hf j).comp (measurable_pi_apply j)
  have hl (j : Fin n) : (twoSided P : Measure TwoSidedPath).map (f j) = gaussianReal 0 (v₂ j) := by
    rw [twoSided_stepLaw hP (z j) (hz j)]
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (localVariance_nonneg (hz j) _), NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr (hz j (Fin.castSucc_le_succ i))), mul_pow,
      Real.sq_sqrt diffCoef_nonneg]
    rw [Real.coe_toNNReal _ (mul_nonneg diffCoef_nonneg (sq_nonneg _))]
    ring
  have hVLaw : ν.map V = gaussianReal 0 (∑ j, v₂ j) := by
    let F (w : Fin n → TwoSidedPath) (j : Fin n) := f j (w j)
    let H (w : Fin n → ℝ) := ∑ j, w j
    have hF : Measurable F := Measurable.of_eval fun j => (hf j).comp (measurable_pi_apply j)
    have hH : Measurable H := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
    change ν.map (H ∘ F) = _
    rw [← Measure.map_map hH hF]
    change (Measure.map _ (Measure.pi fun _ : Fin n => (twoSided P : Measure TwoSidedPath))).map H = _
    let (j : Fin n) : IsProbabilityMeasure ((twoSided P : Measure TwoSidedPath).map (f j)) :=
      (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr inferInstance
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin n => (twoSided P : Measure TwoSidedPath))
      (f := f) (fun j => (hf j).aemeasurable)
    change Measure.map F _ = _ at hmap
    rw [hmap]
    simp_rw [hl]
    simpa only [one_mul,one_pow,Real.toNNReal_one,H] using
      FDD.gaussianProduct_map_weightedSum v₂ (fun _ => 1)
  have hUL : HasLaw (fun w : MacroPath × (Fin n → TwoSidedPath) => U w.1)
      (gaussianReal 0 v₁) (μ.prod ν) := by
    refine ⟨(hU.comp measurable_fst).aemeasurable, ?_⟩
    change (μ.prod ν).map (U ∘ Prod.fst) = _
    rw [← Measure.map_map hU measurable_fst, Measure.map_fst_prod, measure_univ,one_smul]
    exact macroStepTest_reference hP c u hu h0 p q
  have hVL : HasLaw (fun w : MacroPath × (Fin n → TwoSidedPath) => V w.2)
      (gaussianReal 0 (∑ j, v₂ j)) (μ.prod ν) := by
    refine ⟨(hV.comp measurable_snd).aemeasurable, ?_⟩
    change (μ.prod ν).map (V ∘ Prod.snd) = _
    rw [← Measure.map_map hV measurable_snd, Measure.map_snd_prod, measure_univ,one_smul,hVLaw]
  let G (w : MacroPath × (Fin n → TwoSidedPath)) : MacroPath × (Fin n → TwoSidedPath) := (w.1,fun j => Real.sqrt d • w.2 j)
  have hG : Measurable G := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_const (a := Real.sqrt d)).smul
      ((measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd :
        MacroPath × (Fin n → TwoSidedPath) → Fin n → TwoSidedPath))))
  have he : referenceStep u z p q l ∘ G =
      (fun w : MacroPath × (Fin n → TwoSidedPath) => U w.1) + fun w => V w.2 := by
    funext w
    simp only [Function.comp_apply, referenceStep, G, Pi.add_apply, U, V]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold f signedStep
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [movingWindowProduct, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_referenceStep _ _ _ _ _).measurable hG, he]
  change Measure.map _ (μ.prod ν) = _
  rw [gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hU hV) hUL hVL, zero_add]
  congr 1
  apply NNReal.coe_injective
  have hsum : 0 ≤ ∑ j, localVariance (z j) (l j) :=
    Finset.sum_nonneg fun j _ => localVariance_nonneg (hz j) _
  simp only [v₁,v₂,NNReal.coe_add,NNReal.coe_sum,
    Real.coe_toNNReal _ (macroVariance_nonneg c u p q),
    Real.coe_toNNReal _ (localVariance_nonneg (hz _) _),
    Real.coe_toNNReal _ (add_nonneg (macroVariance_nonneg c u p q) hsum)]


private def observationPoint {n : ℕ} (t : Fin n → ℝ≥0) : WindowObservation n → ℝ≥0 × ℝ
  | .inl (u, _) => (u,0)
  | .inr (j, x) => (t j,x)

private structure ObservationGrid {n : ℕ} (t : Fin n → ℝ≥0) (s : Finset (WindowObservation n)) where
  k : ℕ
  u : Fin (k+1) → ℝ≥0
  x : Fin (k+1) → ℝ
  upper : s → Fin (k+1)
  centre : Fin n → Fin (k+1)
  ordered : Monotone u
  offsets : ∀ i j, i ≤ j → u i = u j → x i ≤ x j
  origin : u 0 = 0 ∧ x 0 = 0
  atZero : ∀ i, u i = 0 → x i = 0
  upper_eq : ∀ i, (u (upper i), x (upper i)) = observationPoint t i.val
  centre_eq : ∀ j, (u (centre j), x (centre j)) = (t j,0)

private theorem observationGrid_exists {n : ℕ} (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < t j)
    (s : Finset (WindowObservation n)) : Nonempty (ObservationGrid t s) := by
  classical
  let A : Finset (ℝ≥0 ×ₗ ℝ) := insert (toLex (0,0))
    ((s.image (toLex ∘ observationPoint t)) ∪ (Finset.univ.image fun j => toLex (t j,0)))
  have h0 : toLex (0,0) ∈ A := Finset.mem_insert_self _ _
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨_,h0⟩)
  let e := A.orderIsoOfFin hk
  let grid (i : Fin (k+1)) : ℝ≥0 × ℝ := ofLex (e i).val
  let r (i : s) := e.symm ⟨toLex (observationPoint t i.val),
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))⟩
  let b (j : Fin n) := e.symm ⟨toLex (t j,0),
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have hOrder (i j : Fin (k+1)) (h : i ≤ j) :=
    Prod.Lex.toLex_le_toLex'.mp (show toLex (grid i) ≤ toLex (grid j) from e.monotone h)
  have hz (q : ℝ≥0 × ℝ) (hq : toLex q ∈ A) (hr : q.1 = 0) : q.2 = 0 := by
    simp only [A,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hq
    rcases hq with he | ⟨a,ha,he⟩ | ⟨j,_,he⟩
    · have he' := congrArg ofLex he
      exact congrArg Prod.snd he'
    · have he' := congrArg ofLex he
      change observationPoint t a = q at he'
      cases a with
      | inl u => exact (congrArg Prod.snd he').symm
      | inr j =>
        have hf := congrArg Prod.fst he'
        change t j.1 = q.1 at hf
        exact (ne_of_gt (ht j.1) (hf.trans hr)).elim
    · exact (congrArg (Prod.snd ∘ ofLex) he).symm
  have hu0 : (grid 0).1 = 0 := by
    have ho := hOrder 0 (e.symm ⟨toLex (0,0),h0⟩) (Fin.zero_le _)
    have hg : grid (e.symm ⟨toLex (0,0),h0⟩) = (0,0) := by simp [grid]
    have hh := ho.1
    rw [hg] at hh
    exact le_antisymm hh bot_le
  exact ⟨⟨k, fun i => (grid i).1, fun i => (grid i).2, r,b,
    fun i j h => (hOrder i j h).1, fun i j h => (hOrder i j h).2,
    ⟨hu0,hz (grid 0) (e 0).property hu0⟩,fun i => hz (grid i) (e i).property,
    fun i => by simp [r,grid], fun j => by simp [b,grid]⟩⟩

private def prefixWeight {k : ℕ} (i : Fin k) (r : Fin (k+1)) : ℝ :=
  if i.val < r.val then 1 else 0

private def intervalWeight {k : ℕ} (i : Fin k) (a b : Fin (k+1)) : ℝ :=
  prefixWeight i b - prefixWeight i a

private theorem intervalWeight_telescope {k : ℕ} (a b : Fin (k+1)) (f : Fin (k+1) → ℝ) :
    (∑ i : Fin k, intervalWeight i a b * (f i.succ - f i.castSucc)) = f b - f a := by
  unfold intervalWeight
  simp only [sub_mul,Finset.sum_sub_distrib]
  have h (r : Fin (k+1)) : (∑ i : Fin k, prefixWeight i r * (f i.succ - f i.castSucc)) =
      f r-f 0 := by
    rw [← Ginibre.Fluct.T3.prefix_grid_sum r f]
    exact Finset.sum_congr rfl fun i _ => by unfold prefixWeight; split_ifs <;> ring
  rw [h,h]
  ring

private theorem intervalWeight_support {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u)
    (i : Fin k) (a b : Fin (k+1)) (hab : u a = u b) (h : intervalWeight i a b ≠ 0) :
    u i.castSucc = u a ∧ u i.succ = u a := by
  have hs {r l : Fin (k+1)} (hl : l.val ≤ i.val) (hr : i.val < r.val) (he : u l = u r) :
      u i.castSucc = u l ∧ u i.succ = u l :=
    ⟨le_antisymm ((hu (show i.castSucc ≤ r from le_of_lt hr)).trans he.ge) (hu hl),
     le_antisymm ((hu (show i.succ ≤ r from Nat.succ_le_of_lt hr)).trans he.ge)
        (hu (show l ≤ i.succ from hl.trans (Nat.le_succ _)))⟩
  by_cases ha : i.val < a.val <;> by_cases hb : i.val < b.val
  · simp [intervalWeight,prefixWeight,ha,hb] at h
  · simpa only [hab] using hs (le_of_not_gt hb) ha hab.symm
  · exact hs (le_of_not_gt ha) hb hab
  · simp [intervalWeight,prefixWeight,ha,hb] at h

private def extendedOffsets {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (t : ℝ≥0) (R : ℝ) (i : Fin (k+1)) : ℝ :=
  if u i < t then -R else if t < u i then R else x i

private theorem extendedOffsets_eq {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (t : ℝ≥0) (R : ℝ) {i : Fin (k+1)} (h : u i = t) :
    extendedOffsets u x t R i = x i := by simp [extendedOffsets,h]

private theorem extendedOffsets_mono {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (t : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ i, |x i| ≤ R) (hu : Monotone u)
    (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j) :
    Monotone (extendedOffsets u x t R) := by
  intro i j hij
  have hij' := hu hij
  unfold extendedOffsets
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  all_goals first | linarith only [hR, (abs_le.mp (hbound i)).1, (abs_le.mp (hbound i)).2,
    (abs_le.mp (hbound j)).1, (abs_le.mp (hbound j)).2] | order | exact hx _ _ hij (by order)


private def macroCoefficient {n : ℕ} (b : Bool) : WindowObservation n → ℝ
  | .inl (_, c) => if c = b then 1 else 0
  | .inr _ => 0

private def localCoefficient {n : ℕ} (j : Fin n) : WindowObservation n → ℝ
  | .inl _ => 0
  | .inr (i, _) => if j = i then 1 else 0

private def observationMacroWeight {n : ℕ} {t : Fin n → ℝ≥0} {s : Finset (WindowObservation n)}
    (G : ObservationGrid t s) (α : s → ℝ) (b : Bool) (i : Fin G.k) : ℝ :=
  ∑ a : s, (α a * macroCoefficient b a.val) * intervalWeight i 0 (G.upper a)

private def observationLocalWeight {n : ℕ} {t : Fin n → ℝ≥0} {s : Finset (WindowObservation n)}
    (G : ObservationGrid t s) (α : s → ℝ) (j : Fin n) (i : Fin G.k) : ℝ :=
  ∑ a : s, (α a * localCoefficient j a.val) * intervalWeight i (G.centre j) (G.upper a)

private theorem localWeight_support {n : ℕ} {t : Fin n → ℝ≥0} {s : Finset (WindowObservation n)}
    (G : ObservationGrid t s) (α : s → ℝ) (j : Fin n) (i : Fin G.k)
    (h : observationLocalWeight G α j i ≠ 0) :
    G.u i.castSucc = t j ∧ G.u i.succ = t j := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha' := (mul_ne_zero_iff.mp ha)
  have hcoef := (mul_ne_zero_iff.mp ha'.1).2
  rcases he : a.val with ⟨u,b⟩ | ⟨j',y⟩
  · simp [he,localCoefficient] at hcoef
  · have hj : j = j' := by simpa [he,localCoefficient] using hcoef
    have hU := congrArg Prod.fst (G.upper_eq a)
    have hC := congrArg Prod.fst (G.centre_eq j)
    change G.u (G.centre j) = t j at hC
    rw [he,← hj] at hU
    change G.u (G.upper a) = t j at hU
    simpa only [hC] using intervalWeight_support G.u G.ordered i (G.centre j) (G.upper a)
      (hC.trans hU.symm) ha'.2

private theorem sum_intervalWeight_telescope {k : ℕ} {I : Type*} [Fintype I]
    (α : I → ℝ) (a b : I → Fin (k+1)) (f : Fin (k+1) → ℝ) :
    (∑ i : Fin k, (∑ j, α j * intervalWeight i (a j) (b j)) * (f i.succ-f i.castSucc)) =
      ∑ j, α j * (f (b j)-f (a j)) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, intervalWeight_telescope]

private theorem observationVariances_eq {c : ClockData} {n : ℕ} {t : Fin n → ℝ≥0} (ht : Function.Injective t)
    {s : Finset (WindowObservation n)} (G : ObservationGrid t s) (α : s → ℝ)
    (p q : Fin G.k → ℝ) (R : ℝ) :
    stepVariance c G.u G.x p q (fun i => ∑ j, observationLocalWeight G α j i) =
      (macroVariance c G.u p q +
        ∑ j, localVariance (extendedOffsets G.u G.x (t j) R) (observationLocalWeight G α j)).toNNReal := by
  unfold stepVariance macroVariance localVariance
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : G.u i.castSucc = G.u i.succ
  · rw [ite_eq_left hi]
    by_cases hj : ∃ j, G.u i.castSucc = t j
    · obtain ⟨j,hj⟩ := hj
      have hother (j' : Fin n) (hne : j' ≠ j) : observationLocalWeight G α j' i = 0 :=
        not_not.mp fun h => hne (ht ((localWeight_support G α j' i h).1.symm.trans hj))
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · rw [extendedOffsets_eq _ _ _ _ hj, extendedOffsets_eq _ _ _ _ (hi.symm.trans hj)]
      · intro j' _ hne
        rw [hother j' hne]
        ring
      · simp
      · intro j' _ hne
        exact hother j' hne
      · simp
    · have hzero (j : Fin n) : observationLocalWeight G α j i = 0 :=
        not_not.mp fun h => hj ⟨j,(localWeight_support G α j i h).1⟩
      simp [hzero]
  · rw [ite_eq_right hi]
    have hzero (j : Fin n) : observationLocalWeight G α j i = 0 :=
      not_not.mp fun h => hi ((localWeight_support G α j i h).1.trans (localWeight_support G α j i h).2.symm)
    simp [hzero]


private def physicalMartingaleObservation {n : ℕ} (c : ClockData) (T : ℝ≥0)
    (t : Fin n → ℝ≥0) (w : JointPath) : WindowObservation n → ℝ
  | .inl (r,false) => (halfPow T)⁻¹ * (M c (T*r) w-M c 0 w)
  | .inl (r,true) => (halfPow T)⁻¹ * (N c (T*r) w-N c 0 w)
  | .inr (j,x) => movingMartingalePath c T (t j) w x

private theorem localTime_zeroOffset (T r : ℝ≥0) : localTime T r 0 = T*r := by
  simp only [localTime, mul_zero,add_zero,Real.toNNReal_coe]

private theorem gridMartingaleStep_reconstruct {n : ℕ} {t : Fin n → ℝ≥0} {s : Finset (WindowObservation n)}
    (G : ObservationGrid t s) (α : s → ℝ) (c : ClockData) (T : ℝ≥0) (w : JointPath) :
    gridMartingaleStep c G.u G.x T (observationMacroWeight G α false)
      (observationMacroWeight G α true) (fun i => ∑ j, observationLocalWeight G α j i) w =
        ∑ a : s, α a * physicalMartingaleObservation c T t w a.val := by
  let Q (i : Fin (G.k+1)) := localTime T (G.u i) (G.x i)
  let f (i : Fin (G.k+1)) := M c (Q i) w
  let g (i : Fin (G.k+1)) := N c (Q i) w
  have h0 : Q 0 = 0 := by simp [Q,G.origin.1,G.origin.2,localTime_zeroOffset]
  have hcentre (j : Fin n) : Q (G.centre j) = T*t j := by
    exact (congrArg (fun r : ℝ≥0 × ℝ => localTime T r.1 r.2) (G.centre_eq j)).trans
      (localTime_zeroOffset T (t j))
  have hup (a : s) : Q (G.upper a) = localTime T (observationPoint t a.val).1 (observationPoint t a.val).2 :=
    congrArg (fun r : ℝ≥0 × ℝ => localTime T r.1 r.2) (G.upper_eq a)
  let p := observationMacroWeight G α false
  let q := observationMacroWeight G α true
  let l := observationLocalWeight G α
  have htelescope (L : Fin n → Fin G.k → ℝ) (i : Fin G.k) :
      ((halfPow T)⁻¹ * p i + (quarterPow T)⁻¹ * (∑ j, L j i)) * (f i.succ-f i.castSucc) +
        (halfPow T)⁻¹ * q i * (g i.succ-g i.castSucc) =
      (halfPow T)⁻¹ * (p i*(f i.succ-f i.castSucc)) +
      (halfPow T)⁻¹ * (q i*(g i.succ-g i.castSucc)) +
      (quarterPow T)⁻¹ * (∑ j, L j i * (f i.succ-f i.castSucc)) := by
    rw [← Finset.sum_mul]
    ring
  change (∑ i : Fin G.k, (((halfPow T)⁻¹ * p i + (quarterPow T)⁻¹ * (∑ j, l j i)) *
     (f i.succ-f i.castSucc) + (halfPow T)⁻¹ * q i * (g i.succ-g i.castSucc))) = _
  simp_rw [htelescope l]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin G.k))) (t := (Finset.univ : Finset (Fin n)))]
  have hp := sum_intervalWeight_telescope (fun a => α a * macroCoefficient false a.val)
    (fun _ => 0) G.upper f
  have hq := sum_intervalWeight_telescope (fun a => α a * macroCoefficient true a.val)
    (fun _ => 0) G.upper g
  have hl (j : Fin n) := sum_intervalWeight_telescope (fun a => α a * localCoefficient j a.val)
    (fun _ => G.centre j) G.upper f
  change (halfPow T)⁻¹ * (∑ i, p i*(f i.succ-f i.castSucc)) +
     (halfPow T)⁻¹ * (∑ i, q i*(g i.succ-g i.castSucc)) +
     (quarterPow T)⁻¹ * (∑ j, ∑ i, l j i*(f i.succ-f i.castSucc)) = _
  rw [show (∑ i, p i*(f i.succ-f i.castSucc)) = _ from hp,
    show (∑ i, q i*(g i.succ-g i.castSucc)) = _ from hq]
  simp_rw [show ∀ j, (∑ i, l j i*(f i.succ-f i.castSucc)) = _ from hl]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset s))]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,g,hup,h0,hcentre]
  rcases he : a.val with ⟨r,b⟩ | ⟨j,x⟩
  · cases b <;>
      simp [macroCoefficient,localCoefficient,observationPoint,physicalMartingaleObservation,localTime_zeroOffset] <;> ring
  · simp [macroCoefficient,localCoefficient,observationPoint,physicalMartingaleObservation,
      movingMartingalePath]
    ring

private def observationProjection {n : ℕ} (s : Finset (WindowObservation n)) (α : s → ℝ)
    (z : MacroPath × (Fin n → TwoSidedPath)) : ℝ :=
  ∑ i : s, α i * windowObservation z i.val

private theorem referenceStep_reconstruct {n : ℕ} {t : Fin n → ℝ≥0} {s : Finset (WindowObservation n)}
    (G : ObservationGrid t s) (α : s → ℝ) (R : ℝ)
    (w : MacroPath × (Fin n → TwoSidedPath)) (hM : w.1 0 = 0) (hL : ∀ j, w.2 j 0 = 0) :
    referenceStep G.u (fun j => extendedOffsets G.u G.x (t j) R)
      (observationMacroWeight G α false) (observationMacroWeight G α true) (observationLocalWeight G α) w =
        observationProjection s α w := by
  have hcentre (j : Fin n) : extendedOffsets G.u G.x (t j) R (G.centre j) = 0 := by
    rw [extendedOffsets_eq _ _ _ _ (congrArg Prod.fst (G.centre_eq j))]
    exact congrArg Prod.snd (G.centre_eq j)
  let f (i : Fin (G.k+1)) := (w.1 (G.u i)).1
  let g (i : Fin (G.k+1)) := (w.1 (G.u i)).2
  let v (j : Fin n) (i : Fin (G.k+1)) := w.2 j (extendedOffsets G.u G.x (t j) R i)
  unfold referenceStep Ginibre.Fluct.T3.macroStepTest signedStep
  rw [Finset.sum_add_distrib]
  change (∑ i, observationMacroWeight G α false i*(f i.succ-f i.castSucc)) +
    (∑ i, observationMacroWeight G α true i*(g i.succ-g i.castSucc)) +
    (∑ j, ∑ i, observationLocalWeight G α j i*(v j i.succ-v j i.castSucc)) = _
  have hp := sum_intervalWeight_telescope (fun a => α a * macroCoefficient false a.val)
    (fun _ => 0) G.upper f
  have hq := sum_intervalWeight_telescope (fun a => α a * macroCoefficient true a.val)
    (fun _ => 0) G.upper g
  have hl (j : Fin n) := sum_intervalWeight_telescope (fun a => α a * localCoefficient j a.val)
    (fun _ => G.centre j) G.upper (v j)
  rw [show (∑ i, observationMacroWeight G α false i*(f i.succ-f i.castSucc)) = _ from hp,
    show (∑ i, observationMacroWeight G α true i*(g i.succ-g i.castSucc)) = _ from hq]
  simp_rw [show ∀ j, (∑ i, observationLocalWeight G α j i*(v j i.succ-v j i.castSucc)) = _ from hl]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset s))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold observationProjection
  apply Finset.sum_congr rfl
  intro a _
  have hu := congrArg Prod.fst (G.upper_eq a)
  have hx := congrArg Prod.snd (G.upper_eq a)
  simp only [f,g,v,G.origin.1,hM,Prod.fst_zero,Prod.snd_zero,hcentre,hL,sub_zero]
  rcases he : a.val with ⟨r,b⟩ | ⟨j,x⟩
  · rw [he] at hu
    change G.u (G.upper a) = r at hu
    cases b <;> simp [macroCoefficient,localCoefficient,windowObservation,hu]
  · rw [he] at hu hx
    change G.u (G.upper a) = t j at hu
    change G.x (G.upper a) = x at hx
    simp [macroCoefficient,localCoefficient,windowObservation,extendedOffsets_eq _ _ _ _ hu,hx]


private theorem continuous_observationProjection {n : ℕ} (s : Finset (WindowObservation n))
    (α : s → ℝ) : Continuous (observationProjection s α) := by
  unfold observationProjection
  apply continuous_finsetSum
  intro a _
  rcases a with ⟨a,_⟩
  rcases a with ⟨r,b⟩ | ⟨j,x⟩
  · cases b
    · exact continuous_const.mul (((continuous_eval_const r).comp continuous_fst).fst)
    · exact continuous_const.mul (((continuous_eval_const r).comp continuous_fst).snd)
  · exact continuous_const.mul ((continuous_eval_const x).comp ((continuous_apply j).comp continuous_snd))

open private Ginibre.Fluct.T3.continuous_windowEvaluations from Ginibre.Fluct.T3WindowLimit

private theorem movingWindowInput_measurable {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {n : ℕ} (t : Fin n → ℝ≥0) (T : ℝ≥0) :
    Measurable (movingWindowInput e c T t) :=
  (borelPathMaps.1 e c T hc.2.2.2.2.1).prodMk
    (Measurable.of_eval fun j => movingMartingalePath_measurable hc T (t j))

private theorem referenceProjection_law {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (c : ClockData) {n : ℕ} {t : Fin n → ℝ≥0} (ht : Function.Injective t)
    {s : Finset (WindowObservation n)} (G : ObservationGrid t s) (α : s → ℝ) :
    (movingWindowProduct c P n : Measure _).map (observationProjection s α) =
      gaussianReal 0 (stepVariance c G.u G.x (observationMacroWeight G α false)
        (observationMacroWeight G α true) (fun i => ∑ j, observationLocalWeight G α j i)) := by
  classical
  let R := ∑ i : Fin (G.k+1), |G.x i|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBound (i : Fin (G.k+1)) : |G.x i| ≤ R :=
    Finset.single_le_sum (fun j _ => abs_nonneg (G.x j)) (Finset.mem_univ i)
  let z (j : Fin n) := extendedOffsets G.u G.x (t j) R
  let p := observationMacroWeight G α false
  let q := observationMacroWeight G α true
  let l := observationLocalWeight G α
  let μ := (macroLaw P c : Measure MacroPath)
  let ν := (iidLaw n (twoSided P) : Measure (Fin n → TwoSidedPath))
  let F (w : MacroPath × (Fin n → TwoSidedPath)) : MacroPath × (Fin n → TwoSidedPath) :=
    (w.1, fun j => Real.sqrt d • w.2 j)
  have hF : Measurable F := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_const (a := Real.sqrt d)).smul
      ((measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd :
        MacroPath × (Fin n → TwoSidedPath) → Fin n → TwoSidedPath))))
  have hLm : ∀ᵐ v ∂ν, ∀ j, v j 0 = 0 := by
    apply ae_all_iff.mpr
    intro j
    have hp := MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n =>
      (twoSided P : Measure TwoSidedPath)) j
    exact hp.quasiMeasurePreserving.ae (twoSided_start_zero P)
  have hL := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hLm
  have hM := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (Ginibre.Fluct.T3.reference_macro_zero_ae hP c)
  have heq : observationProjection s α ∘ F =ᵐ[μ.prod ν] referenceStep G.u z p q l ∘ F := by
    filter_upwards [hM,hL] with w hw hm
    exact (referenceStep_reconstruct G α R (F w) hw (fun j => by
      change Real.sqrt d * w.2 j 0 = 0
      rw [hm j,mul_zero])).symm
  calc
    _ = (movingWindowProduct c P n : Measure _).map (referenceStep G.u z p q l) := by
      change ((μ.prod ν).map F).map _ = ((μ.prod ν).map F).map _
      rw [Measure.map_map (continuous_observationProjection _ _).measurable hF,
        Measure.map_map (continuous_referenceStep _ _ _ _ _).measurable hF]
      exact Measure.map_congr heq
    _ = _ := by
      rw [referenceStep_law hP c G.u z G.ordered G.origin.1
        (fun j => extendedOffsets_mono G.u G.x (t j) hR hBound G.ordered G.offsets) p q l]
      exact congrArg (gaussianReal 0) (observationVariances_eq (c := c) ht G α p q R).symm

private theorem projection_corrector_removal {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {n : ℕ} (t : Fin n → ℝ≥0) (s : Finset (WindowObservation n)) (α : s → ℝ) :
    @TendstoInMeasure JointPath ℝ≥0 ℝ _ (ambient root) rootCompleted
      (fun T w => observationProjection s α (movingWindowInput e c T t w) -
        ∑ a : s, α a * physicalMartingaleObservation c T t w a.val) atTop 0 := by
  let : MeasurableSpace JointPath := ambient root
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let time (a : s) : ℝ≥0 :=
    match a.val with
    | .inl (r,_) => r
    | .inr _ => 0
  let R := (Finset.univ : Finset s).sup time
  let D := ∑ a : s, |α a|
  let δ := ε / (2*(D+1))
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hSmall : δ*D < ε := by
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hε,hD,mul_nonneg hε.le hD]
  have hmac := macro_corrector_removal hc R δ hδ
  refine tendsto_const_nhds.squeeze hmac (fun _ => bot_le) fun T => ?_
  change root _ ≤ root _
  apply measure_mono_ae
  filter_upwards [hc.2.2.2.2.2.1.2.2, (clock_N_squareMartingale hc).2.2] with w hM hN hw
  by_contra hbad
  simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] at hw
  apply (not_lt_of_ge hw)
  refine lt_of_le_of_lt ?_ hSmall
  unfold observationProjection
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [D]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub, abs_mul,mul_comm δ]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases he : a.val with ⟨r,b⟩ | ⟨j,x⟩
  · have hr : r ≤ R := by
      have h : time a ≤ R := Finset.le_sup (Finset.mem_univ a)
      simpa only [time,he] using h
    have he' : max
        |(macroPath e c T w r).1 - (halfPow T)⁻¹ * M c (T*r) w|
        |(macroPath e c T w r).2 - (halfPow T)⁻¹ * N c (T*r) w| ≤ δ :=
      le_of_not_gt fun h => hbad ⟨r,hr,h⟩
    cases b
    · simpa only [he, windowObservation, movingWindowInput, physicalMartingaleObservation, hM.1,sub_zero]
        using (max_le_iff.mp he').1
    · simpa only [he, windowObservation, movingWindowInput, physicalMartingaleObservation, hN.1,sub_zero]
        using (max_le_iff.mp he').2
  · simpa [he,windowObservation,movingWindowInput,physicalMartingaleObservation] using hδ.le

set_option maxHeartbeats 750000 in
private theorem observationProjection_tendsto {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {n : ℕ} (t : Fin n → ℝ≥0) (ht : Function.Injective t) (ht₀ : ∀ j, 0 < t j)
    (s : Finset (WindowObservation n)) (α : s → ℝ) :
    Tendsto (fun T : ℝ≥0 => rootProb.map (observationProjection s α ∘ movingWindowInput e c T t))
      atTop (𝓝 ((movingWindowProduct c P n).map (observationProjection s α))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro T hT
  obtain ⟨G⟩ := observationGrid_exists t ht₀ s
  let μ : Measure (MacroPath × (Fin n → TwoSidedPath)) := (movingWindowProduct c P n : Measure _)
  let f := observationProjection s α
  let U (k : ℕ) := f ∘ movingWindowInput e c (T k) t
  let V (k : ℕ) (w : JointPath) := ∑ a : s, α a * physicalMartingaleObservation c (T k) t w a.val
  have hU (k : ℕ) : Measurable (U k) :=
    (continuous_observationProjection _ _).measurable.comp (movingWindowInput_measurable hc _ _)
  let : MeasurableSpace JointPath := ambient root
  let : IsProbabilityMeasure rootCompleted := ⟨show root univ = 1 from measure_univ⟩
  let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted, inferInstance⟩
  have hV (k : ℕ) : @Measurable JointPath ℝ (ambient root) _ (V k) := by
    have hM r := (hc.2.2.2.2.2.1.1.1 r).1.mono (RelativeDynkin.history.le r) le_rfl
    have hN r := ((clock_N_squareMartingale hc).1.1 r).1.mono (RelativeDynkin.history.le r) le_rfl
    apply Finset.measurable_sum
    intro a _
    refine Measurable.const_mul ?_ _
    rcases he : a.val with ⟨r,b⟩ | ⟨j,x⟩
    · cases b
      · simpa only [he,physicalMartingaleObservation,Pi.sub_apply] using ((hM _).sub (hM 0)).const_mul _
      · simpa only [he,physicalMartingaleObservation,Pi.sub_apply] using ((hN _).sub (hN 0)).const_mul _
    · simpa only [he,physicalMartingaleObservation,movingMartingalePath,ContinuousMap.coe_mk,Pi.sub_apply] using
        ((hM _).sub (hM _)).const_mul _
  have hCLT := gridMartingaleStep_tendsto hc hb G.u G.x G.ordered G.offsets (fun i hi => (G.atZero i hi).ge)
    (observationMacroWeight G α false) (observationMacroWeight G α true)
    (fun i => ∑ j, observationLocalWeight G α j i)
    (fun i hi => Finset.sum_eq_zero (fun j _ => not_not.mp fun hh =>
      hi ((localWeight_support G α j i hh).1.trans (localWeight_support G α j i hh).2.symm))) hT
  have hLaw := referenceProjection_law hP c ht G α
  have hD : TendstoInDistribution V atTop f (fun _ => rootCompleted) μ := by
    refine ⟨fun k => (hV k).aemeasurable,(continuous_observationProjection _ _).measurable.aemeasurable,?_⟩
    have he : (movingWindowProduct c P n).map f = ⟨gaussianReal 0 (stepVariance c G.u G.x
        (observationMacroWeight G α false) (observationMacroWeight G α true)
        (fun i => ∑ j, observationLocalWeight G α j i)),inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hLaw
    change Tendsto (fun k => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ m (V k))
      atTop (𝓝 ((movingWindowProduct c P n).map f))
    rw [he]
    apply hCLT.congr
    intro k
    exact congrArg (@ProbabilityMeasure.map JointPath ℝ (ambient root) _ m)
      (funext (gridMartingaleStep_reconstruct G α c (T k)))
  have hU' (k : ℕ) : Measurable (U k) := (hU k).mono le_eventuallyMeasurableSpace le_rfl
  have hUV : TendstoInMeasure rootCompleted (U - V) atTop 0 :=
    (projection_corrector_removal hc t s α).comp hT
  have hl := tendstoInDistribution_of_tendstoInMeasure_sub U f hD hUV (fun k => (hU' k).aemeasurable)
  refine hl.tendsto.congr ?_
  intro k
  exact ProbabilityMeasure.toMeasure_injective (Ginibre.Fluct.T3.law_completed_map_eq _ (hU k))

/-- The finite-dimensional assembly of W1, for the original coupled
martingales and the product of the limiting macro and signed local laws. -/
theorem movingWindowFiniteEvaluations_of_brackets {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P) :
    MovingWindowFiniteEvaluations e c P := by
  intro n t ht ht₀ s
  rw [Filter.tendsto_iff_seq_tendsto]
  intro T hT
  let ν := movingWindowProduct c P n
  let F (w : MacroPath × (Fin n → TwoSidedPath)) : EuclideanSpace ℝ s := WithLp.toLp 2 (windowEvaluations s w)
  let U (k : ℕ) := F ∘ movingWindowInput e c (T k) t
  have hF : Continuous F := (PiLp.continuous_toLp 2 _).comp
    (Ginibre.Fluct.T3.continuous_windowEvaluations s)
  have hU (k : ℕ) : Measurable (U k) := hF.measurable.comp (movingWindowInput_measurable hc _ _)
  have hd : TendstoInDistribution U atTop F (fun _ => root) (ν : Measure _) := by
    apply TendstoInDistribution.of_inner hF.measurable.aemeasurable (fun k => (hU k).aemeasurable)
    intro a
    have he : (fun w => inner ℝ (F w) a) = observationProjection s (fun i => a i) := by
      funext w
      simp [F,PiLp.inner_apply,observationProjection,windowEvaluations]
    refine ⟨fun k => ((hU k).inner measurable_const).aemeasurable,
      (hF.measurable.inner measurable_const).aemeasurable,?_⟩
    change Tendsto (fun k => rootProb.map ((fun w => inner ℝ (F w) a) ∘ movingWindowInput e c (T k) t))
      atTop (𝓝 (ν.map (fun w => inner ℝ (F w) a)))
    rw [he]
    exact (observationProjection_tendsto hc hb hP t ht ht₀ s (fun i => a i)).comp hT
  have hproj : Continuous (WithLp.ofLp : EuclideanSpace ℝ s → (s → ℝ)) := PiLp.continuous_ofLp 2 _
  have htend := ((ProbabilityMeasure.continuous_map hproj).tendsto _).comp hd.tendsto
  have hmap (μ : ProbabilityMeasure (MacroPath × (Fin n → TwoSidedPath))) :
      (μ.map F).map WithLp.ofLp = μ.map (windowEvaluations s) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hproj.measurable hF.measurable)
  change Tendsto (fun k => (rootProb.map (U k)).map WithLp.ofLp) atTop (𝓝 ((ν.map F).map WithLp.ofLp)) at htend
  rw [hmap] at htend
  apply htend.congr
  intro k
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Function.comp_apply]
  rw [Measure.map_map hproj.measurable (hU k),
    Measure.map_map (Ginibre.Fluct.T3.continuous_windowEvaluations s).measurable (movingWindowInput_measurable hc _ _)]
  rfl

/-- The original directionwise clock and DDS path satisfy W1. -/
theorem ginInf_W1 :
    ∃ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P ∧ WindowCovariance ∧
    ∃ L : T2.ModeData, ∀ e : ℂ, ‖e‖ = 1 →
      ∃ (c : ClockData) (B : JointPath → ScalarPath),
        ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧ DDS e c B ∧
        H6 L c ∧ H8 e c P ∧ W1 e c B P := by
  obtain ⟨P,hP,hCov,L,h⟩ := ginInf_H8_DDS_ErrorMSD
  refine ⟨P,hP,hCov,L,?_⟩
  intro e he
  obtain ⟨c,B,hC,hF,hb,hB,h6,h8,_⟩ := h e he
  have hlim := (movingMartingaleWindowLimit_iff_finiteEvaluations he hF hb).2
    (movingWindowFiniteEvaluations_of_brackets hF hb hP)
  exact ⟨c,B,hC,hF,hb,hB,h6,h8,w1_of_movingMartingaleWindowLimit he hF hB hlim⟩

theorem ginInf_windowFiniteEvaluations : GinibreWindowFiniteEvaluationsOpen := by
  obtain ⟨P,hP,_,L,h⟩ := ginInf_H8_DDS_ErrorMSD
  have hPin : P = planarWiener := ExistsUnique.unique fullWiener hP isFullPlanarWiener_planarWiener
  subst P
  refine ⟨L,?_⟩
  intro e he
  obtain ⟨c,B,hC,hF,hb,hB,_,h8,_⟩ := h e he
  exact ⟨c,B,hC,hF,hb,hB,h8,
    movingWindowFiniteEvaluations_of_brackets hF hb isFullPlanarWiener_planarWiener⟩

theorem ginInf_T3 : T3 := by
  obtain ⟨P,hP,hCov,L,h⟩ := ginInf_W1
  refine ⟨P,hP,hCov,L,?_⟩
  intro e he
  obtain ⟨c,B,hC,hF,hb,hB,h6,h8,hW⟩ := h e he
  exact ⟨c,B,hC,hF,hb,hB,h6,h8,hW,w2_of_windows hP hF hb hB h6 h8 hW⟩

theorem ginInf_T3WithGraphPlanarClause : T3WithGraphPlanarClause :=
  ⟨ginInf_T3,FDD.ginInf_H7a⟩

end Ginibre.Fluct.T3
