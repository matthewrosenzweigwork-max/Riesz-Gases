import Ginibre.Limit.PalmRot
import Ginibre.Limit.Simple
import Mathlib.LinearAlgebra.Matrix.SchurComplement



















namespace GinibrePalm.PalmCorollary

open MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit GinibreLimit.Simple GinibreLimit.Invariance GinibrePalm
open scoped ENNReal

noncomputable section

/-! ## (a) Support of the Palm law -/

/-- Simple configurations with no atom at the origin. -/
def simpleNoOrigin : Set Conf := {η | simple η ∧ η.toMeasure {(0 : ℂ)} = 0}

theorem measurableSet_simpleNoOrigin : MeasurableSet simpleNoOrigin :=
  measurableSet_simple.inter (measurableSet_eq_fun
    (measurable_count (measurableSet_singleton _)) measurable_const)

lemma shift_neg_singleton (z w : ℂ) (η : Conf) :
    (shift (-z) η).toMeasure {w} = η.toMeasure {w + z} := by
  rw [shift_apply _ _ (measurableSet_singleton _)]
  congr 1
  ext v
  simp [sub_eq_iff_eq_add, ← sub_eq_add_neg]

/-- Removing an atom of a simple configuration and recentring at it gives a simple configuration
without an atom at `0`. -/
theorem recentred_mem_simpleNoOrigin {ξ : Conf} (hξ : simple ξ) {z : ℂ}
    (hz : 1 ≤ ξ.toMeasure {z}) : shift (-z) (eraseAt ξ z) ∈ simpleNoOrigin := by
  have hle (w : ℂ) : ξ.toMeasure {w} ≤ 1 := by
    rw [← mult_cast]
    exact_mod_cast hξ w
  have hval (w : ℂ) : (shift (-z) (eraseAt ξ z)).toMeasure {w} =
      ξ.toMeasure {w + z} - ({w + z} : Set ℂ).indicator 1 z := by
    rw [shift_neg_singleton, eraseAt_apply _ _ (measurableSet_singleton _)]
    simp only [hz, ↓reduceIte]
  refine ⟨fun w => ?_, ?_⟩
  · have h : (shift (-z) (eraseAt ξ z)).toMeasure {w} ≤ 1 := by
      rw [hval]
      exact tsub_le_self.trans (hle _)
    rw [← mult_cast] at h
    exact_mod_cast h
  · rw [hval, zero_add]
    simp only [Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply]
    exact tsub_eq_zero_of_le (hle z)

/-- **(Cor. 2.4(a))** `ν` is concentrated on simple configurations with no atom at `0`. -/
theorem palmLaw_simpleNoOrigin_compl : palmLaw simpleNoOriginᶜ = 0 := by
  let g : Conf → ℝ≥0∞ := simpleNoOriginᶜ.indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_simpleNoOrigin.compl
  have h0 : volume (Metric.ball (0 : ℂ) 1) ≠ 0 := by
    rw [volume_ball_one]; simp [Real.pi_pos]
  have ht : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ := by
    rw [volume_ball_one]; exact ENNReal.ofReal_ne_top
  have hw := lintegral_palmLaw_window measurableSet_ball h0 ht hg
  have hr : (∫⁻ ξ, ∫⁻ z in Metric.ball (0 : ℂ) 1, g (shift (-z) (eraseAt ξ z))
      ∂ξ.toMeasure ∂(ginInf : Measure Conf)) = 0 := by
    rw [← lintegral_zero]
    refine lintegral_congr_ae ?_
    filter_upwards [ginibre_simple] with ξ hξ
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) (by simp)
    rw [lintegral_eq_tsum_occ]
    refine (ENNReal.tsum_eq_zero.mpr fun u => ?_).le
    have hm := recentred_mem_simpleNoOrigin hξ (one_le_of_occ ξ u)
    simp [g, hm]
  rw [← lintegral_indicator_one measurableSet_simpleNoOrigin.compl]
  change (∫⁻ η, g η ∂palmLaw) = 0
  rw [hw, hr, mul_zero]

theorem ae_palmLaw_simpleNoOrigin :
    ∀ᵐ η ∂palmLaw, simple η ∧ η.toMeasure {(0 : ℂ)} = 0 :=
  ae_iff.mpr (by simpa [simpleNoOrigin, compl_ofPred] using palmLaw_simpleNoOrigin_compl)

/-! ## Campbell kernels: root-last decomposition and translation -/

lemma measurable_snocPair {k : ℕ} :
    Measurable (fun p : ℂ × (Fin k → ℂ) => (Fin.snoc p.2 p.1 : Fin (k + 1) → ℂ)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last] using measurable_fst
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_snd

/-- The first chosen occurrence is the last coordinate of the ordered tuple. -/
theorem lintegral_campbellKernel_succ_snoc (k : ℕ) (ξ : Conf)
    {F : (Fin (k + 1) → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂campbellKernel (k + 1) ξ =
      ∫⁻ x, ∫⁻ y, F (Fin.snoc y.1 x, y.2) ∂campbellKernel k (eraseAt ξ x) ∂ξ.toMeasure := by
  induction k generalizing ξ with
  | zero =>
    change ∫⁻ y, F y ∂(stepKernel 0 ∘ₖ campbellKernel 0) ξ = _
    rw [Kernel.lintegral_comp _ _ _ hF]
    simp only [campbellKernel, Kernel.lintegral_deterministic]
    rw [lintegral_stepKernel _ _ hF]
    refine lintegral_congr fun x => ?_
    congr 2
    funext j
    fin_cases j
    rfl
  | succ k ih =>
    change ∫⁻ y, F y ∂(stepKernel (k + 1) ∘ₖ campbellKernel (k + 1)) ξ = _
    rw [Kernel.lintegral_comp _ _ _ hF, ih _ (Measurable.lintegral_kernel hF)]
    refine lintegral_congr fun x => ?_
    have hFx : Measurable (fun y : (Fin (k + 1) → ℂ) × Conf => F (Fin.snoc y.1 x, y.2)) :=
      hF.comp ((measurable_snocPair.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
    change _ = ∫⁻ y, _ ∂(stepKernel k ∘ₖ campbellKernel k) (eraseAt ξ x)
    rw [Kernel.lintegral_comp _ _ _ hFx]
    refine lintegral_congr fun y => ?_
    rw [lintegral_stepKernel _ _ hF, lintegral_stepKernel _ _ hFx]
    refine lintegral_congr fun z => ?_
    rw [Fin.cons_snoc_eq_snoc_cons]

lemma measurable_addConstTuple {k : ℕ} :
    Measurable (fun p : ℂ × (Fin k → ℂ) => fun j => p.2 j + p.1) :=
  measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp measurable_snd).add measurable_fst

/-- Translating the configuration translates every ordered tuple and remainder. -/
theorem lintegral_campbellKernel_shift (k : ℕ) (a : ℂ) (ξ : Conf)
    {F : (Fin k → ℂ) × Conf → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂campbellKernel k (shift a ξ) =
      ∫⁻ y, F ((fun j => y.1 j + a), shift a y.2) ∂campbellKernel k ξ := by
  induction k generalizing ξ with
  | zero =>
    simp only [campbellKernel, Kernel.lintegral_deterministic]
    congr 2
    funext j
    exact j.elim0
  | succ k ih =>
    have hFa : Measurable (fun y : (Fin (k + 1) → ℂ) × Conf =>
        F ((fun j => y.1 j + a), shift a y.2)) :=
      hF.comp ((measurable_addConstTuple.comp (measurable_const.prodMk measurable_fst)).prodMk
        ((measurable_shift a).comp measurable_snd))
    change ∫⁻ y, F y ∂(stepKernel k ∘ₖ campbellKernel k) (shift a ξ) =
      ∫⁻ y, _ ∂(stepKernel k ∘ₖ campbellKernel k) ξ
    rw [Kernel.lintegral_comp _ _ _ hF, ih _ (Measurable.lintegral_kernel hF),
      Kernel.lintegral_comp _ _ _ hFa]
    refine lintegral_congr fun y => ?_
    rw [lintegral_stepKernel _ _ hF, lintegral_stepKernel _ _ hFa, shift_toMeasure,
      (measurableEmbedding_addRight a).lintegral_map]
    refine lintegral_congr fun z => ?_
    change F (Fin.cons (z + a) (fun j => y.1 j + a), eraseAt (shift a y.2) (z + a)) = _
    rw [← shift_eraseAt]
    congr 2
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-! ## (b) Rooted factorial identity -/

/-- The rooted factorial density `ρ_{k+1}(0,q)/ρ = π · det[K(c_i,c_j)]`, `c = (0, q₁, …, q_k)`. -/
def rootedDensity (k : ℕ) (q : Fin k → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi * ginibreDensity (k + 1) (Fin.cons 0 q)

theorem measurable_ginibreDensity (k : ℕ) : Measurable (ginibreDensity k) :=
  (Complex.continuous_re.comp (Moments.continuous_det_Kinf k)).measurable.ennreal_ofReal

lemma measurable_consZero (k : ℕ) :
    Measurable (fun q : Fin k → ℂ => (Fin.cons 0 q : Fin (k + 1) → ℂ)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply i

theorem measurable_rootedDensity (k : ℕ) : Measurable (rootedDensity k) :=
  measurable_const.mul ((measurable_ginibreDensity (k + 1)).comp (measurable_consZero k))

/-- Simultaneous translation leaves the Ginibre factorial density unchanged. -/
theorem ginibreDensity_add_const (k : ℕ) (p : Fin k → ℂ) (a : ℂ) :
    ginibreDensity k (fun i => p i + a) = ginibreDensity k p := by
  simp only [ginibreDensity]
  rw [det_Kinf_add]

/-- The factorial density is symmetric: moving the root from last to first place. -/
theorem ginibreDensity_snoc_zero (k : ℕ) (q : Fin k → ℂ) :
    ginibreDensity (k + 1) (Fin.snoc q 0) = ginibreDensity (k + 1) (Fin.cons 0 q) := by
  simp only [ginibreDensity]
  rw [Fin.snoc_eq_cons_rotate]
  have h := Matrix.det_submatrix_equiv_self (finRotate (k + 1))
    (Matrix.of fun i j => Kinf ((Fin.cons 0 q : Fin (k + 1) → ℂ) i)
      ((Fin.cons 0 q : Fin (k + 1) → ℂ) j))
  exact congrArg (fun d : ℂ => ENNReal.ofReal d.re) h

lemma snoc_add_const (k : ℕ) (q : Fin k → ℂ) (x : ℂ) :
    (Fin.snoc (fun j => q j + x) x : Fin (k + 1) → ℂ) =
      fun i => (Fin.snoc q 0 : Fin (k + 1) → ℂ) i + x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The rooted change of variables `w = (q₁ + x, …, q_k + x, x)` preserves Lebesgue measure. -/
theorem measurePreserving_snocTranslate (k : ℕ) :
    MeasurePreserving
      (fun p : ℂ × (Fin k → ℂ) => (Fin.snoc (fun j => p.2 j + p.1) p.1 : Fin (k + 1) → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (Fin k → ℂ)))
      (volume : Measure (Fin (k + 1) → ℂ)) := by
  have hT : MeasurePreserving (fun p : ℂ × (Fin k → ℂ) => (id p.1, p.2 + fun _ => p.1))
      ((volume : Measure ℂ).prod (volume : Measure (Fin k → ℂ)))
      ((volume : Measure ℂ).prod (volume : Measure (Fin k → ℂ))) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (g := fun x (q : Fin k → ℂ) => q + fun _ => x)
      (measurable_snd.add (measurable_pi_iff.2 fun _ => measurable_fst))
      (ae_of_all _ fun x => (measurePreserving_add_right volume (fun _ => x)).map_eq)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℂ))
    (Fin.last k)).symm
  have h := he.comp hT
  convert h using 1
  funext p
  simp [Function.comp, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]
  rfl

/-- **(Cor. 2.4(b))** Rooted ordered factorial identity: for measurable `G ≥ 0` on `ℂ^k`,
`E_ν Σ^{≠}_{q ∈ η^k} G(q) = ∫ G(q) ρ_{k+1}(0,q)/ρ dq`. -/
theorem lintegral_palmLaw_ordered (k : ℕ) {G : (Fin k → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ η, ∑' ι : Fin k ↪ Occ η, G (tuple η ι) ∂palmLaw = ∫⁻ q, G q * rootedDensity k q := by
  set B : Set ℂ := Metric.ball 0 1 with hBdef
  have hB : MeasurableSet B := measurableSet_ball
  set S : Conf → ℝ≥0∞ := fun η => ∑' ι : Fin k ↪ Occ η, G (tuple η ι) with hSdef
  have hG1 : Measurable fun y : (Fin k → ℂ) × Conf => G y.1 := hG.comp measurable_fst
  have hS : Measurable S := measurable_occSum k hG1
  have hSk (η : Conf) : S η = ∫⁻ y, G y.1 ∂campbellKernel k η :=
    (lintegral_campbellKernel k η hG1).symm
  set F : ℂ × Conf → ℝ≥0∞ := fun p => B.indicator 1 p.1 * S p.2 with hFdef
  have hF : Measurable F :=
    ((measurable_one.indicator hB).comp measurable_fst).mul (hS.comp measurable_snd)
  have hatoms := lintegral_palm_atoms hF
  have hR : ∫⁻ x, ∫⁻ η, F (x, η) ∂palmLaw ∂(volume : Measure ℂ) =
      ENNReal.ofReal Real.pi * ∫⁻ η, S η ∂palmLaw := by
    simp only [hFdef]
    simp_rw [lintegral_const_mul _ hS]
    rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB,
      hBdef, volume_ball_one]
  set H : (Fin (k + 1) → ℂ) → ℝ≥0∞ := fun w =>
    B.indicator 1 (w (Fin.last k)) * G (fun j => w (Fin.castSucc j) + -w (Fin.last k)) with hHdef
  have hH : Measurable H := by
    refine ((measurable_one.indicator hB).comp (measurable_pi_apply _)).mul (hG.comp ?_)
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply _).add (measurable_pi_apply _).neg
  have hH1 : Measurable fun y : (Fin (k + 1) → ℂ) × Conf => H y.1 := hH.comp measurable_fst
  have hL (ξ : Conf) : ∫⁻ z, F (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure =
      ∑' ι : Fin (k + 1) ↪ Occ ξ, H (tuple ξ ι) := by
    rw [← lintegral_campbellKernel (k + 1) ξ hH1, lintegral_campbellKernel_succ_snoc _ _ hH1]
    refine lintegral_congr fun z => ?_
    simp only [hFdef]
    rw [hSk, lintegral_campbellKernel_shift k (-z) _ hG1]
    by_cases hz : z ∈ B
    · simp [hHdef, hz]
    · simp [hHdef, hz]
  simp_rw [hL] at hatoms
  rw [lintegral_ordered_ginInf (k + 1) hH, hR] at hatoms
  -- change of variables on the left
  have hD : Measurable fun w : Fin (k + 1) → ℂ => H w * ginibreDensity (k + 1) w :=
    hH.mul (measurable_ginibreDensity _)
  have hΦ := measurePreserving_snocTranslate k
  rw [← hΦ.lintegral_comp hD] at hatoms
  rw [lintegral_prod (f := fun p : ℂ × (Fin k → ℂ) =>
      H (Fin.snoc (fun j => p.2 j + p.1) p.1) *
        ginibreDensity (k + 1) (Fin.snoc (fun j => p.2 j + p.1) p.1))
    (hD.comp hΦ.measurable).aemeasurable] at hatoms
  dsimp only at hatoms
  have hinner (x : ℂ) : ∫⁻ q : Fin k → ℂ, H (Fin.snoc (fun j => q j + x) x) *
        ginibreDensity (k + 1) (Fin.snoc (fun j => q j + x) x) =
      B.indicator 1 x * ∫⁻ q : Fin k → ℂ, G q * ginibreDensity (k + 1) (Fin.cons 0 q) := by
    have hx : B.indicator (1 : ℂ → ℝ≥0∞) x ≠ ⊤ := by
      by_cases hz : x ∈ B <;> simp [hz]
    rw [← lintegral_const_mul' _ _ hx]
    refine lintegral_congr fun q => ?_
    have h1 : H (Fin.snoc (fun j => q j + x) x) = B.indicator 1 x * G q := by
      simp [hHdef]
    have h2 : ginibreDensity (k + 1) (Fin.snoc (fun j => q j + x) x) =
        ginibreDensity (k + 1) (Fin.cons 0 q) := by
      rw [snoc_add_const, ginibreDensity_add_const, ginibreDensity_snoc_zero]
    rw [h1, h2, mul_assoc]
  simp_rw [hinner] at hatoms
  rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB, hBdef,
    volume_ball_one, ← mul_assoc, ofReal_pi_inv_mul_ofReal_pi, one_mul] at hatoms
  have hm : Measurable fun q : Fin k → ℂ => G q * ginibreDensity (k + 1) (Fin.cons 0 q) :=
    hG.mul ((measurable_ginibreDensity _).comp (measurable_consZero k))
  rw [← hatoms, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun q => ?_
  simp only [rootedDensity]
  ring

/-- **(Cor. 2.4(b), measure form)** The `k`-th ordered factorial measure of `ν` has density
`ρ_{k+1}(0,·)/ρ`. -/
theorem factorialMarks_palmLaw (k : ℕ) :
    factorialMarks palmLaw k = volume.withDensity (rootedDensity k) := by
  ext S hS
  have hInd : Measurable (S.indicator (1 : (Fin k → ℂ) → ℝ≥0∞)) := measurable_one.indicator hS
  rw [factorialMarks, Measure.map_apply measurable_fst hS,
    ← lintegral_indicator_one (measurable_fst hS),
    lintegral_Gamma _ _ _ (measurable_one.indicator (measurable_fst hS)),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  have h := lintegral_palmLaw_ordered k hInd
  convert h using 2
  · rfl
  · funext q
    by_cases hq : q ∈ S <;> simp [hq]

/-- **(Cor. 2.4(b), bound)** `ρ_{k+1}(0,q)/ρ ≤ ρ^k = π^{-k}`. -/
theorem rootedDensity_le (k : ℕ) (q : Fin k → ℂ) :
    rootedDensity k q ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k) := by
  have h := (det_Kinf_le (k + 1) (Fin.cons 0 q)).2
  calc rootedDensity k q
      ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.pi⁻¹ ^ (k + 1)) := by
        unfold rootedDensity ginibreDensity
        gcongr
    _ = ENNReal.ofReal (Real.pi⁻¹ ^ k) := by
        rw [← ENNReal.ofReal_mul Real.pi_pos.le]
        congr 1
        rw [pow_succ]
        field_simp

theorem factorialMarks_palmLaw_le (k : ℕ) :
    factorialMarks palmLaw k ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k) • (volume : Measure (Fin k → ℂ)) := by
  rw [factorialMarks_palmLaw, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ (rootedDensity_le k))

/-! ## (c) Schur complement and residual intensity -/

/-- The reduced kernel `K⁽⁰⁾(z,w) = K(z,w) − K(z,0) K(0,w) / K(0,0)`. -/
def Kzero (z w : ℂ) : ℂ := Kinf z w - Kinf z 0 * Kinf 0 w / Kinf 0 0

theorem Kinf_zero_right (z : ℂ) :
    Kinf z 0 = ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simp [Kinf]

theorem Kinf_zero_left (w : ℂ) :
    Kinf 0 w = ((Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simp [Kinf]

/-- Explicit form `K⁽⁰⁾(z,w) = K(z,w) − π⁻¹ e^{−|z|²/2} e^{−|w|²/2}`. -/
theorem Kzero_eq (z w : ℂ) :
    Kzero z w = Kinf z w -
      ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hpi : ((Real.pi⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero Real.pi_ne_zero
  rw [Kzero, Kinf_zero_right, Kinf_zero_left, Kinf_diag]
  congr 1
  field_simp
  push_cast
  ring

/-- **(Cor. 2.4(c), Schur complement)** `det[K(c_i,c_j)] = K(0,0) · det[K⁽⁰⁾(q_i,q_j)]` for
`c = (0, q₁, …, q_k)`, i.e. `ρ_{k+1}(0,q) = ρ · det[K⁽⁰⁾(q_i,q_j)]`. -/
theorem det_Kinf_cons_zero_eq_schur (k : ℕ) (q : Fin k → ℂ) :
    (Matrix.of fun i j => Kinf ((Fin.cons 0 q : Fin (k + 1) → ℂ) i)
        ((Fin.cons 0 q : Fin (k + 1) → ℂ) j)).det =
      ((Real.pi⁻¹ : ℝ) : ℂ) * (Matrix.of fun i j => Kzero (q i) (q j)).det := by
  let e : Fin k ⊕ PUnit.{1} ≃ Fin (k + 1) :=
    (Equiv.optionEquivSumPUnit (Fin k)).symm.trans (finSuccEquiv k).symm
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => Kinf (q i) (q j)
  let Bm : Matrix (Fin k) PUnit.{1} ℂ := Matrix.of fun i _ => Kinf (q i) 0
  let Cm : Matrix PUnit.{1} (Fin k) ℂ := Matrix.of fun _ j => Kinf 0 (q j)
  let D : Matrix PUnit.{1} PUnit.{1} ℂ := Matrix.of fun _ _ => Kinf 0 0
  have h00 : Kinf 0 0 ≠ 0 := by
    rw [Kinf_diag]
    exact_mod_cast inv_ne_zero Real.pi_ne_zero
  have hblocks : (Matrix.of fun i j => Kinf ((Fin.cons 0 q : Fin (k + 1) → ℂ) i)
      ((Fin.cons 0 q : Fin (k + 1) → ℂ) j)).submatrix e e = Matrix.fromBlocks A Bm Cm D := by
    ext (i | i) (j | j) <;> simp [e, A, Bm, Cm, D]
  have hdetD : D.det = Kinf 0 0 := Matrix.det_unique D
  have : Invertible D.det := invertibleOfNonzero (by rw [hdetD]; exact h00)
  have : Invertible D := Matrix.invertibleOfDetInvertible D
  have hinv : ⅟D = Matrix.of fun _ _ => (Kinf 0 0)⁻¹ := by
    refine invOf_eq_right_inv ?_
    ext i j
    simp [D, Matrix.mul_apply, h00]
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks₂₂, hdetD, Kinf_diag,
    hinv]
  congr 2
  ext i j
  simp [A, Bm, Cm, Kzero, Matrix.mul_apply, div_eq_mul_inv]
  ring

/-- `K⁽⁰⁾(z,z) = π⁻¹(1 − e^{−|z|²})`. -/
theorem Kzero_diag (z : ℂ) :
    Kzero z z = ((Real.pi⁻¹ * (1 - Real.exp (-‖z‖ ^ 2)) : ℝ) : ℂ) := by
  have he : Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Kzero_eq, Kinf_diag, mul_assoc Real.pi⁻¹, he]
  push_cast
  ring

/-- **(Cor. 2.4(c), residual intensity)** `ρ₂(0,z)/ρ = (1 − e^{−|z|²})/π`. -/
theorem rootedDensity_one (q : Fin 1 → ℂ) :
    rootedDensity 1 q = ENNReal.ofReal ((1 - Real.exp (-‖q 0‖ ^ 2)) / Real.pi) := by
  rw [rootedDensity, ginibreDensity, det_Kinf_cons_zero_eq_schur, Matrix.det_unique]
  simp only [Matrix.of_apply, Kzero_diag]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  field_simp
  rfl

/-! ## (d) Local mass of the pointed measure `ν♯` -/

/-- Expected number of points of `ν` in a Borel set: the residual intensity. -/
theorem lintegral_palmLaw_count {B : Set ℂ} (hB : MeasurableSet B) :
    ∫⁻ η, η.toMeasure B ∂palmLaw =
      ∫⁻ z in B, ENNReal.ofReal ((1 - Real.exp (-‖z‖ ^ 2)) / Real.pi) := by
  let G : (Fin 1 → ℂ) → ℝ≥0∞ := fun q => B.indicator 1 (q 0)
  have hG : Measurable G := (measurable_one.indicator hB).comp (measurable_pi_apply 0)
  have hcount (η : Conf) : ∑' ι : Fin 1 ↪ Occ η, G (tuple η ι) = η.toMeasure B := by
    rw [← lintegral_indicator_one hB, lintegral_eq_tsum_occ, ← (embOneEquiv η).tsum_eq]
    rfl
  have h := lintegral_palmLaw_ordered 1 hG
  simp_rw [hcount] at h
  rw [h, ← lintegral_indicator hB]
  have hmp := (volume_preserving_funUnique (Fin 1) ℂ)
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
  refine lintegral_congr fun q => ?_
  rw [rootedDensity_one]
  by_cases hq : q 0 ∈ B
  · simp [G, hq, MeasurableEquiv.funUnique]
  · simp [G, hq, MeasurableEquiv.funUnique]

/-- `ν♯(Conf × B) = ∫_B (1 − e^{−|z|²})/π dz`. -/
theorem palmMarked_univ_prod {B : Set ℂ} (hB : MeasurableSet B) :
    GinibrePalmRot.palmMarked (univ ×ˢ B) =
      ∫⁻ z in B, ENNReal.ofReal ((1 - Real.exp (-‖z‖ ^ 2)) / Real.pi) := by
  rw [GinibrePalmRot.palmMarked, Measure.compProd_apply_prod MeasurableSet.univ hB,
    Measure.restrict_univ, ← lintegral_palmLaw_count hB]
  rfl

/-- **(Cor. 2.4, local pointed-mass bound)** `ν♯(Conf × B) ≤ ρ |B|`. -/
theorem palmMarked_univ_prod_le {B : Set ℂ} (hB : MeasurableSet B) :
    GinibrePalmRot.palmMarked (univ ×ˢ B) ≤ ENNReal.ofReal Real.pi⁻¹ * volume B := by
  rw [palmMarked_univ_prod hB, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun z _ => ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_mul_inv]
  have : 0 < Real.exp (-‖z‖ ^ 2) := Real.exp_pos _
  have : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  nlinarith

end
end GinibrePalm.PalmCorollary
