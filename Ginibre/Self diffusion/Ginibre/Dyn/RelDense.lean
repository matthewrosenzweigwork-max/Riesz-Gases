import Ginibre.Dyn.UnmarkedDense
import Ginibre.Static.DS0
import Ginibre.Core.Transfer
import Ginibre.Limit.Determine




namespace Ginibre.Dyn.RelDense

open Filter MeasureTheory ProbabilityTheory Set Function Bornology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibreLimit
open GinibrePalm GinibrePalm.PalmCorollary Ginibre.Dyn.UnmarkedCore Ginibre.Limit.Determine
open scoped ContDiff ENNReal Topology CompactlySupported

noncomputable section

/-- The finite-energy relative core: `g ∈ D0 ν` with square-integrable common derivative. -/
def RelativeD0 (g : Conf → ℝ) : Prop :=
  g ∈ UnmarkedCore.D0 palmLaw ∧ MemLp (GinInst.kin.D g) 2 palmLaw

/-- A6′(ii): density of the raw finite-energy core values. -/
def RelativeCoreDense : Prop :=
  Dense (Prod.fst '' (coreGraph palmLaw GinInst.νs kinD Csector :
    Set (H3 palmLaw GinInst.νs)))

/-! ## Palm count moments -/

private theorem occIn_count' (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S) :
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

private theorem finite_occIn' (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : IsBounded S) : Finite {u : Occ ξ // u.1 ∈ S} := by
  apply ENat.card_lt_top.mp
  have h := ξ.lt_top_of_bounded hb
  rw [← occIn_count' ξ hS] at h
  exact_mod_cast h

private theorem card_occIn' (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : IsBounded S) [Fintype {u : Occ ξ // u.1 ∈ S}] :
    Fintype.card {u : Occ ξ // u.1 ∈ S} = countNat S ξ := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [countNat_cast hS hb ξ, ← occIn_count' ξ hS, ENat.card_eq_coe_fintype_card]
  rfl

private def winEmb' (ξ : Conf) (S : Set ℂ) (k : ℕ) :
    {e : Fin k ↪ Occ ξ // ∀ j, tuple ξ e j ∈ S} ≃ (Fin k ↪ {u : Occ ξ // u.1 ∈ S}) where
  toFun e := ⟨fun i => ⟨e.1 i, e.2 i⟩, fun _ _ h => e.1.injective (congrArg Subtype.val h)⟩
  invFun e := ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).2⟩
  left_inv _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv _ := Function.Embedding.ext fun _ => rfl

/-- Ordered `k`-tuples of distinct occurrences in a bounded window: the falling factorial. -/
theorem occSum_pi_indicator (ξ : Conf) (k : ℕ) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : IsBounded S) :
    (∑' ι : Fin k ↪ Occ ξ, (univ.pi fun _ : Fin k => S).indicator 1 (tuple ξ ι)) =
      ((countNat S ξ).descFactorial k : ℝ≥0∞) := by
  classical
  have : Finite {u : Occ ξ // u.1 ∈ S} := finite_occIn' ξ hS hb
  let _ : Fintype {u : Occ ξ // u.1 ∈ S} := Fintype.ofFinite _
  let E := winEmb' ξ S k
  let _ : Fintype {e : Fin k ↪ Occ ξ // ∀ j, tuple ξ e j ∈ S} := Fintype.ofEquiv _ E.symm
  let W : Set (Fin k ↪ Occ ξ) := {ι | ∀ j, tuple ξ ι j ∈ S}
  have he (ι : Fin k ↪ Occ ξ) :
      (univ.pi fun _ : Fin k => S).indicator (1 : (Fin k → ℂ) → ℝ≥0∞) (tuple ξ ι) =
        W.indicator (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞) ι := by
    simp only [Set.indicator, Set.mem_univ_pi, W, mem_ofPred_eq, Pi.one_apply]
  calc
    _ = ∑' ι, W.indicator (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞) ι := tsum_congr he
    _ = ∑' _ : {e : Fin k ↪ Occ ξ // ∀ j, tuple ξ e j ∈ S}, (1 : ℝ≥0∞) :=
      (tsum_subtype W (1 : (Fin k ↪ Occ ξ) → ℝ≥0∞)).symm
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, nsmul_one, Finset.card_univ, Fintype.card_congr E,
        Fintype.card_embedding_eq, Fintype.card_fin, card_occIn' ξ hS hb]

/-- The rooted ordered factorial bound `E_ν (N_S)_k ≤ ρ^k |S|^k`. -/
theorem lintegral_palmLaw_descFactorial_le (k : ℕ) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : IsBounded S) :
    ∫⁻ η, ((countNat S η).descFactorial k : ℝ≥0∞) ∂palmLaw ≤
      ENNReal.ofReal (Real.pi⁻¹ ^ k) * volume S ^ k := by
  have hP : MeasurableSet (univ.pi fun _ : Fin k => S) := MeasurableSet.univ_pi fun _ => hS
  have hG : Measurable ((univ.pi fun _ : Fin k => S).indicator (1 : (Fin k → ℂ) → ℝ≥0∞)) :=
    measurable_one.indicator hP
  have h := lintegral_palmLaw_ordered k hG
  simp_rw [occSum_pi_indicator _ k hS hb] at h
  rw [h]
  calc
    _ ≤ ∫⁻ q, (univ.pi fun _ : Fin k => S).indicator 1 q * ENNReal.ofReal (Real.pi⁻¹ ^ k) :=
      lintegral_mono fun q => mul_le_mul_right (rootedDensity_le k q) _
    _ = _ := by
      rw [lintegral_mul_const _ hG, lintegral_indicator_one hP, volume_pi_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private theorem count_eq_countNat {S : Set ℂ} (hS : MeasurableSet S) (hb : IsBounded S)
    (η : Conf) : η.toMeasure S = (countNat S η : ℝ≥0∞) := (countNat_cast hS hb η).symm

/-- First Palm count moment: `E_ν N_S ≤ ρ |S|`. -/
theorem palm_count_first_le {S : Set ℂ} (hS : MeasurableSet S) (hb : IsBounded S) :
    ∫⁻ η, η.toMeasure S ∂palmLaw ≤ ENNReal.ofReal Real.pi⁻¹ * volume S := by
  have h := lintegral_palmLaw_descFactorial_le 1 hS hb
  simp only [pow_one, Nat.descFactorial_one] at h
  simp_rw [count_eq_countNat hS hb]
  exact h

/-- Second Palm count moment: `E_ν N_S² ≤ ρ |S| + ρ² |S|²`. -/
theorem palm_count_second_le {S : Set ℂ} (hS : MeasurableSet S) (hb : IsBounded S) :
    ∫⁻ η, η.toMeasure S ^ 2 ∂palmLaw ≤
      ENNReal.ofReal Real.pi⁻¹ * volume S + ENNReal.ofReal (Real.pi⁻¹ ^ 2) * volume S ^ 2 := by
  have hsplit (n : ℕ) : ((n : ℝ≥0∞)) ^ 2 =
      ((n.descFactorial 1 : ℕ) : ℝ≥0∞) + ((n.descFactorial 2 : ℕ) : ℝ≥0∞) := by
    have : n ^ 2 = n.descFactorial 1 + n.descFactorial 2 := by
      rcases n with _ | n
      · simp
      · simp [Nat.descFactorial_succ]; ring
    exact_mod_cast this
  have hm (k : ℕ) : Measurable fun η : Conf => ((countNat S η).descFactorial k : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ => ((n.descFactorial k : ℕ) : ℝ≥0∞))).comp
      (measurable_countNat hS)
  simp_rw [count_eq_countNat hS hb, hsplit]
  rw [lintegral_add_left (hm 1)]
  have h1 := lintegral_palmLaw_descFactorial_le 1 hS hb
  have h2 := lintegral_palmLaw_descFactorial_le 2 hS hb
  rw [pow_one, pow_one] at h1
  exact add_le_add h1 h2

/-- A6a: the Palm counts are integrable and square integrable. -/
theorem palm_count_moments {K : Set ℂ} (hK : MeasurableSet K) (hb : IsBounded K) :
    Integrable (fun η : Conf => (η.toMeasure K).toReal) palmLaw ∧
      MemLp (fun η : Conf => (η.toMeasure K).toReal) 2 palmLaw := by
  have hm : Measurable fun η : Conf => η.toMeasure K := measurable_count hK
  have hv : volume K ≠ ⊤ := hb.measure_lt_top.ne
  have h1 : ∫⁻ η, η.toMeasure K ∂palmLaw ≠ ⊤ :=
    ((palm_count_first_le hK hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.lt_top)).ne
  have h2 : ∫⁻ η, η.toMeasure K ^ 2 ∂palmLaw ≠ ⊤ :=
    ((palm_count_second_le hK hb).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hv.lt_top)⟩)).ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable h1, ?_⟩
  rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
  have he : (fun η : Conf => (η.toMeasure K).toReal ^ 2) =
      fun η => (η.toMeasure K ^ 2).toReal := by
    funext η; rw [ENNReal.toReal_pow]
  rw [he]
  exact integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable h2

/-! ## Bounded smooth cylinders with bounded derivative -/

section Cylinder

variable {ι : Type*} [Fintype ι]

/-- The vector of smooth statistics of a finite family of tests. -/
def statVec (ψ : ι → UnmarkedDense.Test) (η : Conf) : ι → ℝ := fun j => η.stat (ψ j).1

/-- The union of the supports of the tests: a compact window. -/
def window (ψ : ι → UnmarkedDense.Test) : Set ℂ := ⋃ j, tsupport ((ψ j).1 : ℂ → ℝ)

theorem isCompact_window (ψ : ι → UnmarkedDense.Test) : IsCompact (window ψ) :=
  isCompact_iUnion fun j => (ψ j).1.hasCompactSupport

private theorem stat_isLocal (h : UnmarkedDense.Test) {R : ℝ}
    (hR : tsupport (h.1 : ℂ → ℝ) ⊆ Metric.ball 0 R) : IsLocal R (fun ξ : Conf => ξ.stat h.1) := by
  intro η ξ he
  have hz : ∀ z ∉ Metric.ball (0 : ℂ) R, h.1 z = 0 :=
    fun z hz => notMem_support.mp fun hs => hz (hR (subset_tsupport _ hs))
  change (∫ z, h.1 z ∂η.toMeasure) = ∫ z, h.1 z ∂ξ.toMeasure
  calc
    _ = ∫ z in Metric.ball (0 : ℂ) R, h.1 z ∂η.toMeasure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ z in Metric.ball (0 : ℂ) R, h.1 z ∂ξ.toMeasure := by rw [he]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hz

/-- Smooth cylinders lie in the sector core. -/
theorem cylinder_mem_Csector (ψ : ι → UnmarkedDense.Test) {Φ : (ι → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) : (fun η => Φ (statVec ψ η)) ∈ Csector := by
  obtain ⟨R, hR⟩ := (isCompact_window ψ).isBounded.subset_ball (0 : ℂ)
  refine ⟨hΦ.continuous.measurable.comp
      (measurable_pi_iff.2 fun j => measurable_stat (ψ j).1), ⟨R, ?_⟩, ?_⟩
  · intro ξ ξ' he
    exact congrArg Φ (funext fun j =>
      stat_isLocal (ψ j) ((subset_iUnion (fun j => tsupport ((ψ j).1 : ℂ → ℝ)) j).trans hR)
        ξ ξ' he)
  · intro n
    change ContDiff ℝ ∞ fun x : Fin n → ℂ => Φ (fun j => (ofTuple x).stat (ψ j).1)
    simp_rw [stat_ofTuple]
    exact hΦ.comp (contDiff_pi.2 fun j =>
      ContDiff.sum fun i _ => (ψ j).2.comp (contDiff_apply ℝ ℂ i))

omit [Fintype ι] in
private theorem statVec_move (ψ : ι → UnmarkedDense.Test) (p : Conf × ℂ) (a : ℂ) :
    statVec ψ (GinInst.kin.move p a) =
      fun j => (eraseAt p.1 p.2).stat (ψ j).1 + (ψ j).1 (p.2 + a) := by
  funext j
  change (∫ z, (ψ j).1 z ∂((eraseAt p.1 p.2).toMeasure + Measure.dirac (p.2 + a))) =
    (∫ z, (ψ j).1 z ∂(eraseAt p.1 p.2).toMeasure) + (ψ j).1 (p.2 + a)
  rw [integral_add_measure (f := (ψ j).1) ((eraseAt p.1 p.2).integrable (ψ j).1)
    (integrable_dirac (by simp)), integral_dirac]

/-- The pointwise gradient weight `z ↦ Σ_j ‖dψ_j(z)‖`. -/
def gradWeight (ψ : ι → UnmarkedDense.Test) (z : ℂ) : ℝ :=
  ∑ j, ‖fderiv ℝ ((ψ j).1 : ℂ → ℝ) z‖

private theorem gradWeight_eq_zero (ψ : ι → UnmarkedDense.Test) {z : ℂ} (hz : z ∉ window ψ) :
    gradWeight ψ z = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : z ∉ tsupport ((ψ j).1 : ℂ → ℝ) := fun h => hz (mem_iUnion.2 ⟨j, h⟩)
  have : fderiv ℝ ((ψ j).1 : ℂ → ℝ) z = 0 :=
    notMem_support.mp fun h => hj (support_fderiv_subset ℝ h)
  rw [this, norm_zero]

private theorem exists_gradWeight_bound (ψ : ι → UnmarkedDense.Test) :
    ∃ B, 0 ≤ B ∧ ∀ z, gradWeight ψ z ≤ B * (window ψ).indicator 1 z := by
  have hc : Continuous (gradWeight ψ) :=
    continuous_finsetSum _ fun j _ => ((ψ j).2.continuous_fderiv (by simp)).norm
  have hs : HasCompactSupport (gradWeight ψ) :=
    HasCompactSupport.intro (isCompact_window ψ) fun z hz => gradWeight_eq_zero ψ hz
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B, hB0, fun z => ?_⟩
  by_cases hz : z ∈ window ψ
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    exact (le_abs_self _).trans (hB z)
  · rw [gradWeight_eq_zero ψ hz, indicator_of_notMem hz, mul_zero]

private theorem norm_grad_cylinder_le (ψ : ι → UnmarkedDense.Test) {Φ : (ι → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {M : ℝ} (hM : ∀ v, ‖fderiv ℝ Φ v‖ ≤ M) (p : Conf × ℂ) :
    ‖GinInst.kin.grad (fun η => Φ (statVec ψ η)) p‖ ≤ M * gradWeight ψ p.2 := by
  let L : ℂ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun j => fderiv ℝ ((ψ j).1 : ℂ → ℝ) p.2
  have hs : HasFDerivAt (fun a : ℂ => statVec ψ (GinInst.kin.move p a)) L 0 := by
    have he : (fun a : ℂ => statVec ψ (GinInst.kin.move p a)) =
        fun a j => (eraseAt p.1 p.2).stat (ψ j).1 + (ψ j).1 (p.2 + a) :=
      funext fun a => statVec_move ψ p a
    rw [he]
    refine hasFDerivAt_pi.2 fun j => ?_
    have hg : HasFDerivAt ((ψ j).1 : ℂ → ℝ) (fderiv ℝ ((ψ j).1 : ℂ → ℝ) p.2) (p.2 + 0) := by
      simpa using ((ψ j).2.differentiable (by simp) p.2).hasFDerivAt
    simpa [Function.comp_def] using
      (hg.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add p.2)).const_add
        ((eraseAt p.1 p.2).stat (ψ j).1)
  have hc := ((hΦ.differentiable (by simp) _).hasFDerivAt).comp (0 : ℂ) hs
  have hL : ‖L‖ ≤ gradWeight ψ p.2 := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg v))).2 fun j => ?_
    change ‖fderiv ℝ ((ψ j).1 : ℂ → ℝ) p.2 v‖ ≤ _
    refine ((fderiv ℝ ((ψ j).1 : ℂ → ℝ) p.2).le_opNorm v).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => ‖fderiv ℝ ((ψ j).1 : ℂ → ℝ) p.2‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold Kinematics.grad gradient
  rw [LinearIsometryEquiv.norm_map]
  change ‖fderiv ℝ (Φ ∘ fun a : ℂ => statVec ψ (GinInst.kin.move p a)) 0‖ ≤ _
  rw [hc.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM _) hL (norm_nonneg _) hM0)

private theorem sum_indicator_le_count (η : Conf) {K : Set ℂ} (hK : MeasurableSet K)
    (hb : IsBounded K) (s : Finset (Occ η)) :
    ∑ u ∈ s, K.indicator (1 : ℂ → ℝ) u.1 ≤ (η.toMeasure K).toReal := by
  have he : ∑ u ∈ s, K.indicator (1 : ℂ → ℝ) u.1 =
      (∑ u ∈ s, K.indicator (1 : ℂ → ℝ≥0∞) u.1).toReal := by
    rw [ENNReal.toReal_sum fun u _ => by by_cases h : u.1 ∈ K <;> simp [h]]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u.1 ∈ K <;> simp [h]
  rw [he]
  refine ENNReal.toReal_mono (η.lt_top_of_bounded hb).ne ?_
  calc
    _ ≤ ∑' u : Occ η, K.indicator (1 : ℂ → ℝ≥0∞) u.1 := ENNReal.sum_le_tsum s
    _ = _ := by rw [← lintegral_eq_tsum_occ, lintegral_indicator_one hK]

/-- A6a, general finite index set. -/
theorem relativeD0_cylinder' (ψ : ι → UnmarkedDense.Test) (Φ : (ι → ℝ) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hv : ∃ M, ∀ v, ‖Φ v‖ ≤ M) (hd : ∃ M, ∀ v, ‖fderiv ℝ Φ v‖ ≤ M) :
    RelativeD0 (fun η => Φ (statVec ψ η)) := by
  obtain ⟨M0, hM0⟩ := hv
  obtain ⟨M, hM⟩ := hd
  obtain ⟨B, hB0, hB⟩ := exists_gradWeight_bound ψ
  have hM0' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg := cylinder_mem_Csector ψ hΦ
  let K := window ψ
  have hKc : IsCompact K := isCompact_window ψ
  have hK : MeasurableSet K := hKc.isClosed.measurableSet
  have hgrad (p : Conf × ℂ) :
      ‖GinInst.kin.grad (fun η => Φ (statVec ψ η)) p‖ ≤ (M * B) * K.indicator 1 p.2 := by
    rw [mul_assoc]
    exact (norm_grad_cylinder_le ψ hΦ hM p).trans (mul_le_mul_of_nonneg_left (hB _) hM0')
  refine ⟨⟨hg, (memLp_const M0).of_le hg.1.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (hM0 _).trans (le_abs_self M0)), ?_⟩, ?_⟩
  · have hfin : particleMeasure palmLaw (univ ×ˢ K) ≠ ⊤ := by
      rw [particleMeasure, Measure.compProd_apply_prod MeasurableSet.univ hK,
        Measure.restrict_univ]
      exact ((palm_count_first_le hK hKc.isBounded).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.isBounded.measure_lt_top)).ne
    refine (memLp_indicator_const 2 (MeasurableSet.univ.prod hK) (M * B) (Or.inr hfin)).of_le
      (particleGrad_measurable hg).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    refine (hgrad p).trans ?_
    by_cases hp : p.2 ∈ K
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ univ ×ˢ K from ⟨mem_univ _, hp⟩)]
      simp only [Pi.one_apply, mul_one]
      exact le_abs_self _
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ univ ×ˢ K from fun h => hp h.2)]
      simp
  · have hmeas : AEStronglyMeasurable (GinInst.kin.D fun η => Φ (statVec ψ η)) palmLaw :=
      (measurable_D_kinD (Csector_subset_Cdist hg)).aestronglyMeasurable.congr
        (kinD_trial_ae_eq (fun η => Φ (statVec ψ η))).2.1
    refine (((palm_count_moments hK hKc.isBounded).2.const_mul (M * B))).of_le hmeas
      (Eventually.of_forall fun η => ?_)
    obtain ⟨s, -, hD⟩ := CoreSum.coreSum_Csector hg η
    rw [hD]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ u ∈ s, (M * B) * K.indicator (1 : ℂ → ℝ) u.1 :=
        Finset.sum_le_sum fun u _ => hgrad (η, u.1)
      _ = (M * B) * ∑ u ∈ s, K.indicator (1 : ℂ → ℝ) u.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ (M * B) * (η.toMeasure K).toReal :=
        mul_le_mul_of_nonneg_left (sum_indicator_le_count η hK hKc.isBounded s)
          (mul_nonneg hM0' hB0)
      _ ≤ _ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _

end Cylinder

/-- A6a: bounded smooth cylinders with bounded derivative are in the finite-energy
relative core. -/
theorem relativeD0_cylinder {k : ℕ} (ψ : Fin k → UnmarkedDense.Test) (Φ : (Fin k → ℝ) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hv : ∃ M, ∀ v, ‖Φ v‖ ≤ M) (hd : ∃ M, ∀ v, ‖fderiv ℝ Φ v‖ ≤ M) :
    RelativeD0 (fun η => Φ (fun j => η.stat (ψ j).1)) :=
  relativeD0_cylinder' ψ Φ hΦ hv hd

/-! ## Density of the finite-energy core values -/

/-- A finite-energy relative core function gives a raw triple of the `Csector` graph. -/
theorem value_mem_coreGraph {g : Conf → ℝ} (hg : RelativeD0 g) :
    hg.1.2.1.toLp g ∈ Prod.fst '' (coreGraph palmLaw GinInst.νs kinD Csector :
      Set (H3 palmLaw GinInst.νs)) := by
  obtain ⟨_, hD, hgr⟩ := kinD_trial_ae_eq g
  have hD' : MemLp (kinD.D g) 2 palmLaw := hg.2.ae_eq hD.symm
  have hgr' : MemLp (kinD.grad g) 2 GinInst.νs := by
    have h : MemLp (GinInst.kin.grad g) 2 GinInst.νs := hg.1.2.2
    exact h.ae_eq hgr.symm
  refine ⟨(hg.1.2.1.toLp g, hD'.toLp _, hgr'.toLp _), ⟨kinD.trialOf g, ⟨g, hg.1.1, rfl⟩,
    hg.1.2.1.coeFn_toLp, hD'.coeFn_toLp, hgr'.coeFn_toLp⟩, rfl⟩

private def realIntervals' : Set (Set ℝ) :=
  {s | ∃ a b : ℚ, (a : ℝ) < (b : ℝ) ∧ Ioo (a : ℝ) (b : ℝ) = s}

private theorem generateFrom_realIntervals' :
    MeasurableSpace.generateFrom realIntervals' = (inferInstance : MeasurableSpace ℝ) := by
  rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
  congr 1
  ext s
  simp [realIntervals', eq_comm]

private def intervalEvents' {ι : Type*} (f : ι → UnmarkedDense.Test) (i : ι) : Set (Set Conf) :=
  (fun s => (fun ξ : Conf => ξ.stat (f i).1) ⁻¹' s) '' realIntervals'

private def statCylinders {ι : Type*} (f : ι → UnmarkedDense.Test) : Set (Set Conf) :=
  piiUnionInter (intervalEvents' f) univ

private theorem isPiSystem_statCylinders {ι : Type*} (f : ι → UnmarkedDense.Test) :
    IsPiSystem (statCylinders f) :=
  isPiSystem_piiUnionInter _ (fun i =>
    (isPiSystem_Ioo ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).comap (fun ξ : Conf => ξ.stat (f i).1)) _

private theorem measurableSet_statCylinder {ι : Type*} {f : ι → UnmarkedDense.Test}
    {E : Set Conf} (hE : E ∈ statCylinders f) : MeasurableSet E := by
  obtain ⟨s, _, A, hA, rfl⟩ := hE
  refine s.measurableSet_biInter fun i hi => ?_
  obtain ⟨_, ⟨a, b, _, rfl⟩, he⟩ := hA i hi
  rw [← he]
  exact (measurable_stat (f i).1) measurableSet_Ioo

private theorem univ_mem_statCylinders {ι : Type*} (f : ι → UnmarkedDense.Test) :
    univ ∈ statCylinders f := by
  refine ⟨∅, subset_univ _, fun _ => univ, by simp, ?_⟩
  simp

private theorem generateFrom_statCylinders {ι : Type*} [Countable ι] (f : ι → UnmarkedDense.Test)
    (hf : Function.Injective (fun ξ : Conf => fun i => ξ.stat (f i).1)) :
    (inferInstance : MeasurableSpace Conf) = MeasurableSpace.generateFrom (statCylinders f) := by
  let S : Conf → ι → ℝ := fun ξ i => ξ.stat (f i).1
  have hm : Measurable S := measurable_pi_iff.2 fun i => measurable_stat (f i).1
  have he := (hm.measurableEmbedding hf).comap_eq
  have hgen (i : ι) :
      MeasurableSpace.comap (fun ξ : Conf => ξ.stat (f i).1) inferInstance =
        MeasurableSpace.generateFrom (intervalEvents' f i) := by
    rw [← generateFrom_realIntervals', MeasurableSpace.comap_generateFrom]
    rfl
  have he' : (inferInstance : MeasurableSpace Conf) =
      ⨆ i, MeasurableSpace.generateFrom (intervalEvents' f i) := by
    rw [← he]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup_congr fun i => hgen i
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ => measurableSet_statCylinder)
  rw [he']
  exact iSup_le fun i => le_generateFrom_piiUnionInter univ (mem_univ i)

private theorem exists_interval_bumps' (a b : ℝ) :
    ∃ B : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (B n)) ∧
      (∀ n, HasCompactSupport (B n)) ∧ (∀ n x, B n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, (fun n => B n x) =ᶠ[atTop] fun _ => (Ioo a b).indicator 1 x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K n := Icc (a + r n) (b - r n)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hK (n : ℕ) : K n ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1, hr n], by linarith [hx.2, hr n]⟩
  choose B hB hR hS h1 using fun n => exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioo : IsOpen (Ioo a b)) isClosed_Icc (hK n)
  refine ⟨B, hB, ?_, fun n x => hR n ⟨x, rfl⟩, fun x => ?_⟩
  · intro n
    apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    intro x hx
    exact notMem_support.mp (by rw [hS n]; exact fun hh => hx (Ioo_subset_Icc_self hh))
  by_cases hx : x ∈ Ioo a b
  · have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually_lt_const (show 0 < x - a by linarith [hx.1]),
        ht.eventually_lt_const (show 0 < b - x by linarith [hx.2])] with n hna hnb
    have hh : x ∈ K n := ⟨by linarith, by linarith⟩
    rw [(h1 n x).mp hh, indicator_of_mem hx]
    rfl
  · exact Eventually.of_forall fun n => by
      rw [indicator_of_notMem hx]
      exact notMem_support.mp (by rwa [hS n])

/-- A product of compactly supported smooth one-variable bumps is a bounded smooth function
with bounded derivative. -/
private theorem prod_bumps_props {ι : Type*} [Fintype ι] (B : ι → ℝ → ℝ)
    (hd : ∀ i, ContDiff ℝ ∞ (B i)) (hc : ∀ i, HasCompactSupport (B i))
    (hb : ∀ i x, B i x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun v : ι → ℝ => ∏ i, B i (v i)) ∧
      (∃ M, ∀ v : ι → ℝ, ‖∏ i, B i (v i)‖ ≤ M) ∧
      ∃ M, ∀ v : ι → ℝ, ‖fderiv ℝ (fun v : ι → ℝ => ∏ i, B i (v i)) v‖ ≤ M := by
  classical
  have hΦ : ContDiff ℝ ∞ (fun v : ι → ℝ => ∏ i, B i (v i)) :=
    contDiff_prod fun i _ => (hd i).comp (contDiff_apply ℝ ℝ i)
  have hcs : HasCompactSupport (fun v : ι → ℝ => ∏ i, B i (v i)) := by
    apply HasCompactSupport.intro (isCompact_univ_pi fun i => hc i)
    intro v hv
    obtain ⟨i, hi⟩ : ∃ i, v i ∉ tsupport (B i) := by
      by_contra h
      push Not at h
      exact hv (Set.mem_univ_pi.2 h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
  refine ⟨hΦ, ⟨1, fun v => ?_⟩, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      abs_le.2 ⟨by linarith [(hb i (v i)).1], (hb i (v i)).2⟩
  · obtain ⟨M, hM⟩ := hcs.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
      (hΦ.continuous_fderiv (by simp))
    exact ⟨M, hM⟩

private theorem exists_statCylinder_approx {ι : Type*} {f : ι → UnmarkedDense.Test} {E : Set Conf}
    (hE : E ∈ statCylinders f) :
    ∃ F : ℕ → Conf → ℝ, (∀ n, RelativeD0 (F n)) ∧ (∀ n ξ, ‖F n ξ‖ ≤ 1) ∧
      ∀ ξ, (fun n => F n ξ) =ᶠ[atTop] fun _ => E.indicator 1 ξ := by
  classical
  obtain ⟨s, _, A, hA, rfl⟩ := hE
  have hrepr (i : s) :
      ∃ a b : ℚ, A i = (fun ξ : Conf => ξ.stat (f i).1) ⁻¹' Ioo (a : ℝ) (b : ℝ) := by
    obtain ⟨_, ⟨a, b, _, rfl⟩, he⟩ := hA i i.2
    exact ⟨a, b, he.symm⟩
  choose a b hab using hrepr
  choose B hd hc hb hlim using fun i : s => exists_interval_bumps' (a i) (b i)
  let ψ : s → UnmarkedDense.Test := fun i => f i
  let F (n : ℕ) : Conf → ℝ := fun ξ => (fun v : s → ℝ => ∏ i, B i n (v i)) (statVec ψ ξ)
  have hF (n : ℕ) : RelativeD0 (F n) := by
    obtain ⟨h1, h2, h3⟩ := prod_bumps_props (fun i => B i n) (fun i => hd i n) (fun i => hc i n)
      (fun i => hb i n)
    exact relativeD0_cylinder' ψ _ h1 h2 h3
  refine ⟨F, hF, fun n ξ => ?_, fun ξ => ?_⟩
  · change ‖∏ i, B i n (ξ.stat (f i).1)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      abs_le.2 ⟨by linarith [(hb i n (ξ.stat (f i).1)).1], (hb i n (ξ.stat (f i).1)).2⟩
  have he : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset s),
      B i n (ξ.stat (f i).1) = (A i).indicator 1 ξ := by
    rw [eventually_all_finset]
    intro i _
    simpa only [hab i, indicator, mem_preimage, Pi.one_apply, EventuallyEq]
      using hlim i (ξ.stat (f i).1)
  filter_upwards [he] with n hn
  change ∏ i, B i n (ξ.stat (f i).1) = _
  rw [Finset.prod_congr rfl hn]
  by_cases h : ξ ∈ ⋂ i ∈ s, A i
  · rw [indicator_of_mem h]
    apply Finset.prod_eq_one
    intro i _
    rw [indicator_of_mem (mem_iInter.1 (mem_iInter.1 h i) i.2)]
    rfl
  · rw [indicator_of_notMem h]
    have hbad : ∃ i : s, ξ ∉ A i := by
      by_contra! hh
      exact h (mem_iInter.2 fun i => mem_iInter.2 fun hi => hh ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi 1)

private theorem setIntegral_eq_zero_on_statCylinders {ι : Type*} {f : ι → UnmarkedDense.Test}
    (u : Lp ℝ 2 palmLaw)
    (hu : ∀ g : Conf → ℝ, RelativeD0 g → ∫ ξ, u ξ * g ξ ∂palmLaw = 0)
    {E : Set Conf} (hE : E ∈ statCylinders f) : ∫ ξ in E, u ξ ∂palmLaw = 0 := by
  obtain ⟨F, hmem, hB, ht⟩ := exists_statCylinder_approx hE
  have hI := (Lp.memLp u).integrable (by norm_num)
  have hlim : Tendsto (fun n => ∫ ξ, u ξ * F n ξ ∂palmLaw) atTop
      (𝓝 (∫ ξ, E.indicator (fun y => u y) ξ ∂palmLaw)) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖u ξ‖)
    · intro n
      exact (Lp.aestronglyMeasurable u).mul (hmem n).1.2.1.aestronglyMeasurable
    · exact hI.norm
    · intro n
      exact Eventually.of_forall fun ξ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hB n ξ)
    · refine Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
      filter_upwards [ht ξ] with n hn
      rw [hn]
      by_cases hx : ξ ∈ E <;> simp [hx]
  have hzero : Tendsto (fun n => ∫ ξ, u ξ * F n ξ ∂palmLaw) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ ξ, u ξ * F n ξ ∂palmLaw) = 0 := hu (F n) (hmem n)
    simp_rw [he]
    exact tendsto_const_nhds
  rw [← integral_indicator (measurableSet_statCylinder hE)]
  exact tendsto_nhds_unique hlim hzero

/-- A6b: the raw finite-energy relative core values are dense in `L²(ν)`. -/
theorem relative_core_dense : RelativeCoreDense := by
  obtain ⟨T, hT, hinj⟩ := UnmarkedDense.exists_countable_smooth_tests
  have : Countable T := hT.to_subtype
  let f : T → UnmarkedDense.Test := Subtype.val
  let V : Submodule ℝ (Lp ℝ 2 palmLaw) :=
    (graphSubmodule (ν := palmLaw) (νs := GinInst.νs) DS0.isLinearClass_kinD_Csector).map
      (LinearMap.fst ℝ (Lp ℝ 2 palmLaw) (Lp ℂ 2 palmLaw × Lp ℂ 2 GinInst.νs))
  have hV : (V : Set (Lp ℝ 2 palmLaw)) =
      Prod.fst '' (coreGraph palmLaw GinInst.νs kinD Csector : Set (H3 palmLaw GinInst.νs)) :=
    Submodule.map_coe _ _
  have hbot : Vᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    have horth (g : Conf → ℝ) (hg : RelativeD0 g) : ∫ ξ, u ξ * g ξ ∂palmLaw = 0 := by
      have hmem : hg.1.2.1.toLp g ∈ V := by
        rw [← SetLike.mem_coe, hV]
        exact value_mem_coreGraph hg
      have h := (V.mem_orthogonal' u).1 hu _ hmem
      rw [L2.inner_def] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [MemLp.coeFn_toLp hg.1.2.1] with ξ hx
      rw [Real.inner_apply, hx]
    have hi := (Lp.memLp u).integrable (by norm_num)
    have hz (s : Set Conf) (hs : s ∈ statCylinders f) :
        palmLaw.withDensityᵥ (fun x => u x) s = (0 : SignedMeasure Conf) s := by
      rw [withDensityᵥ_apply hi (measurableSet_statCylinder hs), zero_apply]
      exact setIntegral_eq_zero_on_statCylinders u horth hs
    have he : palmLaw.withDensityᵥ (fun x => u x) = (0 : SignedMeasure Conf) :=
      VectorMeasure.ext_of_generateFrom (statCylinders f) hz (generateFrom_statCylinders f hinj)
        (isPiSystem_statCylinders f) (hz univ (univ_mem_statCylinders f))
    apply Lp.ext
    exact (hi.ae_eq_of_withDensityᵥ_eq (integrable_zero Conf ℝ palmLaw)
      (he.trans withDensityᵥ_zero.symm)).trans (Lp.coeFn_zero ℝ 2 palmLaw).symm
  have htop := V.topologicalClosure_eq_top_iff.2 hbot
  unfold RelativeCoreDense
  rw [← hV, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]
  rfl

end

end Ginibre.Dyn.RelDense
