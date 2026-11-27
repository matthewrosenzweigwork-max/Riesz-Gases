import Ginibre.Core.Transfer

/-! The common translation derivative of a local smooth trial is the finite sum of its
single-occurrence derivatives. The sector calculation includes coincident occurrences. -/

namespace Ginibre.Core.CoreSum

open MeasureTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite Ginibre.Static
open GinibrePalm GinibreLimit.Simple
open scoped ENNReal Topology

noncomputable section

private theorem mem_buffer_of_add_mem {R : ℝ} {z a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z + a ∈ Metric.ball (0 : ℂ) R) :
    z ∈ Metric.ball (0 : ℂ) (R + 1) := by
  rw [Metric.mem_ball, dist_zero_right] at ha hz ⊢
  calc
    ‖z‖ = ‖(z + a) - a‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖z + a‖ + ‖a‖ := norm_sub_le _ _
    _ < R + 1 := add_lt_add hz ha

/-- The buffered tuple gives the same translation germ as the full configuration. -/
private theorem eventuallyEq_shift_tuple {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g) (η : Conf)
    {n : ℕ} {w : Fin n → ℂ} (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) = conf w) :
    (fun a : ℂ => g (GinInst.kin.shift a η)) =ᶠ[𝓝 (0 : ℂ)]
      fun a => g (ofTuple (fun j => w j + a)) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  change g (shift a η) = g (ofTuple (fun j => w j + a))
  rw [← shift_ofTuple]
  apply hl
  refine Measure.ext fun s hs => ?_
  have hm : MeasurableSet ((fun z : ℂ => z + a) ⁻¹' (s ∩ Metric.ball 0 R)) :=
    measurable_add_const a (hs.inter measurableSet_ball)
  have hsub : (fun z : ℂ => z + a) ⁻¹' (s ∩ Metric.ball 0 R) ⊆ Metric.ball 0 (R + 1) :=
    fun _ hz => mem_buffer_of_add_mem ha hz.2
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    shift_apply _ _ (hs.inter measurableSet_ball), shift_apply _ _ (hs.inter measurableSet_ball),
    ofTuple_toMeasure, ← hw, Measure.restrict_apply hm, inter_eq_left.mpr hsub]

private theorem one_le_conf_singleton {n : ℕ} (w : Fin n → ℂ) (j : Fin n) :
    1 ≤ conf w {w j} := by
  classical
  rw [conf_apply_eq_card w (measurableSet_singleton _)]
  have h : 1 ≤ (Finset.univ.filter (fun i => w i ∈ ({w j} : Set ℂ))).card :=
    Finset.card_pos.mpr ⟨j, by simp⟩
  exact_mod_cast h

private theorem mem_window_of_tuple {η : Conf} {B : Set ℂ} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict B = conf w) (j : Fin n) : w j ∈ B := by
  by_contra hj
  have he := congrArg (fun μ : Measure ℂ => μ {w j}) hw
  rw [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_notMem hj,
    measure_empty] at he
  have h := one_le_conf_singleton w j
  rw [← he] at h
  exact (not_le_of_gt zero_lt_one) h

private theorem kin_move_toMeasure (η : Conf) (z h : ℂ) :
    (GinInst.kin.move (η, z) h).toMeasure = (eraseAt η z).toMeasure + Measure.dirac (z + h) :=
  rfl

private theorem conf_eq_sum_erase_add {n : ℕ} (w : Fin n → ℂ) (j : Fin n) :
    conf w = (∑ k ∈ Finset.univ.erase j, Measure.dirac (w k)) + Measure.dirac (w j) :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

/-- Moving a buffered slot replaces the same Dirac as the physical move, even at a repeated
position. The full and tuple configurations agree on the buffered window after the move. -/
private theorem move_restrict_eq_tuple {η : Conf} {B : Set ℂ} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict B = conf w) (j : Fin n) (h : ℂ) :
    (GinInst.kin.move (η, w j) h).toMeasure.restrict B =
      (ofTuple (w + Pi.single j h)).toMeasure.restrict B := by
  classical
  have hj := mem_window_of_tuple hw j
  have hcount : 1 ≤ η.toMeasure {w j} := by
    have h := one_le_conf_singleton w j
    rwa [← hw, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hj)] at h
  let μ := ∑ k ∈ Finset.univ.erase j, Measure.dirac (w k)
  have hconf : conf w = μ + Measure.dirac (w j) := conf_eq_sum_erase_add w j
  have herase : (eraseAt η (w j)).toMeasure.restrict B = μ := by
    have he := congrArg (fun ν : Measure ℂ => ν.restrict B) (eraseAt_add η (w j) hcount)
    change η.toMeasure.restrict B =
      ((eraseAt η (w j)).toMeasure + Measure.dirac (w j)).restrict B at he
    rw [hw, hconf, Measure.restrict_add, restrict_dirac, ite_eq_left hj] at he
    have hc := congrArg (fun ν : Measure ℂ => ν - Measure.dirac (w j)) he.symm
    simpa only [Measure.add_sub_cancel] using hc
  let v : Fin n → ℂ := w + Pi.single j h
  have hnew : conf (w + Pi.single j h) = μ + Measure.dirac (w j + h) := by
    change conf v = _
    refine (conf_eq_sum_erase_add v j).trans ?_
    simp only [v, Pi.add_apply, Pi.single_eq_same]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  have hrest : μ.restrict B = μ := by
    rw [← herase, Measure.restrict_restrict_of_subset Subset.rfl]
  rw [kin_move_toMeasure, ofTuple_toMeasure, hnew, Measure.restrict_add, Measure.restrict_add,
    herase, hrest]

/-- An occurrence outside the buffered window has zero gradient. -/
private theorem grad_eq_zero_outside {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g)
    (η : Conf) {z : ℂ} (hz : 1 ≤ η.toMeasure {z}) (hB : z ∉ Metric.ball 0 (R + 1)) :
    GinInst.kin.grad g (η, z) = 0 := by
  classical
  have hzR : z ∉ Metric.ball 0 R :=
    fun hz' => hB (Metric.ball_subset_ball (by linarith) hz')
  have he : (fun h : ℂ => g (GinInst.kin.move (η, z) h)) =ᶠ[𝓝 (0 : ℂ)] fun _ => g η := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with h hh
    have hzh : z + h ∉ Metric.ball 0 R :=
      fun hmem => hB (mem_buffer_of_add_mem hh hmem)
    apply hl
    rw [kin_move_toMeasure]
    conv_rhs => rw [eraseAt_add η z hz]
    simp only [Measure.restrict_add, restrict_dirac, ite_eq_right hzh, ite_eq_right hzR, add_zero]
  simpa [Kinematics.grad] using he.gradient_eq

/-- On the smooth chart, the common translation map is the sum of the single-slot maps. -/
private theorem D_eq_sum_grad_of_tuple {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g) (η : Conf)
    {n : ℕ} {w : Fin n → ℂ} (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) = conf w)
    (hd : DifferentiableAt ℝ (fun v : Fin n → ℂ => g (ofTuple v)) w) :
    GinInst.kin.D g η = ∑ j : Fin n, GinInst.kin.grad g (η, w j) := by
  let Φ := fun v : Fin n → ℂ => g (ofTuple v)
  let F := fderiv ℝ Φ w
  let diag : ℂ →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℂ)
  let single (j : Fin n) : ℂ →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) j
  have hchart (A : ℂ →L[ℝ] (Fin n → ℂ)) :
      HasFDerivAt (fun a : ℂ => Φ (w + A a)) (F.comp A) 0 := by
    have hA : HasFDerivAt (fun a : ℂ => w + A a) A 0 := A.hasFDerivAt.const_add w
    have hΦ : HasFDerivAt Φ F (w + A 0) := by simpa using hd.hasFDerivAt
    exact hΦ.comp 0 hA
  have hD : GinInst.kin.D g η = (InnerProductSpace.toDual ℝ ℂ).symm (F.comp diag) := by
    have he : (fun a : ℂ => g (GinInst.kin.shift a η)) =ᶠ[𝓝 (0 : ℂ)]
        fun a => Φ (w + diag a) :=
      eventuallyEq_shift_tuple hl η hw
    have hf := (hchart diag).congr_of_eventuallyEq he
    unfold Kinematics.D gradient
    rw [hf.fderiv]
  have hgrad (j : Fin n) : GinInst.kin.grad g (η, w j) =
      (InnerProductSpace.toDual ℝ ℂ).symm (F.comp (single j)) := by
    have he : (fun h : ℂ => g (GinInst.kin.move (η, w j) h)) = fun h => Φ (w + single j h) := by
      funext h
      apply hl
      have hr := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 R))
        (move_restrict_eq_tuple hw j h)
      simpa only [single, ContinuousLinearMap.single_apply,
        Measure.restrict_restrict_of_subset (Metric.ball_subset_ball (by linarith : R ≤ R + 1))]
        using hr
    unfold Kinematics.grad gradient
    rw [he, (hchart (single j)).fderiv]
  simp only [hD, hgrad, ← map_sum]
  congr 1
  ext a
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ← map_sum F]
  congr 1
  change (fun _ : Fin n => a) = ∑ j : Fin n, Pi.single j a
  exact (Finset.univ_sum_single (fun _ : Fin n => a)).symm

/-- Enumerate the occurrences in the window using the singleton counts of the representing tuple. -/
private def windowFiberEquiv {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {w : Fin n → ℂ} (hw : η.toMeasure.restrict B = conf w) (z : ℂ) :
    {j : Fin n // w j = z} ≃ {u : {v : Occ η // v.1 ∈ B} // u.1.1 = z} := by
  classical
  by_cases hz : z ∈ B
  · have hc : Fintype.card {j : Fin n // w j = z} = Fintype.card (Fin (mult η z)) := by
      have h := measure_singleton_eq_card η hB hw hz
      rw [← mult_cast] at h
      rw [Fintype.card_subtype, Fintype.card_fin]
      exact_mod_cast h.symm
    refine (Fintype.equivOfCardEq hc).trans ?_
    exact
      { toFun := fun j => ⟨⟨⟨z, j⟩, hz⟩, rfl⟩
        invFun := fun u => u.2 ▸ u.1.1.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨⟨v, j⟩, hv⟩, he⟩
          change v = z at he
          subst v
          rfl }
  · let : IsEmpty {j : Fin n // w j = z} := ⟨fun j => hz (j.2 ▸ mem_window_of_tuple hw j.1)⟩
    let : IsEmpty {u : {v : Occ η // v.1 ∈ B} // u.1.1 = z} := ⟨fun u => hz (u.2 ▸ u.1.2)⟩
    exact Equiv.equivOfIsEmpty _ _

private theorem coreSum_of_tuple {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g) (η : Conf)
    {n : ℕ} {w : Fin n → ℂ} (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) = conf w)
    (hd : DifferentiableAt ℝ (fun v : Fin n → ℂ => g (ofTuple v)) w) :
    ∃ s : Finset (Occ η), (∀ u ∉ s, GinInst.kin.grad g (η, u.1) = 0) ∧
      GinInst.kin.D g η = ∑ u ∈ s, GinInst.kin.grad g (η, u.1) := by
  classical
  let B := Metric.ball (0 : ℂ) (R + 1)
  let e : Fin n ≃ {v : Occ η // v.1 ∈ B} :=
    Equiv.ofFiberEquiv (windowFiberEquiv measurableSet_ball hw)
  have he (j : Fin n) : (e j).1.1 = w j :=
    Equiv.ofFiberEquiv_map (windowFiberEquiv measurableSet_ball hw) j
  let emb : Fin n ↪ Occ η := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨Finset.univ.map emb, ?_, ?_⟩
  · intro u hu
    apply grad_eq_zero_outside hl η (one_le_of_occ η u)
    intro hz
    exact hu (Finset.mem_map.mpr ⟨e.symm ⟨u, hz⟩, Finset.mem_univ _,
      congrArg Subtype.val (e.apply_symm_apply ⟨u, hz⟩)⟩)
  · rw [D_eq_sum_grad_of_tuple hl η hw hd, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by
      change GinInst.kin.grad g (η, w j) = GinInst.kin.grad g (η, (e j).1.1)
      rw [he]

/-- B4 CoreSum for the full sector core. The index set counts occurrences, including repeats. -/
theorem coreSum_Csector {g : Conf → ℝ} (hg : g ∈ Csector) (η : Conf) :
    ∃ s : Finset (Occ η), (∀ u ∉ s, GinInst.kin.grad g (η, u.1) = 0) ∧
      GinInst.kin.D g η = ∑ u ∈ s, GinInst.kin.grad g (η, u.1) := by
  obtain ⟨R, hl⟩ := hg.2.1
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict η 0 (R + 1)
  exact coreSum_of_tuple hl η hw ((hg.2.2 n).differentiable (by simp) w)

/-- The occurrence sum on the sector core is the common translation derivative. -/
theorem D_eq_tsum_grad_Csector {g : Conf → ℝ} (hg : g ∈ Csector) (η : Conf) :
    GinInst.kin.D g η = ∑' u : Occ η, GinInst.kin.grad g (η, u.1) := by
  obtain ⟨s, hz, hD⟩ := coreSum_Csector hg η
  rw [tsum_eq_sum hz]
  exact hD

/-- B4 CoreSum for the distinct core at a simple configuration, using the guarded kinematics. -/
theorem coreSum_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) {η : Conf} (hη : simple η) :
    ∃ s : Finset (Occ η), (∀ u ∉ s, kinD.grad g (η, u.1) = 0) ∧
      kinD.D g η = ∑ u ∈ s, kinD.grad g (η, u.1) := by
  obtain ⟨R, hl⟩ := hg.2.1
  obtain ⟨n, w, hi, hw⟩ := exists_injective_tuple_restrict hη 0 (R + 1)
  have hd := (hg.2.2 n).contDiffAt ((isOpen_injective n).mem_nhds hi)
  simpa only [kinD_D_eq_of_simple g hη, kinD_grad_eq_of_simple g (p := (η, _)) hη] using
    coreSum_of_tuple hl η hw (hd.differentiableAt (by simp))

/-- The occurrence sum on the distinct core is the guarded common translation derivative. -/
theorem D_eq_tsum_grad_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) {η : Conf} (hη : simple η) :
    kinD.D g η = ∑' u : Occ η, kinD.grad g (η, u.1) := by
  obtain ⟨s, hz, hD⟩ := coreSum_Cdist hg hη
  rw [tsum_eq_sum hz]
  exact hD

end

end Ginibre.Core.CoreSum
