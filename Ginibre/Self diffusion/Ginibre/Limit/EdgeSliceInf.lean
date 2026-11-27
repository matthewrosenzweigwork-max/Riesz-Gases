import Ginibre.Core.SliceEnergy
import Ginibre.Limit.QImage
import Ginibre.Limit.RecountInf

/-! The infinite-volume three-mark slice on the distinct core. Locality gives a smooth
finite-dimensional chart around the entire orbit. Its energy is compared with the laboratory
energy on the original configuration. -/

namespace Ginibre.Limit.EdgeSliceInf

open MeasureTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open Ginibre.Rotation Ginibre.Rotation.SliceExtend Ginibre.Static
open Ginibre.Core Ginibre.Core.SliceGeom Ginibre.Core.SliceEnergy
open Ginibre.Limit.RecountInf
open GinibreLimit GinibreLimit.Simple GinibreLimit.BoundedMark GinibreLimit.JointWeight
open GinibreLimit.HStat GinibreLimit.QImage GinibrePalm
open scoped ENNReal Topology

noncomputable section

/-- The infinite-volume three-mark certificate on the configuration carrier. -/
def EdgeSliceCertC (e : ℂ) (g : Conf → ℝ) (y : MarkedThree) : Prop :=
  ∃ Φ : (Fin 3 → ℂ) → ℝ, ContDiff ℝ 1 Φ ∧
    Φ y.1 = labC e g (y.1 0, addTwo y.2 (y.1 1) (y.1 2)) ∧
    Φ (rot alpha y.1) = labC e g (y.1 1, addTwo y.2 (y.1 2) (y.1 0)) ∧
    ∀ s ∈ Icc (0 : ℝ) alpha,
      ENNReal.ofReal (gradSq Φ (rot s y.1)) ≤ GC e g (markViewC (rot s y.1, y.2))

private theorem simple_of_measure_le {ξ η : Conf} (h : ξ.toMeasure ≤ η.toMeasure)
    (hη : simple η) : simple ξ := by
  intro z
  have hz := hη z
  have hle : (mult ξ z : ℝ≥0∞) ≤ (mult η z : ℝ≥0∞) := by
    rw [mult_cast, mult_cast]
    exact h _
  exact (by exact_mod_cast hle : mult ξ z ≤ mult η z).trans hz

private theorem one_le_conf_singleton {n : ℕ} (p : Fin n → ℂ) (j : Fin n) :
    1 ≤ conf p {p j} := by
  classical
  rw [conf_apply_eq_card p (measurableSet_singleton _)]
  have hj : j ∈ Finset.univ.filter (fun i => p i ∈ ({p j} : Set ℂ)) := by simp
  have h : 1 ≤ (Finset.univ.filter (fun i => p i ∈ ({p j} : Set ℂ))).card :=
    Finset.card_pos.mpr ⟨j, hj⟩
  exact_mod_cast h

private theorem one_le_singleton {ξ : Conf} {z : ℂ} (hz : ξ.toMeasure {z} ≠ 0) :
    1 ≤ ξ.toMeasure {z} := by
  rw [← mult_cast] at hz ⊢
  have h : mult ξ z ≠ 0 := by exact_mod_cast hz
  exact_mod_cast Nat.pos_of_ne_zero h

private theorem occ_of_simpleQ {y : MarkedThree} (hy : simple (Q y)) :
    ∃ ι : Fin 3 ↪ Occ (Q y), tuple (Q y) ι = y.1 ∧ erase (Q y) ι = y.2 ∧
      ∀ z : ℂ, 1 ≤ y.2.toMeasure {z} → ∃ u : Occ (Q y), u ∉ range ι ∧ u.1 = z := by
  have hp : Function.Injective y.1 := (simple_ofTuple_iff _).1 <|
    simple_of_measure_le (by rw [Q_toMeasure, ofTuple_toMeasure]; exact Measure.le_add_left le_rfl) hy
  have hmark (j : Fin 3) : 1 ≤ (Q y).toMeasure {y.1 j} := by
    rw [Q_toMeasure, Measure.add_apply]
    exact (one_le_conf_singleton y.1 j).trans le_add_self
  let ι : Fin 3 ↪ Occ (Q y) :=
    ⟨fun j => ⟨y.1 j, ⟨0, by
      have hj := hmark j
      rw [← mult_cast] at hj
      exact_mod_cast hj⟩⟩, fun _ _ h => hp (congrArg Sigma.fst h)⟩
  have htuple : tuple (Q y) ι = y.1 := rfl
  refine ⟨ι, htuple, erase_eq_of_add ι (by rw [htuple, Q_toMeasure]), ?_⟩
  intro z hz
  have hQ : 1 ≤ (Q y).toMeasure {z} := by
    rw [Q_toMeasure, Measure.add_apply]
    exact hz.trans le_self_add
  let u : Occ (Q y) := ⟨z, ⟨0, by rw [← mult_cast] at hQ; exact_mod_cast hQ⟩⟩
  refine ⟨u, ?_, rfl⟩
  rintro ⟨j, hj⟩
  have he : y.1 j = z := congrArg Sigma.fst hj
  have hconf := one_le_conf_singleton y.1 j
  rw [he] at hconf
  have htwo : (2 : ℝ≥0∞) ≤ (Q y).toMeasure {z} := by
    rw [Q_toMeasure, Measure.add_apply, ← one_add_one_eq_two]
    exact add_le_add hz hconf
  have hone : (Q y).toMeasure {z} ≤ 1 := by
    rw [← mult_cast]
    exact_mod_cast hy z
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (htwo.trans hone)

private theorem simple_remainder {y : MarkedThree} (hy : simple (Q y)) : simple y.2 :=
  simple_of_measure_le (by rw [Q_toMeasure]; exact Measure.le_add_right le_rfl) hy

private theorem simple_addTwo {ξ : Conf} {u v : ℂ} (hξ : simple ξ)
    (hu : ξ.toMeasure {u} = 0) (hv : ξ.toMeasure {v} = 0) (hne : u ≠ v) :
    simple (addTwo ξ u v) := by
  change simple (GinInst.addDirac (GinInst.addDirac ξ u) v)
  apply simple_addDirac_of_zero (simple_addDirac_of_zero hξ hu)
  change (ξ.toMeasure + Measure.dirac u) {v} = 0
  simp [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _), hv, hne]

private theorem simple_orbit {L δ M : ℝ} {a : ℂ} (hL : 1 ≤ L) (hδ : 0 < δ)
    {y : MarkedThree} (hy : y ∈ srcSet L a M δ) (hp : ∀ j, y.1 j ∈ Metric.ball a (2 * L))
    (hQ : simple (Q y)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) alpha) :
    simple (addTwo y.2 (rot s y.1 1) (rot s y.1 2)) := by
  obtain ⟨ι, hι, -, hocc⟩ := occ_of_simpleQ hQ
  have hpι : ∀ j, tuple (Q y) ι j ∈ Metric.ball a (2 * L) := by rwa [hι]
  have hdist : ∀ j, ‖rot s y.1 j - a‖ < 4 * L :=
    B5Strict.rot_dist_lt_four L a y.1 (fun j => by
      simpa [Metric.mem_ball, dist_eq_norm] using hp j) s
  have hsep : δ < H L a (Q y) := hy.2.2
  have hne : rot s y.1 1 ≠ rot s y.1 2 := by
    intro he
    have hmem : ‖rot s y.1 1 - rot s y.1 2‖ ∈ sepVals L a (Q y) :=
      ⟨ι, hpι, s, hs, Or.inl ⟨1, 2, by decide, by rw [hι]⟩⟩
    have h := hsep.trans_le (H_le_of_mem hmem)
    rw [he, sub_self, norm_zero] at h
    exact (not_lt_of_ge hδ.le) h
  have hz (j : Fin 3) : y.2.toMeasure {rot s y.1 j} = 0 := by
    by_contra hn
    obtain ⟨u, hu, he⟩ := hocc _ (one_le_singleton hn)
    have hb : u.1 ∈ Metric.ball a (12 * L) := by
      rw [he, Metric.mem_ball, dist_eq_norm]
      linarith [hdist j]
    have hmem : ‖u.1 - rot s y.1 j‖ ∈ sepVals L a (Q y) :=
      ⟨ι, hpι, s, hs, Or.inr ⟨u, hu, hb, j, by rw [hι]⟩⟩
    have h := hsep.trans_le (H_le_of_mem hmem)
    rw [he, sub_self, norm_zero] at h
    exact (not_lt_of_ge hδ.le) h
  exact simple_addTwo (simple_remainder hQ) (hz 1) (hz 2) hne

/-- Adding the two moving atoms commutes with taking the window containing both of them. -/
private theorem addTwo_restrict_eq {n : ℕ} {w : Fin n → ℂ} {ξ : Conf} {a : ℂ} {r : ℝ}
    (hw : ξ.toMeasure.restrict (Metric.ball a r) = conf w)
    {p : Fin 3 → ℂ} (h1 : p 1 ∈ Metric.ball a r) (h2 : p 2 ∈ Metric.ball a r) :
    (addTwo ξ (p 1) (p 2)).toMeasure.restrict (Metric.ball a r) = (sliceConf w p).toMeasure := by
  classical
  rw [addTwo_toMeasure, Measure.restrict_add, Measure.restrict_add, hw,
    restrict_dirac, restrict_dirac, ite_eq_left h1, ite_eq_left h2]
  exact (ofTuple_append_toMeasure w (p 1) (p 2)).symm

private theorem simple_addTwo_of_window {n : ℕ} {w : Fin n → ℂ} {ξ : Conf} {a : ℂ} {r : ℝ}
    (hξ : simple ξ) {p : Fin 3 → ℂ} (hp : p ∈ slicePhaseSet w)
    (h1 : p 1 ∈ Metric.ball a r) (h2 : p 2 ∈ Metric.ball a r)
    (hw : (addTwo ξ (p 1) (p 2)).toMeasure.restrict (Metric.ball a r) = (sliceConf w p).toMeasure) :
    simple (addTwo ξ (p 1) (p 2)) := by
  have hs : simple (sliceConf w p) := (simple_ofTuple_iff _).2 hp
  intro z
  have hz : (addTwo ξ (p 1) (p 2)).toMeasure {z} ≤ 1 := by
    by_cases hb : z ∈ Metric.ball a r
    · have he := congrArg (fun μ : Measure ℂ => μ {z}) hw
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.2 hb)] at he
      rw [he, ← mult_cast]
      exact_mod_cast hs z
    · have hne1 : p 1 ≠ z := fun he => hb (he ▸ h1)
      have hne2 : p 2 ≠ z := fun he => hb (he ▸ h2)
      rw [addTwo_toMeasure]
      simp only [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (show p 1 ∉ ({z} : Set ℂ) from hne1),
        Set.indicator_of_notMem (show p 2 ∉ ({z} : Set ℂ) from hne2), add_zero, ← mult_cast]
      exact_mod_cast hξ z
  rw [← mult_cast] at hz
  exact_mod_cast hz

private theorem shift_restrict_eq {X Y : Conf} {a x : ℂ} {R T : ℝ}
    (hx : ‖x - a‖ < T)
    (hXY : X.toMeasure.restrict (Metric.ball a (max R 0 + T)) =
      Y.toMeasure.restrict (Metric.ball a (max R 0 + T))) :
    (shift (-x) X).toMeasure.restrict (Metric.ball 0 R) =
      (shift (-x) Y).toMeasure.restrict (Metric.ball 0 R) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, shift_apply _ _ (hS.inter measurableSet_ball),
    shift_apply _ _ (hS.inter measurableSet_ball)]
  let A : Set ℂ := (fun z : ℂ => z + -x) ⁻¹' (S ∩ Metric.ball 0 R)
  have hA : MeasurableSet A := measurable_id.add_const (-x) (hS.inter measurableSet_ball)
  have hsub : A ⊆ Metric.ball a (max R 0 + T) := by
    intro z hz
    have hzx : ‖z - x‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using (show z + -x ∈ Metric.ball 0 R from hz.2)
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z - a‖ = ‖(z - x) + (x - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x‖ + ‖x - a‖ := norm_add_le _ _
      _ < max R 0 + T := by linarith [le_max_left R 0]
  have he := congrArg (fun μ : Measure ℂ => μ A) hXY
  rwa [Measure.restrict_apply hA, Measure.restrict_apply hA, inter_eq_left.mpr hsub] at he

private theorem labSlice_eq_on_window {g : Conf → ℝ} {R T : ℝ} (hg : IsLocal R g) (e : ℂ)
    {n : ℕ} {w : Fin n → ℂ} {ξ : Conf} (hξ : simple ξ) {a : ℂ}
    (hw : ξ.toMeasure.restrict (Metric.ball a (max R 0 + T)) = conf w)
    {p : Fin 3 → ℂ} (hp : p ∈ slicePhaseSet w) (hb : ∀ j, ‖p j - a‖ < T) :
    labSlice e g w p = labC e g (p 0, addTwo ξ (p 1) (p 2)) := by
  have hwin (j : Fin 3) : p j ∈ Metric.ball a (max R 0 + T) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hb j, le_max_right R 0]
  have he := addTwo_restrict_eq hw (hwin 1) (hwin 2)
  have hs := simple_addTwo_of_window hξ hp (hwin 1) (hwin 2) he
  have hr : (sliceConf w p).toMeasure.restrict (Metric.ball a (max R 0 + T)) =
      (sliceConf w p).toMeasure := by
    rw [← he, Measure.restrict_restrict_of_subset Subset.rfl]
  change inner ℝ e (p 0) + g (shift (-p 0) (sliceConf w p)) =
    inner ℝ e (p 0) + g (shiftD (-p 0) (addTwo ξ (p 1) (p 2)))
  rw [shiftD, ite_eq_left hs, add_right_inj]
  exact hg _ _ (shift_restrict_eq (hb 0) (hr.trans he.symm))

private theorem move_toMeasure {X : Conf} {μ : Measure ℂ} {z : ℂ}
    (hX : X.toMeasure = μ + Measure.dirac z) (h : ℂ) :
    (GinInst.kin.move (X, z) h).toMeasure = μ + Measure.dirac (z + h) := by
  have hz : 1 ≤ X.toMeasure {z} := by
    rw [hX, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have he : (eraseAt X z).toMeasure = μ := by
    rw [eraseAt_of_atom X z hz]
    change X.toMeasure - Measure.dirac z = μ
    rw [hX, Measure.add_sub_cancel]
  change (eraseAt X z).toMeasure + _ = _
  rw [he]

private theorem move_addTwo_one (ξ : Conf) (u v h : ℂ) :
    GinInst.kin.move (addTwo ξ u v, u) h = addTwo ξ (u + h) v := by
  apply Conf.ext
  rw [move_toMeasure (μ := ξ.toMeasure + Measure.dirac v), addTwo_toMeasure, add_right_comm]
  rw [addTwo_toMeasure, add_right_comm]

private theorem move_addTwo_two (ξ : Conf) (u v h : ℂ) :
    GinInst.kin.move (addTwo ξ u v, v) h = addTwo ξ u (v + h) := by
  apply Conf.ext
  exact move_toMeasure (addTwo_toMeasure ξ u v) h

private theorem eventually_displace_mem {U : Set (Fin 3 → ℂ)} (hU : IsOpen U)
    {p : Fin 3 → ℂ} (hp : p ∈ U) (j : Fin 3) :
    ∀ᶠ h in 𝓝 (0 : ℂ), displace p j h ∈ U := by
  have hc : Continuous (displace p j) :=
    continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j).continuous
  have ht : Tendsto (displace p j) (𝓝 0) (𝓝 p) := by
    simpa [displace] using hc.continuousAt (x := (0 : ℂ)).tendsto
  exact ht.eventually (hU.mem_nhds hp)

private theorem norm_partial {Φ : (Fin 3 → ℂ) → ℝ} {p : Fin 3 → ℂ} (hΦ : DifferentiableAt ℝ Φ p)
    {j : Fin 3} {f : ℂ → ℝ} (he : (Φ ∘ displace p j) =ᶠ[𝓝 (0 : ℂ)] f) :
    ‖(fderiv ℝ Φ p).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ =
      ‖gradient f 0‖ := by
  have hd : HasFDerivAt (displace p j) (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j).hasFDerivAt.const_add p
  have hbase : displace p j 0 = p := by simp [displace]
  have hc := (hbase.symm ▸ hΦ.hasFDerivAt :
    HasFDerivAt Φ (fderiv ℝ Φ p) (displace p j 0)).comp 0 hd
  rw [← hc.fderiv, he.fderiv_eq, gradient]
  exact ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm

private theorem psum_addTwo_ge (f : Conf × ℂ → ℝ≥0∞) (ξ : Conf) (u v : ℂ) :
    f (addTwo ξ u v, u) + f (addTwo ξ u v, v) ≤ GinInst.psum f (addTwo ξ u v) := by
  rw [GinInst.psum, addTwo_toMeasure, lintegral_add_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac, add_assoc]
  exact le_add_self

/-- Compare the local chart with the full laboratory gradient, on the original configuration. -/
private theorem gradSq_le_GC {Φ : (Fin 3 → ℂ) → ℝ} {U : Set (Fin 3 → ℂ)}
    (hU : IsOpen U) {p : Fin 3 → ℂ} (hp : p ∈ U) (hΦ : DifferentiableAt ℝ Φ p)
    (e : ℂ) (g : Conf → ℝ) (ξ : Conf) (hX : simple (addTwo ξ (p 1) (p 2)))
    (he : EqOn Φ (fun y => labC e g (markViewC (y, ξ))) U) :
    ENNReal.ofReal (gradSq Φ p) ≤ GC e g (markViewC (p, ξ)) := by
  let X := addTwo ξ (p 1) (p 2)
  let ftag := fun h : ℂ => labC e g (p 0 + h, X)
  let fmark := fun q : Conf × ℂ => fun h : ℂ => labC e g (p 0, kinD.move q h)
  have h0 : (Φ ∘ displace p 0) =ᶠ[𝓝 (0 : ℂ)] ftag := by
    filter_upwards [eventually_displace_mem hU hp 0] with h hh
    change Φ (displace p 0 h) = ftag h
    rw [he hh]
    simp [ftag, X, markViewC, displace, ContinuousLinearMap.single_apply]
  have h1 : (Φ ∘ displace p 1) =ᶠ[𝓝 (0 : ℂ)] fmark (X, p 1) := by
    filter_upwards [eventually_displace_mem hU hp 1,
      eventuallyEq_kinD_move (p := (X, p 1)) hX] with h hh hm
    change Φ (displace p 1 h) = fmark (X, p 1) h
    rw [he hh]
    simp [fmark, hm, X, move_addTwo_one, markViewC, displace, ContinuousLinearMap.single_apply]
  have h2 : (Φ ∘ displace p 2) =ᶠ[𝓝 (0 : ℂ)] fmark (X, p 2) := by
    filter_upwards [eventually_displace_mem hU hp 2,
      eventuallyEq_kinD_move (p := (X, p 2)) hX] with h hh hm
    change Φ (displace p 2 h) = fmark (X, p 2) h
    rw [he hh]
    simp [fmark, hm, X, move_addTwo_two, markViewC, displace, ContinuousLinearMap.single_apply]
  rw [gradSq, Fin.sum_univ_three, norm_partial hΦ h0, norm_partial hΦ h1, norm_partial hΦ h2,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  let f := fun q => ‖gradient (fmark q) 0‖ₑ ^ 2
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, add_assoc]
  change ‖gradient ftag 0‖ₑ ^ 2 + (f (X, p 1) + f (X, p 2)) ≤
    ‖gradient ftag 0‖ₑ ^ 2 + GinInst.psum f X
  exact add_le_add_right (psum_addTwo_ge f ξ (p 1) (p 2)) _

/-- A good source triple with simple reinsertion admits the infinite-volume slice certificate. -/
theorem edgeSliceCertC_of_src {L δ M : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) {a e : ℂ}
    {g : Conf → ℝ} (hg : g ∈ Cdist) {y : MarkedThree}
    (hy : y ∈ srcSet L a M δ) (hp : ∀ j, y.1 j ∈ Metric.ball a (2 * L))
    (hQ : simple (Q y)) : EdgeSliceCertC e g y := by
  obtain ⟨R, hloc⟩ := hg.2.1
  let T := 4 * L + 1
  have hξ := simple_remainder hQ
  obtain ⟨n, w, -, hw⟩ := exists_injective_tuple_restrict hξ a (max R 0 + T)
  let U := slicePhaseSet w ∩ {p | ∀ j : Fin 3, ‖p j - a‖ < T}
  have hball : IsOpen (⋂ j : Fin 3, {p : Fin 3 → ℂ | ‖p j - a‖ < T}) :=
    isOpen_iInter_of_finite fun j => isOpen_lt
      (((continuous_apply j).sub continuous_const).norm) continuous_const
  have hU : IsOpen U := (isOpen_slicePhaseSet w).inter (by simpa only [Set.ofPred_forall] using hball)
  have horbit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) alpha) : rot s y.1 ∈ U := by
    have hr (j : Fin 3) : ‖rot s y.1 j - a‖ < 4 * L :=
      B5Strict.rot_dist_lt_four L a y.1 (fun j => by
        simpa [Metric.mem_ball, dist_eq_norm] using hp j) s j
    have hb (j : Fin 3) : rot s y.1 j ∈ Metric.ball a (max R 0 + T) := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [T]
      linarith [hr j, le_max_right R 0]
    have hwin := addTwo_restrict_eq hw (hb 1) (hb 2)
    refine ⟨(simple_ofTuple_iff _).1 (simple_of_measure_le ?_ (simple_orbit hL hδ hy hp hQ hs)), ?_⟩
    · change (sliceConf w (rot s y.1)).toMeasure ≤ _
      rw [← hwin]
      exact Measure.restrict_le_self
    · intro j
      exact (hr j).trans (by dsimp [T]; linarith)
  have he : EqOn (labSlice e g w) (fun p => labC e g (markViewC (p, y.2))) U :=
    fun _ hp' => labSlice_eq_on_window hloc e hξ hw hp'.1 hp'.2
  have hcd : ContDiffOn ℝ 1 (labSlice e g w) U :=
    ((contDiffOn_labSlice hg.2.2 e w).of_le (by simp)).mono inter_subset_left
  obtain ⟨Φ, hΦ, hE⟩ := exists_contDiff_eq_on hU hcd (isCompact_orbit y.1) (by
    rintro _ ⟨s, hs, rfl⟩
    exact horbit s hs)
  have hα : alpha ∈ Icc (0 : ℝ) alpha := ⟨alpha_pos.le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) alpha := ⟨le_rfl, alpha_pos.le⟩
  have hval (s : ℝ) (hs : s ∈ Icc (0 : ℝ) alpha) :
      Φ (rot s y.1) = labC e g (markViewC (rot s y.1, y.2)) :=
    (hE _ ⟨s, hs, rfl⟩).1.trans (he (horbit s hs))
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · simpa [rot_zero, markViewC] using hval 0 h0
  · simpa [rot_alpha, cyc, markViewC] using hval alpha hα
  · intro s hs
    have hd := (hE _ ⟨s, hs, rfl⟩).2
    simp only [gradSq, hd]
    have hdiff := (hcd.contDiffAt (hU.mem_nhds (horbit s hs))).differentiableAt (by decide)
    exact gradSq_le_GC hU (horbit s hs) hdiff e g y.2 (simple_orbit hL hδ hy hp hQ hs) he

/-- The source restriction of the actual infinite third Campbell law has the slice certificate a.e. -/
theorem edgeSliceAEInfC {L M δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (a e : ℂ)
    {g : Conf → ℝ} (hg : g ∈ Cdist) :
    ∀ᵐ y ∂(sigma none L a M δ : Measure MarkedThree), EdgeSliceCertC e g y := by
  have hsimple : ∀ᵐ y ∂(beta none a (2 * L) : Measure MarkedThree), simple (Q y) :=
    ae_of_ae_map measurable_Q.aemeasurable
      ((map_Q_beta_absolutelyContinuous none a (2 * L)).ae_le ginibre_simple)
  have hmarks : ∀ᵐ y ∂(beta none a (2 * L) : Measure MarkedThree),
      ∀ j, y.1 j ∈ Metric.ball a (2 * L) := by
    rw [beta_coe]
    exact ae_restrict_mem (measurableSet_marksIn 3 measurableSet_ball)
  rw [sigma_coe]
  filter_upwards [ae_restrict_of_ae hsimple, ae_restrict_of_ae hmarks,
    ae_restrict_mem (μ := (beta none a (2 * L) : Measure MarkedThree)) (measurableSet_srcSet hL a M δ)]
    with y hQ hp hy
  exact edgeSliceCertC_of_src hL hδ hg hy hp hQ

/-- Agreement of the Conf and measure-valued formulations on the core. -/
theorem edgeSliceAEInf_iff_C {L δ M : ℝ} {a e : ℂ} {g : Conf → ℝ} (hg : g ∈ Cdist) :
    EdgeSliceAEInf L δ M a (Flab e g) (G e g) ↔
      ∀ᵐ y ∂(sigma none L a M δ : Measure MarkedThree), EdgeSliceCertC e g y := by
  unfold EdgeSliceAEInf
  constructor <;> intro h <;> filter_upwards [h] with y hy
  all_goals
    simpa only [EdgeSliceCertC, markView, markViewC, ← addTwo_toMeasure,
      Flab_toMeasure hg, G_toMeasure hg] using hy

theorem edgeSliceAEInf_of_C {L δ M : ℝ} {a e : ℂ} {g : Conf → ℝ} (hg : g ∈ Cdist)
    (h : ∀ᵐ y ∂(sigma none L a M δ : Measure MarkedThree), EdgeSliceCertC e g y) :
    EdgeSliceAEInf L δ M a (Flab e g) (G e g) :=
  (edgeSliceAEInf_iff_C hg).2 h

end

end Ginibre.Limit.EdgeSliceInf
