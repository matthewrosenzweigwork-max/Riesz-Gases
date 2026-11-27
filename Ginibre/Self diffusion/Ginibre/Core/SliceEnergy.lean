import Ginibre.Core.Guard
import Ginibre.Core.SliceGeom
import Ginibre.Limit.HStat
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The laboratory observable and its energy on the distinct core, and the finite slice
certificate obtained by comparing the three moving-coordinate derivatives with the full energy. -/

noncomputable section

namespace Ginibre.Core.SliceEnergy

open MeasureTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite Ginibre.Rotation Ginibre.Static
open GinibreLimit GinibreLimit.Simple GinibrePalm Ginibre.Core.SliceGeom
open scoped ENNReal Topology

/-- The product configuration σ-field is pulled back from the product measure σ-field. -/
theorem comap_toMeasure :
    (inferInstance : MeasurableSpace (ℂ × Measure ℂ)).comap (Prod.map id Conf.toMeasure) =
      (inferInstance : MeasurableSpace (ℂ × Conf)) := by
  rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  rfl

/-- The laboratory observable on configurations. -/
def labC (e : ℂ) (g : Conf → ℝ) : ℂ × Conf → ℝ := labF kinD e g

/-- The full laboratory energy on configurations. -/
def GC (e : ℂ) (g : Conf → ℝ) (q : ℂ × Conf) : ℝ≥0∞ :=
  labGradEnergy kinD GinInst.psum (labF kinD e g) q.1 q.2

theorem measurable_labC {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) : Measurable (labC e g) :=
  ((innerSL ℝ e).continuous.measurable.comp measurable_fst).add
    (hg.1.comp (measurable_snd.comp measurable_shiftMapD))

theorem GC_eq {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) (q : ℂ × Conf) :
    GC e g q = ‖e - kinD.D g (kinD.shift (-q.1) q.2)‖ₑ ^ 2 +
      GinInst.psum (fun p => ‖kinD.grad g p‖ₑ ^ 2) (kinD.shift (-q.1) q.2) :=
  labGradEnergy_eq ginLabHypD (guard_kinD_Cdist hg) e q.1 q.2

theorem measurable_GC {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) : Measurable (GC e g) := by
  have h : GC e g = fun q : ℂ × Conf =>
      ‖e - kinD.D g (kinD.shift (-q.1) q.2)‖ₑ ^ 2 +
        GinInst.psum (fun p => ‖kinD.grad g p‖ₑ ^ 2) (kinD.shift (-q.1) q.2) :=
    funext (GC_eq hg e)
  rw [h]
  have hs : Measurable (fun q : ℂ × Conf => kinD.shift (-q.1) q.2) :=
    measurable_snd.comp measurable_shiftMapD
  exact ((measurable_const.sub ((measurable_D_kinD hg).comp hs)).enorm.pow_const 2).add
    ((measurable_psum_gradSq_kinD hg).comp hs)

private theorem exists_measure_factor {Z : Type*} [Nonempty Z] [MeasurableSpace Z]
    [StandardBorelSpace Z] {f : ℂ × Conf → Z} (hf : Measurable f) :
    ∃ F : ℂ × Measure ℂ → Z, Measurable F ∧ f = F ∘ Prod.map id Conf.toMeasure := by
  have h : Measurable[(inferInstance : MeasurableSpace (ℂ × Measure ℂ)).comap
      (Prod.map id Conf.toMeasure)] f := by rwa [comap_toMeasure]
  exact h.exists_eq_measurable_comp

open Classical in
private def FlabUncurried (e : ℂ) (g : Conf → ℝ) : ℂ × Measure ℂ → ℝ :=
  if hg : g ∈ Cdist then (exists_measure_factor (measurable_labC hg e)).choose else fun _ => 0

/-- The measurable laboratory observable in the measure-valued interface of `Finite.Edge`.
Outside `Cdist` the extension is set to zero. -/
def Flab (e : ℂ) (g : Conf → ℝ) (x : ℂ) (μ : Measure ℂ) : ℝ :=
  FlabUncurried e g (x, μ)

open Classical in
/-- The measurable laboratory energy in the measure-valued interface of `Finite.Edge`.
Outside `Cdist` the extension is set to zero. -/
def G (e : ℂ) (g : Conf → ℝ) : ℂ × Measure ℂ → ℝ≥0∞ :=
  if hg : g ∈ Cdist then (exists_measure_factor (measurable_GC hg e)).choose else fun _ => 0

theorem measurable_Flab (e : ℂ) (g : Conf → ℝ) :
    Measurable (fun q : ℂ × Measure ℂ => Flab e g q.1 q.2) := by
  change Measurable (FlabUncurried e g)
  by_cases hg : g ∈ Cdist
  · simpa only [FlabUncurried, dite_eq_left hg] using
      (exists_measure_factor (measurable_labC hg e)).choose_spec.1
  · simp [FlabUncurried, hg, measurable_const]

theorem measurable_G (e : ℂ) (g : Conf → ℝ) : Measurable (G e g) := by
  by_cases hg : g ∈ Cdist
  · simpa only [G, dite_eq_left hg] using (exists_measure_factor (measurable_GC hg e)).choose_spec.1
  · simp [G, hg, measurable_const]

theorem Flab_toMeasure {g : Conf → ℝ} (hg : g ∈ Cdist) (e x : ℂ) (ξ : Conf) :
    Flab e g x ξ.toMeasure = labC e g (x, ξ) := by
  rw [Flab, FlabUncurried, dite_eq_left hg]
  exact (congrFun (exists_measure_factor (measurable_labC hg e)).choose_spec.2 (x, ξ)).symm

theorem G_toMeasure {g : Conf → ℝ} (hg : g ∈ Cdist) (e x : ℂ) (ξ : Conf) :
    G e g (x, ξ.toMeasure) = GC e g (x, ξ) := by
  rw [G, dite_eq_left hg]
  exact (congrFun (exists_measure_factor (measurable_GC hg e)).choose_spec.2 (x, ξ)).symm

theorem Flab_comp_toMeasure {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) :
    (fun q : ℂ × Measure ℂ => Flab e g q.1 q.2) ∘ Prod.map id Conf.toMeasure = labC e g := by
  funext q
  exact Flab_toMeasure hg e q.1 q.2

theorem G_comp_toMeasure {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) :
    G e g ∘ Prod.map id Conf.toMeasure = GC e g := by
  funext q
  exact G_toMeasure hg e q.1 q.2

/-- The laboratory configuration with the tag omitted. -/
def sliceConf {n : ℕ} (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) : Conf :=
  ofTuple (Fin.append ζ ![y 1, y 2] : Fin (n + 2) → ℂ)

/-- The untagged configuration as seen from the tag. -/
def sliceEnv {n : ℕ} (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) : Conf :=
  kinD.shift (-y 0) (sliceConf ζ y)

private theorem simple_sliceConf {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ}
    (hy : y ∈ slicePhaseSet ζ) : simple (sliceConf ζ y) :=
  (simple_ofTuple_iff _).2 hy

private theorem sliceConf_toMeasure {n : ℕ} (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) :
    (sliceConf ζ y).toMeasure = conf ζ + Measure.dirac (y 1) + Measure.dirac (y 2) :=
  ofTuple_append_toMeasure ζ (y 1) (y 2)

private theorem sliceEnv_eq_shift {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ}
    (hy : y ∈ slicePhaseSet ζ) : sliceEnv ζ y = shift (-y 0) (sliceConf ζ y) := by
  simp [sliceEnv, kinD, shiftD, simple_sliceConf hy]

private theorem labSlice_eq_labC {g : Conf → ℝ} {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ}
    (hy : y ∈ slicePhaseSet ζ) (e : ℂ) :
    labSlice e g ζ y = labC e g (y 0, sliceConf ζ y) := by
  change inner ℝ e (y 0) + g (shift (-y 0) (sliceConf ζ y)) =
    inner ℝ e (y 0) + g (sliceEnv ζ y)
  rw [sliceEnv_eq_shift hy]

theorem liftF_eqOn_labSlice {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) {n : ℕ} (ζ : Fin n → ℂ) :
    EqOn (liftF (sliceF (Flab e g)) (conf ζ)) (labSlice e g ζ) (slicePhaseSet ζ) := by
  intro y hy
  change Flab e g (y 0) (conf ζ + Measure.dirac (y 1) + Measure.dirac (y 2)) = _
  rw [← sliceConf_toMeasure, Flab_toMeasure hg, labSlice_eq_labC hy]

/-- Inserting a displacement in the indicated moving coordinate. -/
def displace (y : Fin 3 → ℂ) (j : Fin 3) (h : ℂ) : Fin 3 → ℂ :=
  y + ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j h

private theorem eventually_displace_mem {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ}
    (hy : y ∈ slicePhaseSet ζ) (j : Fin 3) :
    ∀ᶠ h in 𝓝 (0 : ℂ), displace y j h ∈ slicePhaseSet ζ := by
  have hc : Continuous (displace y j) :=
    continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j).continuous
  have ht : Tendsto (displace y j) (𝓝 0) (𝓝 y) := by
    simpa [displace] using hc.continuousAt (x := (0 : ℂ)).tendsto
  exact ht.eventually ((isOpen_slicePhaseSet ζ).mem_nhds hy)

private theorem move_toMeasure {ξ : Conf} {μ : Measure ℂ} {z : ℂ}
    (hξ : ξ.toMeasure = μ + Measure.dirac z) (h : ℂ) :
    (GinInst.kin.move (ξ, z) h).toMeasure = μ + Measure.dirac (z + h) := by
  have hz : 1 ≤ ξ.toMeasure {z} := by
    rw [hξ, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have he : (eraseAt ξ z).toMeasure = μ := by
    rw [eraseAt_of_atom ξ z hz]
    change ξ.toMeasure - Measure.dirac z = μ
    rw [hξ, Measure.add_sub_cancel]
  change (eraseAt ξ z).toMeasure + _ = _
  rw [he]

private theorem move_sliceConf_one {n : ℕ} (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) (h : ℂ) :
    GinInst.kin.move (sliceConf ζ y, y 1) h = sliceConf ζ (displace y 1 h) := by
  apply Conf.ext
  rw [move_toMeasure (μ := conf ζ + Measure.dirac (y 2)), sliceConf_toMeasure]
  · simp [displace, ContinuousLinearMap.single_apply, add_right_comm]
  · rw [sliceConf_toMeasure, add_right_comm]

private theorem move_sliceConf_two {n : ℕ} (ζ : Fin n → ℂ) (y : Fin 3 → ℂ) (h : ℂ) :
    GinInst.kin.move (sliceConf ζ y, y 2) h = sliceConf ζ (displace y 2 h) := by
  apply Conf.ext
  rw [move_toMeasure (sliceConf_toMeasure ζ y), sliceConf_toMeasure]
  simp [displace, ContinuousLinearMap.single_apply]

/-- The gradient of the slice in the laboratory tag coordinate. -/
theorem hasGradientAt_sliceTag {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ) :
    HasGradientAt (fun h : ℂ => labSlice e g ζ (displace y 0 h))
      (e - kinD.D g (sliceEnv ζ y)) 0 := by
  apply (hasGradientAt_labTag ginLabHypD (guard_kinD_Cdist hg) e (y 0) (sliceConf ζ y)).congr_of_eventuallyEq
  filter_upwards [eventually_displace_mem hy 0] with h hh
  rw [labSlice_eq_labC hh]
  simp [labC, sliceConf, displace, ContinuousLinearMap.single_apply]

private theorem hasGradientAt_sliceOther {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ)
    {j : Fin 3} (hj : j ≠ 0)
    (hm : ∀ h : ℂ, GinInst.kin.move (sliceConf ζ y, y j) h = sliceConf ζ (displace y j h)) :
    HasGradientAt (fun h : ℂ => labSlice e g ζ (displace y j h))
      (kinD.grad g (sliceEnv ζ y, y j - y 0)) 0 := by
  have hs : ginLabHypD.shiftS (-(y 0)) (sliceConf ζ y, y j) =
      (sliceEnv ζ y, y j - y 0) := by
    change shiftSD (-(y 0)) (sliceConf ζ y, y j) = _
    rw [sliceEnv_eq_shift hy]
    simp [shiftSD, simple_sliceConf hy, sub_eq_add_neg]
  rw [← hs]
  apply (hasGradientAt_labOther ginLabHypD (guard_kinD_Cdist hg) e (y 0)
    (sliceConf ζ y, y j)).congr_of_eventuallyEq
  filter_upwards [eventually_displace_mem hy j, eventuallyEq_kinD_move
    (p := (sliceConf ζ y, y j)) (simple_sliceConf hy)] with h hh hmD
  rw [labSlice_eq_labC hh, hmD, hm]
  simp [labC, displace, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hj.symm]

/-- The gradient in the first untagged moving coordinate. -/
theorem hasGradientAt_sliceOne {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ) :
    HasGradientAt (fun h : ℂ => labSlice e g ζ (displace y 1 h))
      (kinD.grad g (sliceEnv ζ y, y 1 - y 0)) 0 :=
  hasGradientAt_sliceOther hg e hy (by decide) (move_sliceConf_one ζ y)

/-- The gradient in the second untagged moving coordinate. -/
theorem hasGradientAt_sliceTwo {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ) :
    HasGradientAt (fun h : ℂ => labSlice e g ζ (displace y 2 h))
      (kinD.grad g (sliceEnv ζ y, y 2 - y 0)) 0 :=
  hasGradientAt_sliceOther hg e hy (by decide) (move_sliceConf_two ζ y)

private theorem norm_partial {Φ : (Fin 3 → ℂ) → ℝ} {y : Fin 3 → ℂ} (hΦ : DifferentiableAt ℝ Φ y)
    {j : Fin 3} {v : ℂ} (hv : HasGradientAt (fun h => Φ (displace y j h)) v 0) :
    ‖(fderiv ℝ Φ y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ = ‖v‖ := by
  have hd : HasFDerivAt (displace y j) (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j).hasFDerivAt.const_add y
  have hbase : displace y j 0 = y := by simp [displace]
  have hc := (hbase.symm ▸ hΦ.hasFDerivAt :
    HasFDerivAt Φ (fderiv ℝ Φ y) (displace y j 0)).comp 0 hd
  have hv' : HasFDerivAt (Φ ∘ displace y j) (InnerProductSpace.toDual ℝ ℂ v) 0 :=
    hv.hasFDerivAt
  rw [← hc.fderiv, hv'.fderiv]
  exact (InnerProductSpace.toDual ℝ ℂ).norm_map v

private theorem psum_sliceEnv_ge {g : Conf → ℝ} {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ}
    (hy : y ∈ slicePhaseSet ζ) :
    ‖kinD.grad g (sliceEnv ζ y, y 1 - y 0)‖ₑ ^ 2 +
        ‖kinD.grad g (sliceEnv ζ y, y 2 - y 0)‖ₑ ^ 2 ≤
      GinInst.psum (fun p => ‖kinD.grad g p‖ₑ ^ 2) (sliceEnv ζ y) := by
  have ha : Measurable (fun z : ℂ => z + -y 0) := measurable_id.add_const _
  have hm : (sliceEnv ζ y).toMeasure =
      (conf ζ).map (fun z => z + -y 0) + Measure.dirac (y 1 - y 0) +
        Measure.dirac (y 2 - y 0) := by
    rw [sliceEnv_eq_shift hy, shift_toMeasure, sliceConf_toMeasure,
      Measure.map_add _ _ ha, Measure.map_add _ _ ha, Measure.map_dirac' ha, Measure.map_dirac' ha]
    simp only [sub_eq_add_neg]
  rw [GinInst.psum, hm, lintegral_add_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  rw [add_assoc]
  exact le_add_self

/-- The three squared moving derivatives of the core slice are bounded by full laboratory energy. -/
theorem gradSq_labSlice_le {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ) :
    ENNReal.ofReal (gradSq (labSlice e g ζ) y) ≤ GC e g (y 0, sliceConf ζ y) := by
  have hcd := (contDiffOn_labSlice hg.2.2 e ζ).contDiffAt ((isOpen_slicePhaseSet ζ).mem_nhds hy)
  have hd : DifferentiableAt ℝ (labSlice e g ζ) y := hcd.differentiableAt (by simp)
  rw [gradSq, Fin.sum_univ_three, norm_partial hd (hasGradientAt_sliceTag hg e hy),
    norm_partial hd (hasGradientAt_sliceOne hg e hy), norm_partial hd (hasGradientAt_sliceTwo hg e hy),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, GC_eq hg]
  rw [add_assoc]
  exact add_le_add_right (psum_sliceEnv_ge (g := g) hy) _

/-- Corrected O-DOM for the actual measure-valued laboratory slice. -/
theorem gradEnergy_sliceF_le {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ)
    {n : ℕ} {ζ : Fin n → ℂ} {y : Fin 3 → ℂ} (hy : y ∈ slicePhaseSet ζ) :
    ENNReal.ofReal (gradEnergy (sliceF (Flab e g)) (conf ζ) y) ≤
      G e g (y 0, conf ζ + Measure.dirac (y 1) + Measure.dirac (y 2)) := by
  have hm : ∀ᶠ w in 𝓝 y, w ∈ slicePhaseSet ζ := (isOpen_slicePhaseSet ζ).mem_nhds hy
  have he : liftF (sliceF (Flab e g)) (conf ζ) =ᶠ[𝓝 y] labSlice e g ζ :=
    hm.mono (liftF_eqOn_labSlice hg e ζ)
  unfold gradEnergy gradSq
  rw [he.fderiv_eq, ← sliceConf_toMeasure, G_toMeasure hg]
  exact gradSq_labSlice_le hg e hy

/-- Every distinct-core trial supplies the finite almost-everywhere edge slice certificate. -/
theorem edgeSliceAE_Cdist (n : ℕ) (L δ M : ℝ) (a e : ℂ) {g : Conf → ℝ}
    (hg : g ∈ Cdist) (hδ : 0 ≤ δ) : EdgeSliceAE n L δ M a (Flab e g) (G e g) := by
  apply edgeSliceAE_of_local_C1Moving
  · intro q hq hJ
    refine ⟨slicePhaseSet q.2, isOpen_slicePhaseSet q.2, ?_,
      fun s hs => orbit_mem_slicePhaseSet hδ hq hJ hs⟩
    exact ((contDiffOn_labSlice hg.2.2 e q.2).of_le (by simp)).congr (liftF_eqOn_labSlice hg e q.2)
  · intro q hq hJ s hs
    exact gradEnergy_sliceF_le hg e (orbit_mem_slicePhaseSet hδ hq hJ hs)

/-- B14 interface for P-EDGEINF: the slice certificate under the actual infinite Ginibre
third Campbell measure, with the source mark window and good-event restriction. -/
def EdgeSliceAEInf (L δ M : ℝ) (a : ℂ) (Flab : ℂ → Measure ℂ → ℝ)
    (G : ℂ × Measure ℂ → ℝ≥0∞) : Prop :=
  ∀ᵐ q ∂(GinibreLimit.HStat.sigma none L a M δ : Measure ((Fin 3 → ℂ) × Conf)),
    ∃ Φ : (Fin 3 → ℂ) → ℝ, ContDiff ℝ 1 Φ ∧
      Φ q.1 = Flab (q.1 0) (q.2.toMeasure + Measure.dirac (q.1 1) + Measure.dirac (q.1 2)) ∧
      Φ (rot alpha q.1) =
        Flab (q.1 1) (q.2.toMeasure + Measure.dirac (q.1 2) + Measure.dirac (q.1 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) alpha,
        ENNReal.ofReal (gradSq Φ (rot s q.1)) ≤ G (markView (rot s q.1, q.2.toMeasure))

end Ginibre.Core.SliceEnergy
