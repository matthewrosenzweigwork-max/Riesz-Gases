import Ginibre.Fluct.PalmFactorialCore
import Ginibre.Core.Rot
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Symmetry and first-harmonic density on the closed relative Palm form. -/

namespace Ginibre.Fluct.Palm

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf ofTuple)
open Ginibre.ConfSpace.Campbell (Occ mult mult_cast)
open GinibreLimit.Invariance (mapConf mapConf_apply)
open GinibreLimit.Simple (simple)
open GinibrePalm (palmLaw)
open GinibrePalmRot
open Ginibre.Dyn.RelativeForm
open Ginibre.Dyn.IBPCore (relativeSectorGraph)
open Ginibre.Dyn.RelClosable (rawRelativeSectorGraph)
open Ginibre.Core
open Ginibre.Static (coreGraph)

noncomputable section

local notation "val" => relativeForm.incl

private theorem mapConf_comp_mem_Csector (L : ℂ ≃ₗᵢ[ℝ] ℂ) {f : Conf → ℝ}
    (hf : f ∈ Csector) : f ∘ mapConf L.toIsometryEquiv ∈ Csector := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hf
  let T := L.toIsometryEquiv
  have hball : T ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball 0 R := by
    ext z
    simp [T, Metric.mem_ball]
  have hr (ξ : Conf) : (mapConf T ξ).toMeasure.restrict (Metric.ball 0 R) =
      (ξ.toMeasure.restrict (Metric.ball 0 R)).map T := by
    change (Measure.map T ξ.toMeasure).restrict (Metric.ball 0 R) = _
    rw [Measure.restrict_map T.continuous.measurable Metric.isOpen_ball.measurableSet, hball]
  refine ⟨hm.comp (GinibreLimit.Invariance.measurable_mapConf T), ⟨R, ?_⟩, ?_⟩
  · intro ξ ξ' h
    exact hR _ _ (by rw [hr, hr, h])
  · intro n
    have he : (fun x : Fin n → ℂ => (f ∘ mapConf T) (ofTuple x)) =
        (fun x : Fin n → ℂ => f (ofTuple x)) ∘ (fun x i => L (x i)) :=
      funext fun x => congrArg f (mapConf_ofTuple T x)
    rw [he]
    exact (hs n).comp (contDiff_pi.mpr fun i => L.toContinuousLinearEquiv.contDiff.comp
      (contDiff_apply ℝ ℂ i))

private theorem mapConf_kinD_shift_linear (L : ℂ ≃ₗᵢ[ℝ] ℂ) (a : ℂ) (η : Conf) :
    mapConf L.toIsometryEquiv (kinD.shift a η) =
      kinD.shift (L a) (mapConf L.toIsometryEquiv η) := by
  change mapConf L.toIsometryEquiv (shiftD a η) =
      shiftD (L a) (mapConf L.toIsometryEquiv η)
  have hs := simple_mapConf L.toIsometryEquiv η
  have he := mapConf_shift L.toIsometryEquiv (L.map_zero) a η
  by_cases h : simple η
  · simp only [shiftD, hs, h, ite_true]
    exact he
  · simp only [shiftD, hs, h, ite_false]

private theorem mapConf_kinD_move_linear (L : ℂ ≃ₗᵢ[ℝ] ℂ) (p : Conf × ℂ) (h : ℂ) :
    mapConf L.toIsometryEquiv (kinD.move p h) =
      kinD.move (markedIsoEquiv L.toIsometryEquiv p) (L h) := by
  let T := L.toIsometryEquiv
  change mapConf T (moveD p h) = moveD (markedIsoEquiv T p) (L h)
  have he : mapConf T (GinInst.kin.move p h) =
      GinInst.kin.move (markedIsoEquiv T p) (L h) :=
    GinInst.MoveComm.mapConf_kin_move T L.map_zero p h
  have h₁ : simple (markedIsoEquiv T p).1 ↔ simple p.1 := simple_mapConf T _
  have h₂ : simple (GinInst.kin.move (markedIsoEquiv T p) (L h)) ↔
      simple (GinInst.kin.move p h) := by rw [← he, simple_mapConf]
  by_cases hc : simple p.1 ∧ simple (GinInst.kin.move p h)
  · simpa only [moveD, h₁, h₂, hc, and_self, ite_true] using he
  · simp only [moveD, h₁, h₂, hc, ite_false]
    rfl

private theorem common_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (f : Conf → ℝ) (η : Conf) :
    kinD.D (f ∘ mapConf L.toIsometryEquiv) η =
      L.symm (kinD.D f (mapConf L.toIsometryEquiv η)) := by
  unfold Ginibre.Static.Kinematics.D
  have h : (fun a : ℂ => (f ∘ mapConf L.toIsometryEquiv) (kinD.shift a η)) =
      (fun b : ℂ => f (kinD.shift b (mapConf L.toIsometryEquiv η))) ∘ L :=
    funext fun a => congrArg f (mapConf_kinD_shift_linear L a η)
  rw [h, gradient_comp_linearIsometryEquiv, map_zero]

private theorem occurrence_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (f : Conf → ℝ) (p : Conf × ℂ) :
    kinD.grad (f ∘ mapConf L.toIsometryEquiv) p =
      L.symm (kinD.grad f (markedIsoEquiv L.toIsometryEquiv p)) := by
  unfold Ginibre.Static.Kinematics.grad
  have h : (fun a : ℂ => (f ∘ mapConf L.toIsometryEquiv) (kinD.move p a)) =
      (fun b : ℂ => f (kinD.move (markedIsoEquiv L.toIsometryEquiv p) b)) ∘ L :=
    funext fun a => congrArg f (mapConf_kinD_move_linear L p a)
  rw [h, gradient_comp_linearIsometryEquiv, map_zero]

private def valuePullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) : V →ₗᵢ[ℝ] V :=
  Lp.compMeasurePreservingₗᵢ ℝ (mapConf L.toIsometryEquiv)
    (measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero)

private theorem markedPreserving (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving (markedIsoEquiv L.toIsometryEquiv) GinInst.νs GinInst.νs :=
  measurePreserving_markedIsoEquiv_of_marking _ L.map_zero GinInst.ginMarkingId

private def derivativePullback {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) {r : α → α} (hr : MeasurePreserving r μ μ) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (L.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ r hr).toContinuousLinearMap

private theorem ae_derivativePullback {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) {r : α → α} (hr : MeasurePreserving r μ μ) (g : Lp ℂ 2 μ) :
    derivativePullback L hr g =ᵐ[μ] fun x => L.symm (g (r x)) := by
  refine (ContinuousLinearMap.coeFn_compLpL _ _).trans ?_
  exact (Lp.coeFn_compMeasurePreserving _ _).fun_comp L.symm

private theorem norm_derivativePullback {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) {r : α → α} (hr : MeasurePreserving r μ μ) (g : Lp ℂ 2 μ) :
    ‖derivativePullback L hr g‖ = ‖g‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_derivativePullback L hr g)]
  have he : (fun x => L.symm ((Lp.compMeasurePreserving r hr g) x)) =ᵐ[μ]
      fun x => L.symm (g (r x)) := (Lp.coeFn_compMeasurePreserving g hr).fun_comp L.symm
  rw [← eLpNorm_congr_ae he]
  have hn : eLpNorm (fun x => L.symm ((Lp.compMeasurePreserving r hr g) x)) 2 μ =
      eLpNorm (⇑(Lp.compMeasurePreserving r hr g)) 2 μ := by
    refine eLpNorm_congr_norm_ae (L.symm.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) (Lp.aestronglyMeasurable _) ?_
    exact ae_of_all _ fun _ => L.symm.norm_map _
  rw [hn, ← Lp.norm_def, Lp.norm_compMeasurePreserving _ hr]

private def triplePullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) : (V × Der) →L[ℝ] (V × Der) :=
  (valuePullback L).toContinuousLinearMap.prodMap
    ((derivativePullback L (measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero)).prodMap
      (derivativePullback L (markedPreserving L)))

private theorem triplePullback_raw (L : ℂ ≃ₗᵢ[ℝ] ℂ) {g : V × Der}
    (hg : g ∈ rawRelativeSectorGraph) : triplePullback L g ∈ rawRelativeSectorGraph := by
  change g ∈ coreGraph palmLaw GinInst.νs kinD Csector at hg
  change triplePullback L g ∈ coreGraph palmLaw GinInst.νs kinD Csector
  obtain ⟨_, ⟨f, hf, rfl⟩, hv, hd, hz⟩ := hg
  let r := mapConf L.toIsometryEquiv
  let s := markedIsoEquiv L.toIsometryEquiv
  let hr : MeasurePreserving r palmLaw palmLaw := measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
  let hs : MeasurePreserving s GinInst.νs GinInst.νs := markedPreserving L
  refine ⟨kinD.trialOf (f ∘ r), ⟨f ∘ r, mapConf_comp_mem_Csector L hf, rfl⟩, ?_, ?_, ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving g.1 hr).trans (hr.quasiMeasurePreserving.ae_eq_comp hv)
  · exact (ae_derivativePullback L hr g.2.1).trans
      (((hr.quasiMeasurePreserving.ae_eq_comp hd).fun_comp L.symm).trans
        (ae_of_all _ fun η => (common_pullback L f η).symm))
  · exact (ae_derivativePullback L hs g.2.2).trans
      (((hs.quasiMeasurePreserving.ae_eq_comp hz).fun_comp L.symm).trans
        (ae_of_all _ fun p => (occurrence_pullback L f p).symm))

open private raw_topologicalClosure_eq from Ginibre.Dyn.RelClosable

private theorem triplePullback_closed (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    triplePullback L (tripleCLM u) ∈ relativeSectorGraph := by
  have h : tripleCLM u ∈ rawRelativeSectorGraph.topologicalClosure := by
    rw [raw_topologicalClosure_eq]
    exact triple_mem_graph u
  rw [← raw_topologicalClosure_eq]
  exact map_mem_closure (triplePullback L).continuous h (fun _ h => triplePullback_raw L h)

private def graphPullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) : RelDom :=
  ofGraph (triplePullback L (tripleCLM u)) (triplePullback_closed L u)

private theorem triple_graphPullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    tripleCLM (graphPullback L u) = triplePullback L (tripleCLM u) :=
  triple_ofGraph _ _

/-- Pull back the value by a planar orthogonal map and pull back both gradients
with the inverse map on their vector values. This preserves the relative graph norm. -/
def orthogonalPullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) : RelDom →ₗᵢ[ℝ] RelDom where
  toFun := graphPullback L
  map_add' u v := by
    apply relativeForm.injective
    change (tripleCLM (graphPullback L (u + v))).1 =
      (tripleCLM (graphPullback L u + graphPullback L v)).1
    rw [map_add, triple_graphPullback, triple_graphPullback, triple_graphPullback, map_add, map_add]
  map_smul' c u := by
    apply relativeForm.injective
    change (tripleCLM (graphPullback L (c • u))).1 =
      (tripleCLM (c • graphPullback L u)).1
    rw [map_smul, triple_graphPullback, triple_graphPullback, map_smul, map_smul]
  norm_map' u := by
    show ‖graphPullback L u‖ = ‖u‖
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [graph_norm_sq, graph_norm_sq]
    change ‖(tripleCLM (graphPullback L u)).1‖ ^ 2 +
        (‖(tripleCLM (graphPullback L u)).2.1‖ ^ 2 +
          ‖(tripleCLM (graphPullback L u)).2.2‖ ^ 2) / 2 = _
    rw [triple_graphPullback]
    change ‖valuePullback L (val u)‖ ^ 2 +
        (‖derivativePullback L (measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero)
              (commonDer u)‖ ^ 2 +
          ‖derivativePullback L (markedPreserving L) (occDer u)‖ ^ 2) / 2 = _
    rw [(valuePullback L).norm_map, norm_derivativePullback, norm_derivativePullback]

theorem orthogonalPullback_value (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    val (orthogonalPullback L u) =ᵐ[palmLaw] fun η => val u (mapConf L.toIsometryEquiv η) := by
  change (⇑(tripleCLM (graphPullback L u)).1) =ᵐ[palmLaw] _
  rw [triple_graphPullback]
  exact Lp.coeFn_compMeasurePreserving _ _

theorem orthogonalPullback_commonDer (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    commonDer (orthogonalPullback L u) =ᵐ[palmLaw]
      fun η => L.symm (commonDer u (mapConf L.toIsometryEquiv η)) := by
  change (⇑(tripleCLM (graphPullback L u)).2.1) =ᵐ[palmLaw] _
  rw [triple_graphPullback]
  exact ae_derivativePullback L _ _

theorem orthogonalPullback_occDer (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    occDer (orthogonalPullback L u) =ᵐ[GinInst.νs]
      fun p => L.symm (occDer u (markedIsoEquiv L.toIsometryEquiv p)) := by
  change (⇑(tripleCLM (graphPullback L u)).2.2) =ᵐ[GinInst.νs] _
  rw [triple_graphPullback]
  exact ae_derivativePullback L _ _

private theorem orthogonalPullback_inverse (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : RelDom) :
    orthogonalPullback L (orthogonalPullback L.symm u) = u := by
  apply relativeForm.injective
  apply Lp.ext
  refine (orthogonalPullback_value L _).trans ?_
  have hm := measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
  have h := hm.quasiMeasurePreserving.ae_eq_comp (orthogonalPullback_value L.symm u)
  refine h.trans (ae_of_all _ fun η => ?_)
  exact congrArg (val u) (mapConf_symm_mapConf L.toIsometryEquiv η)

/-- Rotation pullback on the relative graph. -/
def rotateRelative (a : Circle) : RelDom →ₗᵢ[ℝ] RelDom :=
  orthogonalPullback (rotation a)

/-- Horizontal reflection on the relative graph. -/
def reflectRelative : RelDom →ₗᵢ[ℝ] RelDom :=
  orthogonalPullback Complex.conjLIE

private theorem rotation_symm_eq (a : Circle) : (rotation a).symm = rotation a⁻¹ := by
  ext z
  rw [← inv_inv a, rotation_inv_symm_apply, rotation_apply]
  simp

private theorem conjugation_symm_eq : Complex.conjLIE.symm = Complex.conjLIE := by
  ext z
  exact Complex.conjLIE.symm_apply_eq.mpr (by simp)

private theorem rotateRelative_inverse (a : Circle) (u : RelDom) :
    rotateRelative a (rotateRelative a⁻¹ u) = u := by
  simpa only [rotateRelative, rotation_symm_eq] using orthogonalPullback_inverse (rotation a) u

private theorem reflectRelative_inverse (u : RelDom) : reflectRelative (reflectRelative u) = u := by
  simpa only [reflectRelative, conjugation_symm_eq] using orthogonalPullback_inverse Complex.conjLIE u

private theorem ae_rotate_add (a : Circle) (v : RelDom) :
    val (rotateRelative a v + rotateRelative a⁻¹ v) =ᵐ[palmLaw] fun η =>
      val v (rotConf a η) + val v (rotConf a⁻¹ η) := by
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans
    ((orthogonalPullback_value _ v).add (orthogonalPullback_value _ v))

private theorem rotate_add_eq_smul_iff (a : Circle) (v : RelDom) (c : ℝ) :
    rotateRelative a v + rotateRelative a⁻¹ v = c • v ↔
    ∀ᵐ η ∂palmLaw, val v (rotConf a η) + val v (rotConf a⁻¹ η) = c * val v η := by
  have h : val (c • v) =ᵐ[palmLaw] fun η => c * val v η := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  constructor
  · intro he
    exact (ae_rotate_add a v).symm.trans (he ▸ h)
  · intro he
    apply relativeForm.injective
    apply Lp.ext
    filter_upwards [ae_rotate_add a v, he, h] with η h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)

theorem firstHarmonic_iff_rotateRelative (v : RelDom) :
    FirstHarmonic v ↔ ∀ a : Circle,
      rotateRelative a v + rotateRelative a⁻¹ v = (2 * (a : ℂ).re) • v :=
  forall_congr' fun a => (rotate_add_eq_smul_iff a v _).symm

theorem reflectionEven_iff_reflectRelative (v : RelDom) :
    ReflectionEven v ↔ reflectRelative v = v := by
  change (val v ∘ mapConf Complex.conjLIE.toIsometryEquiv =ᵐ[palmLaw] val v) ↔ _
  constructor
  · intro h
    exact relativeForm.injective (Lp.ext ((orthogonalPullback_value _ v).trans h))
  · intro h
    exact (orthogonalPullback_value Complex.conjLIE v).symm.trans
      (by rw [← reflectRelative, h])

private theorem inner_rotateRelative (a : Circle) (u v : RelDom) :
    inner ℝ (rotateRelative a u) v = inner ℝ u (rotateRelative a⁻¹ v) := by
  have h := LinearIsometry.inner_map_map (𝕜 := ℝ) (E := RelDom) (E' := RelDom)
    (rotateRelative a) u (rotateRelative a⁻¹ v)
  rwa [rotateRelative_inverse] at h

private theorem inner_reflectRelative (u v : RelDom) :
    inner ℝ (reflectRelative u) v = inner ℝ u (reflectRelative v) := by
  have h := LinearIsometry.inner_map_map (𝕜 := ℝ) (E := RelDom) (E' := RelDom)
    reflectRelative u (reflectRelative v)
  rwa [reflectRelative_inverse] at h

private def realHarmonicEven : Submodule ℝ RelDom where
  carrier := {v | FirstHarmonic v ∧ ReflectionEven v}
  zero_mem' := by
    exact ⟨(firstHarmonic_iff_rotateRelative 0).2 (by simp),
      (reflectionEven_iff_reflectRelative 0).2 (map_zero _)⟩
  add_mem' {u v} hu hv := by
    obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨(firstHarmonic_iff_rotateRelative _).2 fun a => ?_,
      (reflectionEven_iff_reflectRelative _).2 ?_⟩
    rw [map_add, map_add, smul_add, ← (firstHarmonic_iff_rotateRelative u).1 hu a,
      ← (firstHarmonic_iff_rotateRelative v).1 hv a]
    abel
    rw [map_add, (reflectionEven_iff_reflectRelative u).1 hu',
      (reflectionEven_iff_reflectRelative v).1 hv']
  smul_mem' c u hu := by
    obtain ⟨hu, hu'⟩ := hu
    refine ⟨(firstHarmonic_iff_rotateRelative _).2 fun a => ?_,
      (reflectionEven_iff_reflectRelative _).2 ?_⟩
    rw [map_smul, map_smul, ← smul_add, (firstHarmonic_iff_rotateRelative u).1 hu, smul_comm]
    rw [map_smul, (reflectionEven_iff_reflectRelative u).1 hu']

/-! ### Symmetry of the Gaussian tuple sums -/

private theorem mult_mapConf_eq (T : ℂ ≃ᵢ ℂ) (η : Conf) (z : ℂ) :
    mult (mapConf T η) (T z) = mult η z := by
  rw [← Nat.cast_inj (R := ℝ≥0∞), mult_cast, mult_cast,
    mapConf_apply _ _ (measurableSet_singleton _)]
  congr 1
  ext w
  simp [T.injective.eq_iff]

private def occCongr (T : ℂ ≃ᵢ ℂ) (η : Conf) : Occ η ≃ Occ (mapConf T η) :=
  Equiv.sigmaCongr T.toEquiv fun z => finCongr (mult_mapConf_eq T η z).symm

private def tupleCongr (T : ℂ ≃ᵢ ℂ) (η : Conf) (k : ℕ) :
    (Fin k ↪ Occ η) ≃ (Fin k ↪ Occ (mapConf T η)) :=
  Equiv.embeddingCongr (Equiv.refl _) (occCongr T η)

private def trialLegValue (l : Leg) (z : ℂ) : ℂ :=
  z ^ l.p * (star z) ^ l.q * (Real.exp (-((l.num : ℝ) / l.den) * ‖z‖ ^ 2) : ℂ)

private def degree (l : List Leg) : ℤ := (l.map fun i => (i.p : ℤ) - i.q).sum

private theorem degree_eq_sum (l : List Leg) :
    degree l = ∑ j : Fin l.length, (((l.get j).p : ℤ) - (l.get j).q) := by
  let f : Leg → ℤ := fun i => (i.p : ℤ) - i.q
  have he : l.map f = List.ofFn (fun j : Fin l.length => f (l.get j)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.get_eq_getElem]
  change (l.map f).sum = ∑ j : Fin l.length, f (l.get j)
  rw [he, List.sum_ofFn]

private theorem zpow_degree_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (a : Circle) : (a : ℂ) ^ (∑ j ∈ s, f j) = ∏ j ∈ s, (a : ℂ) ^ f j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, zpow_add₀ (Circle.coe_ne_zero a), ih]

private theorem trialLegValue_rot (l : Leg) (a : Circle) (z : ℂ) :
    trialLegValue l (rotIso a z) =
      (a : ℂ) ^ ((l.p : ℤ) - l.q) * trialLegValue l z := by
  have hnorm : ‖(a : ℂ) * z‖ = ‖z‖ := (rotation a).norm_map z
  have hstar : star (a : ℂ) = (a : ℂ)⁻¹ := (Circle.coe_inv_eq_conj a).symm
  unfold trialLegValue
  simp only [hnorm, rotIso_apply, mul_pow, star_mul', hstar, inv_pow,
    zpow_sub₀ (Circle.coe_ne_zero a), zpow_natCast, div_eq_mul_inv]
  ring

private theorem trialTerm_rot (l : List Leg) (a : Circle) (η : Conf)
    (i : Fin l.length ↪ Occ η) :
    trialTerm l (rotConf a η) (tupleCongr (rotIso a) η l.length i) =
      (a : ℂ) ^ degree l * trialTerm l η i := by
  change (∏ j : Fin l.length, trialLegValue (l.get j) (rotIso a (i j).1)) =
    (a : ℂ) ^ degree l * ∏ j : Fin l.length, trialLegValue (l.get j) (i j).1
  simp only [trialLegValue_rot, Finset.prod_mul_distrib, degree_eq_sum, zpow_degree_sum]

private theorem trialSum_rot (l : List Leg) (a : Circle) (η : Conf) :
    (∑' i, trialTerm l (rotConf a η) i) = (a : ℂ) ^ degree l * ∑' i, trialTerm l η i := by
  calc
    _ = ∑' i, trialTerm l (rotConf a η) (tupleCongr (rotIso a) η l.length i) :=
      ((tupleCongr (rotIso a) η l.length).tsum_eq
        (trialTerm l (mapConf (rotIso a) η))).symm
    _ = ∑' i, (a : ℂ) ^ degree l * trialTerm l η i := tsum_congr (trialTerm_rot l a η)
    _ = _ := tsum_mul_left

private theorem trialLegValue_conj (l : Leg) (z : ℂ) :
    trialLegValue l (Complex.conjLIE z) = star (trialLegValue l z) := by
  unfold trialLegValue
  rw [Complex.conjLIE.norm_map]
  simp only [Complex.conjLIE_apply, Complex.star_def, map_mul, map_pow, Complex.conj_conj,
    Complex.conj_ofReal]

private theorem trialSum_conj (l : List Leg) (η : Conf) (hs : Summable (trialTerm l η)) :
    (∑' i, trialTerm l (mapConf Complex.conjLIE.toIsometryEquiv η) i) =
      star (∑' i, trialTerm l η i) := by
  rw [← (tupleCongr Complex.conjLIE.toIsometryEquiv η l.length).tsum_eq]
  have ht (i : Fin l.length ↪ Occ η) :
      trialTerm l (mapConf Complex.conjLIE.toIsometryEquiv η)
        (tupleCongr Complex.conjLIE.toIsometryEquiv η l.length i) = star (trialTerm l η i) := by
    change (∏ j : Fin l.length, trialLegValue (l.get j) (Complex.conjLIE (i j).1)) =
      star (∏ j : Fin l.length, trialLegValue (l.get j) (i j).1)
    simp only [trialLegValue_conj, Complex.star_def, map_prod]
  simp_rw [ht]
  exact (Complex.conjCLE.toContinuousLinearMap.map_tsum hs).symm

private def swapLeg (l : Leg) : Leg := ⟨l.q, l.p, l.num, l.den⟩

private theorem degree_swap (l : List Leg) : degree (l.map swapLeg) = -degree l := by
  induction l with
  | nil => simp [degree]
  | cons a l ih =>
    change ((a.q : ℤ) - a.p) + degree (l.map swapLeg) = -(((a.p : ℤ) - a.q) + degree l)
    rw [ih]
    ring

private theorem swap_trial_eq (l : List Leg) (η : Conf)
    (i : Fin l.length ↪ Occ η) :
    trialTerm (l.map swapLeg) η
      (Equiv.embeddingCongr (finCongr (List.length_map (f := swapLeg)).symm)
        (Equiv.refl _) i) = star (trialTerm l η i) := by
  let e : Fin l.length ≃ Fin (l.map swapLeg).length := finCongr (List.length_map (f := swapLeg)).symm
  unfold trialTerm
  simp only [Complex.star_def, map_prod]
  symm
  apply Fintype.prod_equiv e
  intro j
  have hleg : (l.map swapLeg).get (e j) = swapLeg (l.get j) := by
    simp [e, List.get_eq_getElem]
  simp only [hleg]
  change star (trialLegValue (l.get j) (i j).1) = trialLegValue (swapLeg (l.get j)) (i j).1
  simp only [trialLegValue, swapLeg, Complex.star_def, map_mul, map_pow, Complex.conj_conj,
    Complex.conj_ofReal]
  ring

private theorem swap_sum (l : List Leg) (η : Conf) (hs : Summable (trialTerm l η)) :
    Summable (trialTerm (l.map swapLeg) η) ∧
    (∑' i, trialTerm (l.map swapLeg) η i) = star (∑' i, trialTerm l η i) := by
  let e := Equiv.embeddingCongr (finCongr (List.length_map (f := swapLeg) (as := l)).symm)
    (Equiv.refl (Occ η))
  have he : trialTerm (l.map swapLeg) η ∘ e = fun i => star (trialTerm l η i) :=
    funext (swap_trial_eq l η)
  refine ⟨e.summable_iff.mp ?_, ?_⟩
  · rw [he]
    exact Complex.conjCLE.toContinuousLinearMap.summable hs
  · rw [← e.tsum_eq, ← Function.comp_def, he]
    exact (Complex.conjCLE.toContinuousLinearMap.map_tsum hs).symm

private theorem add_inv_zpow (a : Circle) (n : ℤ) :
    (a : ℂ) ^ n + (↑a⁻¹ : ℂ) ^ n = ((2 * ((a : ℂ) ^ n).re : ℝ) : ℂ) := by
  rw [Circle.coe_inv_eq_conj, ← map_zpow₀]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, add_neg_cancel]

private theorem rotation_eigen {l : List Leg} {v : RelDom} {π : ℂ → ℝ}
    (hπ : π = Complex.re ∨ π = Complex.im)
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧
      val v η = π (∑' i, trialTerm l η i)) (a : Circle) :
    rotateRelative a v + rotateRelative a⁻¹ v = (2 * ((a : ℂ) ^ degree l).re) • v := by
  apply (rotate_add_eq_smul_iff a v _).2
  filter_upwards [hv, (measurePreserving_rotConf_palmLaw a).quasiMeasurePreserving.ae hv,
    (measurePreserving_rotConf_palmLaw a⁻¹).quasiMeasurePreserving.ae hv] with η h hb hc
  rw [hb.2, hc.2, h.2, trialSum_rot, trialSum_rot]
  let z := ∑' i, trialTerm l η i
  have he : (a : ℂ) ^ degree l * z + (↑a⁻¹ : ℂ) ^ degree l * z =
      ((2 * ((a : ℂ) ^ degree l).re : ℝ) : ℂ) * z := by
    rw [← add_mul, add_inv_zpow]
  rcases hπ with rfl | rfl
  · simpa only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using congrArg Complex.re he
  · simpa only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] using congrArg Complex.im he

private theorem reflect_eigen_re {l : List Leg} {v : RelDom}
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧
      val v η = (∑' i, trialTerm l η i).re) : ReflectionEven v := by
  let r := mapConf Complex.conjLIE.toIsometryEquiv
  have hm : MeasurePreserving r palmLaw palmLaw := measurePreserving_mapConf_palmLaw _ (by simp)
  filter_upwards [hv, hm.quasiMeasurePreserving.ae hv] with η h hr
  rw [hr.2, h.2, trialSum_conj l η h.1]
  exact Complex.conj_re _

private theorem reflect_eigen_im {l : List Leg} {v : RelDom}
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧
      val v η = (∑' i, trialTerm l η i).im) : reflectRelative v = -v := by
  let r := mapConf Complex.conjLIE.toIsometryEquiv
  have hm : MeasurePreserving r palmLaw palmLaw := measurePreserving_mapConf_palmLaw _ (by simp)
  apply relativeForm.injective
  rw [reflectRelative, map_neg]
  apply Lp.ext
  filter_upwards [orthogonalPullback_value Complex.conjLIE v, Lp.coeFn_neg (val v),
    hv, hm.quasiMeasurePreserving.ae hv] with η h₁ h₂ h hr
  rw [h₁, h₂]
  change val v (r η) = -val v η
  rw [hr.2, h.2, trialSum_conj l η h.1]
  exact Complex.conj_im _

private theorem cos_power_exp (n : ℤ) (t : ℝ) :
    ((Circle.exp t : ℂ) ^ n).re = Real.cos ((n : ℝ) * t) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul, ← mul_assoc,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem exists_rotation_separating (n : ℤ) (hn : n.natAbs ≠ 1) :
    ∃ a : Circle, ((a : ℂ) ^ n).re ≠ (a : ℂ).re := by
  let t : ℝ := 1 / ((n.natAbs : ℝ) + 1)
  have ht : 0 < t := by positivity
  have hs : (n.natAbs : ℝ) * t ≤ 1 := by
    dsimp [t]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have ht' : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n.natAbs]
  have hcos : Real.cos ((n : ℝ) * t) = Real.cos ((n.natAbs : ℝ) * t) := by
    rcases Int.natAbs_eq n with he | he
    · have h : (n : ℝ) = (n.natAbs : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun j : ℤ => (j : ℝ)) he
      rw [h]
    · have h : (n : ℝ) = -(n.natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun j : ℤ => (j : ℝ)) he
      rw [h, neg_mul, Real.cos_neg]
  refine ⟨Circle.exp t, ?_⟩
  rw [cos_power_exp, hcos, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  intro h
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc := Real.strictAntiOn_cos.injOn
    ⟨by positivity, hs.trans hpi⟩ ⟨ht.le, ht'.trans hpi⟩ h
  have hc' : ((n.natAbs : ℝ) - 1) * t = 0 := by linarith
  have hm : (n.natAbs : ℝ) = 1 := by
    have := (mul_eq_zero.mp hc').resolve_right ht.ne'
    linarith
  exact hn (by exact_mod_cast hm)

private theorem gaussian_mem_symmetry {v : RelDom} (hv : v ∈ gaussianFactorialVectors) :
    v ∈ realHarmonicEven := by
  obtain ⟨l, hl, he⟩ := hv
  have hd : degree l = 1 := hl.2.2
  obtain h := rotation_eigen (Or.inl rfl) he
  simp only [hd, zpow_one] at h
  exact ⟨(firstHarmonic_iff_rotateRelative _).2 h, reflect_eigen_re he⟩

private instance realHarmonicEven_hasProjection :
    Submodule.HasOrthogonalProjection (𝕜 := ℝ) (E := RelDom) realHarmonicEven := by
  let : CompleteSpace realHarmonicEven :=
    isClosed_firstHarmonic_reflectionEven.completeSpace_coe
  infer_instance

private structure SymmetryProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) where
  projection : E →L[ℝ] E
  fixed_iff (v : E) : projection v = v ↔ v ∈ K
  zero_of_orthogonal (v : E) : v ∈ Kᗮ → projection v = 0

private def SymmetryProjection.ofSubmodule {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] : SymmetryProjection K where
  projection := K.starProjection
  fixed_iff _ := Submodule.starProjection_eq_self_iff
  zero_of_orthogonal _ hv := congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv)

private def evenProjectionData : SymmetryProjection (E := RelDom) realHarmonicEven :=
  SymmetryProjection.ofSubmodule (E := RelDom) realHarmonicEven

/-- Orthogonal projection in the pinned graph norm onto the real first harmonic
which is invariant under horizontal reflection. -/
def firstEvenProjection : RelDom →L[ℝ] RelDom := evenProjectionData.projection

theorem firstEvenProjection_eq_self (v : RelDom) :
    firstEvenProjection v = v ↔ FirstHarmonic v ∧ ReflectionEven v := by
  change _ ↔ v ∈ realHarmonicEven
  exact evenProjectionData.fixed_iff v

private theorem orthogonal_of_rotation_eigen (v : RelDom) (a : Circle) (c : ℝ)
    (hc : c ≠ 2 * (a : ℂ).re)
    (hv : rotateRelative a v + rotateRelative a⁻¹ v = c • v) :
    v ∈ (Submodule.orthogonal (𝕜 := ℝ) realHarmonicEven) := by
  apply (Submodule.mem_orthogonal (𝕜 := ℝ) _ _).2
  intro u hu
  have he := (firstHarmonic_iff_rotateRelative u).1 hu.1 a
  have h : inner ℝ (rotateRelative a u + rotateRelative a⁻¹ u) v =
      inner ℝ u (rotateRelative a v + rotateRelative a⁻¹ v) := by
    rw [inner_add_left, inner_add_right, inner_rotateRelative, inner_rotateRelative, inv_inv]
    ring
  let ca : ℝ := 2 * (a : ℂ).re
  have ha : rotateRelative a u + rotateRelative a⁻¹ u = ca • u := he
  rw [ha, hv] at h
  have hh : ca * inner ℝ u v = c * inner ℝ u v :=
    (real_inner_smul_left (F := RelDom) u v ca).symm.trans
      (h.trans (real_inner_smul_right (F := RelDom) u v c))
  by_contra hne
  exact hc (mul_right_cancel₀ hne hh.symm)

private theorem orthogonal_of_reflection_odd (v : RelDom)
    (hv : reflectRelative v = -v) : v ∈ (Submodule.orthogonal (𝕜 := ℝ) realHarmonicEven) := by
  apply (Submodule.mem_orthogonal (𝕜 := ℝ) _ _).2
  intro u hu
  have h := inner_reflectRelative u v
  rw [(reflectionEven_iff_reflectRelative u).1 hu.2, hv, inner_neg_right] at h
  linarith

private theorem starProjection_zero_of_orthogonal {v : RelDom}
    (hv : v ∈ (Submodule.orthogonal (𝕜 := ℝ) realHarmonicEven)) :
    firstEvenProjection v = 0 :=
  evenProjectionData.zero_of_orthogonal v hv

private theorem gaussian_of_degree_one {l : List Leg} {v : RelDom}
    (hlegal : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den)
    (hd : degree l = 1)
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ val v η = (∑' i, trialTerm l η i).re) :
    v ∈ gaussianFactorialVectors := by
  refine ⟨l, ⟨?_, hlegal, hd⟩, hv⟩
  rintro rfl
  simp [degree] at hd

private theorem gaussian_of_degree_neg_one {l : List Leg} {v : RelDom}
    (hlegal : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den)
    (hd : degree l = -1)
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ val v η = (∑' i, trialTerm l η i).re) :
    v ∈ gaussianFactorialVectors := by
  apply gaussian_of_degree_one (l := l.map swapLeg)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact hlegal a ha
  · rw [degree_swap, hd]
    norm_num
  · filter_upwards [hv] with η h
    obtain ⟨hs, he⟩ := swap_sum l η h.1
    exact ⟨hs, by rw [h.2, he]; exact (Complex.conj_re _).symm⟩

theorem firstEvenProjection_trial_mem_span {l : List Leg} {v : RelDom} {π : ℂ → ℝ}
    (hlegal : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den)
    (hπ : π = Complex.re ∨ π = Complex.im)
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ val v η = π (∑' i, trialTerm l η i)) :
    firstEvenProjection v ∈ Submodule.span ℝ gaussianFactorialVectors := by
  rcases hπ with rfl | rfl
  · by_cases hd : (degree l).natAbs = 1
    · have hg : v ∈ gaussianFactorialVectors := by
        rcases Int.natAbs_eq_iff.mp hd with he | he
        · exact gaussian_of_degree_one hlegal he hv
        · exact gaussian_of_degree_neg_one hlegal he hv
      rw [(firstEvenProjection_eq_self _).2 (gaussian_mem_symmetry hg)]
      exact Submodule.subset_span hg
    · obtain ⟨a, ha⟩ := exists_rotation_separating (degree l) hd
      have hc : 2 * ((a : ℂ) ^ degree l).re ≠ 2 * (a : ℂ).re := by
        intro he
        apply ha
        linarith
      rw [starProjection_zero_of_orthogonal
        (orthogonal_of_rotation_eigen v a _ hc (rotation_eigen (Or.inl rfl) hv a))]
      exact Submodule.zero_mem _
  · rw [starProjection_zero_of_orthogonal (orthogonal_of_reflection_odd v (reflect_eigen_im hv))]
    exact Submodule.zero_mem _

/-- Projecting the unrestricted Gaussian trial span gives exactly the prescribed
real, degree-one Gaussian factorial span. -/
theorem firstEvenProjection_map_span :
    Submodule.map firstEvenProjection.toLinearMap
      (Submodule.span ℝ {v : RelDom | ∃ l : List Leg,
        (∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den) ∧
        ∃ π : ℂ → ℝ, (π = Complex.re ∨ π = Complex.im) ∧
        ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ val v η = π (∑' i, trialTerm l η i)}) =
      Submodule.span ℝ gaussianFactorialVectors := by
  rw [LinearMap.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨l, hl, π, hπ, hval⟩, rfl⟩
    exact firstEvenProjection_trial_mem_span hl hπ hval
  · apply Submodule.span_mono
    rintro v ⟨l, hl, hval⟩
    exact ⟨v, ⟨l, hl.2.1, Complex.re, Or.inl rfl, hval⟩,
      (firstEvenProjection_eq_self v).2 (gaussian_mem_symmetry ⟨l, hl, hval⟩)⟩

/-- The exact reflection-even density target follows from all-harmonic Gaussian
density by a continuous projection in the relative graph norm. -/
theorem gaussianReflectionDensity_of_allHarmonic (h : AllHarmonicGaussianDensity) :
    GaussianReflectionDensity := by
  change closure (Submodule.span ℝ gaussianFactorialVectors : Set RelDom) =
    (realHarmonicEven : Set RelDom)
  apply le_antisymm
  · apply isClosed_firstHarmonic_reflectionEven.closure_subset_iff.mpr
    exact Submodule.span_le.mpr fun _ hv => gaussian_mem_symmetry hv
  · intro u hu
    have hw : firstEvenProjection u ∈ closure (Submodule.span ℝ gaussianFactorialVectors : Set RelDom) := by
      refine map_mem_closure firstEvenProjection.continuous (h u) ?_
      intro v hv
      rw [← firstEvenProjection_map_span]
      exact Submodule.mem_map_of_mem hv
    rwa [(firstEvenProjection_eq_self u).2 hu] at hw

end
end Ginibre.Fluct.Palm
