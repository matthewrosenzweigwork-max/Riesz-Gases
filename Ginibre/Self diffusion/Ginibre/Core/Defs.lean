import Ginibre.Limit.Simple
import Ginibre.Static.Clip
import Ginibre.Limit.Invariance
import Ginibre.Limit.Palm











namespace Ginibre.Core

open MeasureTheory Filter Topology Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite GinibreLimit.Simple
open GinibrePalm GinibreLimit.Invariance Ginibre.Static
open scoped ContDiff ENNReal

noncomputable section

/-! ## Definitions -/

/-- (C-L) locality radius `R`: `g` sees only `ξ|B(0,R)`. -/
def IsLocal (R : ℝ) (g : Conf → ℝ) : Prop :=
  ∀ ξ ξ' : Conf, ξ.toMeasure.restrict (Metric.ball 0 R) = ξ'.toMeasure.restrict (Metric.ball 0 R) →
    g ξ = g ξ'

/-- Joint smoothness near distinct tuples (C-BC, empty-exterior form). -/
def DistSmooth (g : Conf → ℝ) : Prop :=
  ∀ N : ℕ, ContDiffOn ℝ ∞ (fun x : Fin N → ℂ => g (ofTuple x)) {x | Function.Injective x}

/-- Full sector smoothness (C-SS, empty-exterior form). -/
def FullSmooth (g : Conf → ℝ) : Prop :=
  ∀ N : ℕ, ContDiff ℝ ∞ (fun x : Fin N → ℂ => g (ofTuple x))

/-- The core class `𝒞_dist`. -/
def Cdist : Set (Conf → ℝ) := {g | Measurable g ∧ (∃ R, IsLocal R g) ∧ DistSmooth g}

/-- The sector core class. -/
def Csector : Set (Conf → ℝ) := {g | Measurable g ∧ (∃ R, IsLocal R g) ∧ FullSmooth g}

/-! ## O-OPEN -/

/-- O-OPEN: the injective tuples form an open set. -/
theorem isOpen_injective (N : ℕ) : IsOpen {x : Fin N → ℂ | Function.Injective x} := by
  have : {x : Fin N → ℂ | Function.Injective x} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≠ j, {x : Fin N → ℂ | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter]
    constructor
    · intro h a b hab hx; exact hab (h hx)
    · intro h a b hx; by_contra hab; exact h a b hab hx
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply _) (continuous_apply _)

/-! ## `ofTuple`: multiplicities, simplicity, equivariance -/

lemma toMeasure_ofTuple_singleton {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    (ofTuple x).toMeasure {z} = ((Finset.univ.filter fun j => x j = z).card : ℝ≥0∞) := by
  rw [ofTuple_toMeasure, conf_apply_eq_card x (measurableSet_singleton z)]
  simp

/-- A tuple is injective iff its configuration is simple. -/
theorem simple_ofTuple_iff {N : ℕ} (x : Fin N → ℂ) : simple (ofTuple x) ↔ Function.Injective x := by
  have key : ∀ z, mult (ofTuple x) z = (Finset.univ.filter fun j => x j = z).card := by
    intro z
    have h := mult_cast (ofTuple x) z
    rw [toMeasure_ofTuple_singleton] at h
    exact_mod_cast h
  constructor
  · intro h i j hij
    by_contra hne
    have h1 := h (x i)
    rw [key] at h1
    have : ({i, j} : Finset (Fin N)) ⊆ Finset.univ.filter fun k => x k = x i := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact hij.symm
    have h2 := Finset.card_le_card this
    rw [Finset.card_pair hne] at h2
    omega
  · intro h z
    rw [key]
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h (ha.trans hb.symm)

/-- `mapConf T (ofTuple x) = ofTuple (T ∘ x)`. -/
theorem mapConf_ofTuple (T : ℂ ≃ᵢ ℂ) {N : ℕ} (x : Fin N → ℂ) :
    mapConf T (ofTuple x) = ofTuple (fun i => T (x i)) := by
  refine Conf.ext ?_
  show Measure.map T (Ginibre.Finite.conf x) = Ginibre.Finite.conf (fun i => T (x i))
  simp only [Ginibre.Finite.conf]
  rw [Measure.map_finset_sum' T.continuous.measurable.aemeasurable]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Measure.map_dirac' T.continuous.measurable (x j)

/-- `shift a (ofTuple x) = ofTuple (x + a)`. -/
theorem shift_ofTuple (a : ℂ) {N : ℕ} (x : Fin N → ℂ) :
    shift a (ofTuple x) = ofTuple (fun i => x i + a) :=
  mapConf_ofTuple (IsometryEquiv.addRight a) x

/-- Simplicity is invariant under Euclidean isometries. -/
theorem simple_mapConf (T : ℂ ≃ᵢ ℂ) (ξ : Conf) : simple (mapConf T ξ) ↔ simple ξ := by
  have key : ∀ z, mult (mapConf T ξ) z = mult ξ (T.symm z) := by
    intro z
    have h1 := mult_cast (mapConf T ξ) z
    have h2 := mult_cast ξ (T.symm z)
    rw [mapConf_apply T ξ (measurableSet_singleton z)] at h1
    have : T ⁻¹' {z} = {T.symm z} := by
      ext w; simp [IsometryEquiv.eq_symm_apply, eq_comm]
    rw [this, ← h2] at h1
    exact_mod_cast h1
  constructor
  · intro h w
    have := h (T w)
    rw [key, IsometryEquiv.symm_apply_apply] at this
    exact this
  · intro h z
    rw [key]; exact h _

/-- Simplicity is invariant under `GinibrePalm.shift`. -/
theorem simple_shift (a : ℂ) (ξ : Conf) : simple (shift a ξ) ↔ simple ξ :=
  simple_mapConf _ ξ

/-- Simplicity is invariant under rotations (about the origin). -/
theorem simple_rotation (u : Circle) (ξ : Conf) :
    simple (mapConf (rotation u).toIsometryEquiv ξ) ↔ simple ξ :=
  simple_mapConf _ ξ

/-! ## O-RES: finite restriction -/

/-- O-RES (non-simple variant): the restriction of a configuration to a ball is a finite tuple. -/
theorem exists_tuple_restrict (ξ : Conf) (c : ℂ) (r : ℝ) :
    ∃ (N : ℕ) (w : Fin N → ℂ),
      ξ.toMeasure.restrict (Metric.ball c r) = Ginibre.Finite.conf w := by
  obtain ⟨n, hn⟩ := ξ.count_nat (Metric.ball c r) Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball
  let η : Conf :=
    ⟨ξ.toMeasure.restrict (Metric.ball c r), fun s hs hb => by
      obtain ⟨m, hm⟩ := ξ.count_nat (s ∩ Metric.ball c r) (hs.inter Metric.isOpen_ball.measurableSet)
        (hb.subset inter_subset_left)
      exact ⟨m, by rw [Measure.restrict_apply hs]; exact hm⟩⟩
  have hη : η.toMeasure univ = (n : ℝ≥0∞) := by
    show ξ.toMeasure.restrict (Metric.ball c r) univ = _
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hn]
  obtain ⟨w, hw⟩ := Ginibre.ConfSpace.CompactCaps.exists_tuple_of_mass η n hη
  exact ⟨n, w, by
    have := congrArg Conf.toMeasure hw
    simpa [η] using this.symm⟩

/-- O-RES (simple variant): if `ξ` is simple the tuple is injective. -/
theorem exists_injective_tuple_restrict {ξ : Conf} (hξ : simple ξ) (c : ℂ) (r : ℝ) :
    ∃ (N : ℕ) (w : Fin N → ℂ), Function.Injective w ∧
      ξ.toMeasure.restrict (Metric.ball c r) = Ginibre.Finite.conf w := by
  obtain ⟨N, w, hw⟩ := exists_tuple_restrict ξ c r
  refine ⟨N, w, ?_, hw⟩
  rw [← simple_ofTuple_iff]
  intro z
  have h1 := mult_cast (ofTuple w) z
  have h2 := mult_cast ξ z
  have hle : (ofTuple w).toMeasure {z} ≤ ξ.toMeasure {z} := by
    rw [ofTuple_toMeasure, ← hw]
    exact Measure.restrict_le_self _
  rw [← h1, ← h2] at hle
  have : mult (ofTuple w) z ≤ mult ξ z := by exact_mod_cast hle
  exact this.trans (hξ z)

/-- Locality reduces `g` to the empty-exterior chart: `g ξ = g (ofTuple w)` for a tuple `w`
(injective when `ξ` is simple). -/
theorem IsLocal.exists_tuple {R : ℝ} {g : Conf → ℝ} (hg : IsLocal R g) (ξ : Conf) :
    ∃ (N : ℕ) (w : Fin N → ℂ), g ξ = g (ofTuple w) ∧ (simple ξ → Function.Injective w) := by
  obtain ⟨N, w, hw⟩ := exists_tuple_restrict ξ 0 R
  refine ⟨N, w, hg _ _ ?_, fun hξ => ?_⟩
  · rw [ofTuple_toMeasure, ← hw, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      inter_self]
  · obtain ⟨N', w', hi, hw'⟩ := exists_injective_tuple_restrict hξ 0 R
    have : Ginibre.Finite.conf w = Ginibre.Finite.conf w' := hw.symm.trans hw'
    -- same measure, so the same simplicity
    have hs : simple (ofTuple w') := (simple_ofTuple_iff _).2 hi
    have : ofTuple w = ofTuple w' := Conf.ext this
    rw [← simple_ofTuple_iff, this]; exact hs

lemma IsLocal.mono {R R' : ℝ} {g : Conf → ℝ} (hg : IsLocal R g) (h : R ≤ R') : IsLocal R' g := by
  intro ξ ξ' hξ
  apply hg
  have h1 := congrArg (fun μ => μ.restrict (Metric.ball (0:ℂ) R)) hξ
  simpa [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
    inter_eq_left.2 (Metric.ball_subset_ball h)] using h1

/-! ## O-SUB, O-LIN -/

/-- O-SUB. -/
theorem Csector_subset_Cdist : Csector ⊆ Cdist := fun _ ⟨hm, hl, hf⟩ =>
  ⟨hm, hl, fun N => (hf N).contDiffOn⟩

example : (fun _ : Conf => (0 : ℝ)) ∈ Csector :=
  ⟨measurable_const, ⟨0, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩

theorem zero_mem_Cdist : (0 : Conf → ℝ) ∈ Cdist :=
  ⟨measurable_const, ⟨0, fun _ _ _ => rfl⟩, fun _ => contDiffOn_const⟩

theorem zero_mem_Csector : (0 : Conf → ℝ) ∈ Csector :=
  ⟨measurable_const, ⟨0, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩

theorem add_mem_Cdist {g h : Conf → ℝ} (hg : g ∈ Cdist) (hh : h ∈ Cdist) : g + h ∈ Cdist := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  obtain ⟨hm', ⟨R', hR'⟩, hs'⟩ := hh
  refine ⟨hm.add hm', ⟨max R R', fun ξ ξ' e => ?_⟩, fun N => (hs N).add (hs' N)⟩
  simp only [Pi.add_apply]
  rw [(hR.mono (le_max_left _ _)) ξ ξ' e, (hR'.mono (le_max_right _ _)) ξ ξ' e]

theorem add_mem_Csector {g h : Conf → ℝ} (hg : g ∈ Csector) (hh : h ∈ Csector) :
    g + h ∈ Csector := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  obtain ⟨hm', ⟨R', hR'⟩, hs'⟩ := hh
  refine ⟨hm.add hm', ⟨max R R', fun ξ ξ' e => ?_⟩, fun N => (hs N).add (hs' N)⟩
  simp only [Pi.add_apply]
  rw [(hR.mono (le_max_left _ _)) ξ ξ' e, (hR'.mono (le_max_right _ _)) ξ ξ' e]

theorem smul_mem_Cdist (c : ℝ) {g : Conf → ℝ} (hg : g ∈ Cdist) : c • g ∈ Cdist := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  refine ⟨hm.const_smul c, ⟨R, fun ξ ξ' e => ?_⟩, fun N => (hs N).const_smul c⟩
  simp only [Pi.smul_apply]
  rw [hR ξ ξ' e]

theorem smul_mem_Csector (c : ℝ) {g : Conf → ℝ} (hg : g ∈ Csector) : c • g ∈ Csector := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  refine ⟨hm.const_smul c, ⟨R, fun ξ ξ' e => ?_⟩, fun N => (hs N).const_smul c⟩
  simp only [Pi.smul_apply]
  rw [hR ξ ξ' e]

/-- The two classes as real linear subspaces. -/
def CdistSubmodule : Submodule ℝ (Conf → ℝ) where
  carrier := Cdist
  add_mem' := add_mem_Cdist
  zero_mem' := zero_mem_Cdist
  smul_mem' := smul_mem_Cdist

def CsectorSubmodule : Submodule ℝ (Conf → ℝ) where
  carrier := Csector
  add_mem' := add_mem_Csector
  zero_mem' := zero_mem_Csector
  smul_mem' := smul_mem_Csector

/-! ## O-CLIP -/

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun y => (Real.cosh_pos y).ne'

/-- O-CLIP (`contDiff_tanhClip`). -/
theorem contDiff_tanhClip (k : ℕ) : ContDiff ℝ ∞ (tanhClip.χ k) := by
  show ContDiff ℝ ∞ (fun s : ℝ => ((k : ℝ) + 1) * Real.tanh (s / ((k : ℝ) + 1)))
  exact contDiff_const.mul (contDiff_tanh.comp (contDiff_id.div_const _))

theorem comp_mem_Cdist {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : Conf → ℝ} (hg : g ∈ Cdist) :
    (fun ξ => χ (g ξ)) ∈ Cdist := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  refine ⟨hχ.continuous.measurable.comp hm, ⟨R, fun ξ ξ' e => ?_⟩, fun N => ?_⟩
  · simp only; rw [hR ξ ξ' e]
  · exact hχ.comp_contDiffOn (hs N)

theorem comp_mem_Csector {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : Conf → ℝ} (hg : g ∈ Csector) :
    (fun ξ => χ (g ξ)) ∈ Csector := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  refine ⟨hχ.continuous.measurable.comp hm, ⟨R, fun ξ ξ' e => ?_⟩, fun N => ?_⟩
  · simp only; rw [hR ξ ξ' e]
  · exact hχ.comp (hs N)

/-- O-CLIP: `tanhClip.clip k g ∈ Cdist`. -/
theorem tanhClip_clip_mem_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) (k : ℕ) :
    tanhClip.clip k g ∈ Cdist :=
  comp_mem_Cdist (contDiff_tanhClip k) hg

theorem tanhClip_clip_mem_Csector {g : Conf → ℝ} (hg : g ∈ Csector) (k : ℕ) :
    tanhClip.clip k g ∈ Csector :=
  comp_mem_Csector (contDiff_tanhClip k) hg

end

end Ginibre.Core
