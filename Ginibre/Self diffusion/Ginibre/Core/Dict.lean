import Ginibre.Core.Defs
import Ginibre.Static.Closure
import Ginibre.Conf.CompactCaps














namespace Ginibre.Core

open MeasureTheory Filter Topology Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite GinibreLimit.Simple
open GinibrePalm Ginibre.Static
open scoped ContDiff ENNReal

noncomputable section

/-! ## O-L2G -/

section L2G

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {ν : Measure Ω} {νs : Measure Ωs}

/-- O-L2G: restricting a trial class to its `L²` part does not change its graph in `H3`. -/
theorem trialGraph_l2Part (T : Set (Trial Ω Ωs)) :
    trialGraph ν νs (l2Part ν νs T) = trialGraph ν νs T := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨t, ht, h⟩ := hx
    exact ⟨t, ht.1, h⟩
  · intro x hx
    obtain ⟨t, ht, hL, rfl⟩ := exists_of_mem_trialGraph hx
    exact toH3_mem_trialGraph (T := l2Part ν νs T) ⟨ht, hL⟩ hL

end L2G

namespace Dict

/-! ## Sum of configurations -/

/-- The sum of two configurations (sum of the measures). -/
def addConf (ζ η : Conf) : Conf where
  toMeasure := ζ.toMeasure + η.toMeasure
  count_nat s hs hb := by
    obtain ⟨m, hm⟩ := ζ.count_nat s hs hb
    obtain ⟨n, hn⟩ := η.count_nat s hs hb
    exact ⟨m + n, by simp [Measure.add_apply, hm, hn]⟩

lemma addConf_toMeasure (ζ η : Conf) :
    (addConf ζ η).toMeasure = ζ.toMeasure + η.toMeasure := rfl

lemma ofTuple_append {n m : ℕ} (w : Fin n → ℂ) (y : Fin m → ℂ) :
    ofTuple (Fin.append w y) = addConf (ofTuple w) (ofTuple y) := by
  refine Conf.ext ?_
  rw [addConf_toMeasure, ofTuple_toMeasure, ofTuple_toMeasure, ofTuple_toMeasure]
  simp only [Ginibre.Finite.conf]
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma contDiff_append {n m : ℕ} (w : Fin n → ℂ) :
    ContDiff ℝ ∞ (fun y : Fin m → ℂ => (Fin.append w y : Fin (n + m) → ℂ)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]; exact contDiff_const
  · simp only [Fin.append_right]; exact contDiff_apply ℝ ℂ b

/-! ## Exterior-chart dictionary -/

/-- Locality converts the exterior chart to the empty-exterior chart on the tuple `w ++ y`, where
`w` lists `ζ ∩ B(0,R)`. -/
lemma eq_append_of_isLocal {R : ℝ} {g : Conf → ℝ} (hg : IsLocal R g) (ζ : Conf) {n : ℕ}
    (w : Fin n → ℂ) (hw : ζ.toMeasure.restrict (Metric.ball 0 R) = Ginibre.Finite.conf w)
    {m : ℕ} (y : Fin m → ℂ) :
    g (addConf ζ (ofTuple y)) = g (ofTuple (Fin.append w y)) := by
  apply hg
  have hw' : (Ginibre.Finite.conf w).restrict (Metric.ball 0 R) = Ginibre.Finite.conf w := by
    rw [← hw, Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_self]
  rw [ofTuple_append, addConf_toMeasure, addConf_toMeasure, Measure.restrict_add,
    Measure.restrict_add, hw, ofTuple_toMeasure, ofTuple_toMeasure, hw']

/-- **Exterior-chart dictionary.**  For `g ∈ Cdist`, any configuration `ζ` and any injective tuple
`x` such that `ζ + Σ δ_{x_j}` is simple, the chart `y ↦ g (ζ + Σ δ_{y_j})` is `C^∞` at `x`. -/
theorem contDiffAt_exterior_chart {g : Conf → ℝ} (hg : g ∈ Cdist) (ζ : Conf) {N : ℕ}
    {x : Fin N → ℂ} (_hx : Function.Injective x) (hs : simple (addConf ζ (ofTuple x))) :
    ContDiffAt ℝ ∞ (fun y : Fin N → ℂ => g (addConf ζ (ofTuple y))) x := by
  obtain ⟨-, ⟨R, hR⟩, hd⟩ := hg
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict ζ 0 R
  have hfun : (fun y : Fin N → ℂ => g (addConf ζ (ofTuple y))) =
      fun y => g (ofTuple (Fin.append w y)) :=
    funext fun y => eq_append_of_isLocal hR ζ w hw y
  rw [hfun]
  -- injectivity of `w ++ x`
  have hinj : Function.Injective (Fin.append w x : Fin (n + N) → ℂ) := by
    rw [← simple_ofTuple_iff]
    intro z
    have h1 := mult_cast (ofTuple (Fin.append w x)) z
    have h2 := mult_cast (addConf ζ (ofTuple x)) z
    have hle : (ofTuple (Fin.append w x)).toMeasure {z} ≤
        (addConf ζ (ofTuple x)).toMeasure {z} := by
      rw [ofTuple_append, addConf_toMeasure, addConf_toMeasure, ofTuple_toMeasure,
        ofTuple_toMeasure, ← hw]
      rw [Measure.add_apply, Measure.add_apply]
      exact add_le_add (Measure.restrict_le_self _) le_rfl
    rw [← h1, ← h2] at hle
    have : mult (ofTuple (Fin.append w x)) z ≤ mult (addConf ζ (ofTuple x)) z := by
      exact_mod_cast hle
    exact this.trans (hs z)
  have hon := hd (n + N)
  have hopen := isOpen_injective (n + N)
  have hat : ContDiffAt ℝ ∞ (fun v : Fin (n + N) → ℂ => g (ofTuple v)) (Fin.append w x) :=
    (hon.contDiffAt (hopen.mem_nhds hinj))
  exact hat.comp x (contDiff_append w).contDiffAt

/-- The exterior chart is smooth on the whole set where it is meaningful. -/
theorem contDiffOn_exterior_chart {g : Conf → ℝ} (hg : g ∈ Cdist) (ζ : Conf) (N : ℕ) :
    ContDiffOn ℝ ∞ (fun y : Fin N → ℂ => g (addConf ζ (ofTuple y)))
      {y | Function.Injective y ∧ simple (addConf ζ (ofTuple y))} :=
  fun _ hy => (contDiffAt_exterior_chart hg ζ hy.1 hy.2).contDiffWithinAt

/-! ## O-EXT -/

/-- `f` is local of radius `R` among simple configurations. -/
def IsLocalSimple (R : ℝ) (f : Conf → ℝ) : Prop :=
  ∀ ξ ξ' : Conf, simple ξ → simple ξ' →
    ξ.toMeasure.restrict (Metric.ball 0 R) = ξ'.toMeasure.restrict (Metric.ball 0 R) →
      f ξ = f ξ'

/-- Restriction of a configuration to the open ball `B(0,R)`. -/
def restrictBall (R : ℝ) (ξ : Conf) : Conf :=
  Ginibre.ConfSpace.CompactCaps.restrict ξ (Metric.ball 0 R) Metric.isOpen_ball.measurableSet

lemma restrictBall_toMeasure (R : ℝ) (ξ : Conf) :
    (restrictBall R ξ).toMeasure = ξ.toMeasure.restrict (Metric.ball 0 R) := rfl

open scoped Classical in
/-- O-EXT: the local extension of a function on simple carriers. -/
def extLocal (R : ℝ) (f : Conf → ℝ) : Conf → ℝ := fun ξ =>
  if simple (restrictBall R ξ) then f (restrictBall R ξ) else 0

lemma measurable_restrictBall (R : ℝ) : Measurable (restrictBall R) := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have : ∀ ξ : Conf, (restrictBall R ξ).toMeasure s =
      ξ.toMeasure (s ∩ Metric.ball 0 R) := fun ξ => by
    rw [restrictBall_toMeasure, Measure.restrict_apply hs]
  simp only [this]
  exact measurable_count (hs.inter Metric.isOpen_ball.measurableSet)

lemma restrictBall_restrictBall (R : ℝ) (ξ : Conf) :
    restrictBall R (restrictBall R ξ) = restrictBall R ξ := by
  refine Conf.ext ?_
  rw [restrictBall_toMeasure, restrictBall_toMeasure,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_self]

/-- `extLocal R f` is local of radius `R`. -/
theorem extLocal_isLocal (R : ℝ) (f : Conf → ℝ) : IsLocal R (extLocal R f) := by
  intro ξ ξ' h
  have : restrictBall R ξ = restrictBall R ξ' := Conf.ext h
  unfold extLocal
  rw [this]

/-- `extLocal R f` is measurable when `f` is. -/
theorem measurable_extLocal (R : ℝ) {f : Conf → ℝ} (hf : Measurable f) :
    Measurable (extLocal R f) := by
  unfold extLocal
  exact Measurable.ite ((measurableSet_simple).preimage (measurable_restrictBall R))
    (hf.comp (measurable_restrictBall R)) measurable_const

/-- `extLocal` is in the local-and-measurable part of `Cdist`-type classes. -/
theorem extLocal_isLocal_measurable (R : ℝ) {f : Conf → ℝ} (hf : Measurable f) :
    Measurable (extLocal R f) ∧ IsLocal R (extLocal R f) :=
  ⟨measurable_extLocal R hf, extLocal_isLocal R f⟩

/-- Agreement with `f` on simple configurations when `f` is local among simple configurations. -/
theorem extLocal_eq_of_simple {R : ℝ} {f : Conf → ℝ} (hf : IsLocalSimple R f) {ξ : Conf}
    (hξ : simple ξ) : extLocal R f ξ = f ξ := by
  have hs : simple (restrictBall R ξ) := by
    intro z
    have h1 := mult_cast (restrictBall R ξ) z
    have h2 := mult_cast ξ z
    have hle : (restrictBall R ξ).toMeasure {z} ≤ ξ.toMeasure {z} := by
      rw [restrictBall_toMeasure]; exact Measure.restrict_le_self _
    rw [← h1, ← h2] at hle
    have : mult (restrictBall R ξ) z ≤ mult ξ z := by exact_mod_cast hle
    exact this.trans (hξ z)
  simp only [extLocal, hs, ↓reduceIte]
  exact hf _ _ hs hξ (by
    rw [restrictBall_toMeasure, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      inter_self])

end Dict

end

end Ginibre.Core
