import Ginibre.Dyn.BoundedWitnessGinibre
import Ginibre.Dyn.FullEnvironmentEndpoint
import Ginibre.Dyn.LabelOccupation
import Ginibre.Dyn.OccurrenceSemigroup
import Ginibre.Dyn.VanIdentification
import Ginibre.Dyn.WindowTransferGinibre
import Ginibre.Dirichlet.CharacteristicBrownian

/-! The equilibrium-initial-law T6-short assembly for the pinned Ginibre law.
The source comparison is at the quantifiers of [Van], Theorem 1.1 and Remark 1.1. -/

noncomputable section

namespace Ginibre.Dyn.T6

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
open Ginibre.ConfSpace
open Ginibre.ConfSpace.Labeling (labelledGin)
open Ginibre.Dirichlet.DiffusionUniqueness (past shift)
open Ginibre.Dirichlet.FiltrationTransportGeneric
  (completeAt measurable_history)
open Ginibre.Static
open VanIdentification (UPath Labels Init ell VanUpperAssoc VanVersions)
open AtomBranches (WNE EndpointInput endpoint measurable_endpoint «continue?»)
open UnmarkedCore (mu)
open VarianceT3 (E4Full)
open RelativeForm (relativeForm)
open JointCovariance (JointPath)
open FullEnvironmentEndpoint (FullEnvironmentTarget)

/-! The current labelled configuration determines the transition row, with
the identities of the labels preserved by continuation from the split time. -/

private def position (w : UPath) (s : ℝ≥0) : Init := PathLift.extend PathLift.lpath w s

private def advance (t : ℝ≥0) (a : Init) (w : UPath) : Init :=
  fun i => Sum.elim id (fun _ => 0) (endpoint (w,0,t,a i))

private theorem measurable_advance (t : ℝ≥0) :
    Measurable (fun p : Init × UPath => advance t p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_id.sumElim measurable_const).comp (measurable_endpoint.comp
    (measurable_snd.prodMk (measurable_const.prodMk (measurable_const.prodMk
      ((measurable_pi_apply i).comp measurable_fst)))))

private theorem position_injective (w : PathLift.W) (s : ℝ≥0) :
    Function.Injective (position w.val s) := by
  intro i j h
  have h₁ := AtomBranches.continue_swap.mp (PathLift.lpath_carried w i s)
  have h₂ := AtomBranches.continue_swap.mp (PathLift.lpath_carried w j s)
  simp only [position, PathLift.extend_coe] at h
  rw [h, h₂] at h₁
  exact Labeling.labelAt_injective (w.property.1 0) (Option.some.inj h₁.symm)

private theorem decode_position (w : PathLift.W) (s : ℝ≥0) :
    VanIdentification.decode (position w.val s) = w.val s := by
  classical
  let a := position w.val s
  have hsum : Measure.sum (fun i => Measure.dirac (a i)) = (w.val s).toMeasure := by
    simpa only [a, position, PathLift.extend_coe] using PathLift.lpath_unlabel w s
  have hseq : a ∈ Labeling.simpleLabelSequences := by
    refine ⟨position_injective w s, fun j => ?_⟩
    apply Set.encard_ne_top_iff.mp
    intro ht
    let B := Labeling.searchBall j
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hcount : (w.val s).toMeasure B =
        ((({i : ℕ | a i ∈ B} : Set ℕ).encard : ℕ∞) : ℝ≥0∞) := by
      rw [← hsum, Measure.sum_apply _ hB,
        ← SectorLift.tsum_indicator_one_eq_encard]
      apply tsum_congr
      intro i
      by_cases hi : a i ∈ B <;> simp [Measure.dirac_apply' _ hB, hi]
    rw [show ({i : ℕ | a i ∈ B} : Set ℕ).encard = ⊤ from ht, ENat.toENNReal_top] at hcount
    exact ((w.val s).lt_top_of_bounded Metric.isBounded_ball).ne hcount
  change VanIdentification.decode a = _
  rw [VanIdentification.decode, dite_eq_left hseq]
  exact Conf.ext hsum

private theorem advance_shift (w : PathLift.W) (s t : ℝ≥0) :
    advance t (position w.val s) (shift s w.val) = position w.val (s+t) := by
  funext i
  have h₁ := PathLift.lpath_carried w i s
  have h₂ := PathLift.lpath_carried w i (s+t)
  have h := AtomBranches.continue_bind (w:=w.val) (s:=0) (t:=s) (u:=s+t) (by positivity)
    (by simp) (ell (w.val 0) i)
  rw [h₁, h₂] at h
  change «continue?» w.val s (s+t) (PathLift.lpath w s i) =
    some (PathLift.lpath w (s+t) i) at h
  have hs := (OccurrenceSemigroup.continue_shift w.val s t (PathLift.lpath w s i)).trans h
  simp [advance, position, PathLift.extend_coe, endpoint, hs]

/-- The Markov kernel for the entire labelled state at a fixed lag. -/
def labelTransition (t : ℝ≥0) : Kernel Init Init where
  toFun a := (GinConfKernel.P (VanIdentification.decode a)).map (advance t a)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    let K := GinConfKernel.P.comap VanIdentification.decode VanIdentification.measurable_decode
    let f : Init × UPath → ℝ≥0∞ :=
      fun p => B.indicator (1 : Init → ℝ≥0∞) (advance t p.1 p.2)
    have hf : Measurable f := (measurable_const.indicator hB).comp (measurable_advance t)
    have h (a : Init) : ((GinConfKernel.P (VanIdentification.decode a)).map (advance t a)) B =
        ∫⁻ w, f (a,w) ∂K a := by
      have hm : Measurable (advance t a) :=
        (measurable_advance t).comp measurable_prodMk_left
      rw [Measure.map_apply hm hB]
      change _ = ∫⁻ w, ((advance t a) ⁻¹' B).indicator 1 w ∂K a
      rw [lintegral_indicator_one (hm hB)]
      rfl
    simp_rw [h]
    exact hf.lintegral_kernel_prod_right'

instance labelTransition_isMarkov (t : ℝ≥0) : IsMarkovKernel (labelTransition t) where
  isProbabilityMeasure a :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_advance t).comp (measurable_prodMk_left (x := a))).aemeasurable).mpr inferInstance

private def stopPath (s : ℝ≥0) (w : UPath) : UPath :=
  ⟨fun r => w (min r s), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem measurable_stopPath (s : ℝ≥0) : Measurable[past (X := Conf) s] (stopPath s) := by
  apply (@ContinuousMap.measurable_iff_eval ℝ≥0 Conf _ _ _ _ _ _ _ _
    UPath (past s) (stopPath s)).mpr
  intro r
  exact Measurable.of_comap_le (le_iSup (fun u : Iic s =>
    MeasurableSpace.comap (fun w : UPath => w u.val) _) ⟨min r s, mem_Iic.mpr (min_le_right _ _)⟩)

private def causalPosition (s : ℝ≥0) (w : UPath) : Init :=
  advance s (ell (w 0)) (stopPath s w)

private theorem measurable_causalPosition (s : ℝ≥0) :
    Measurable[past (X := Conf) s] (causalPosition s) :=
  (measurable_advance s).comp ((Labeling.measurable_labelTotal.comp
    (Measurable.of_comap_le (le_iSup (fun u : Iic s =>
      MeasurableSpace.comap (fun w : UPath => w u.val) _) ⟨0, mem_Iic.mpr zero_le⟩))).prodMk
      (measurable_stopPath s))

private theorem causalPosition_eq (w : PathLift.W) (s : ℝ≥0) :
    causalPosition s w.val = position w.val s := by
  funext i
  have he := AtomBranches.continue_congrOn (s:=0) (t:=s) (w:=stopPath s w.val) (v:=w.val)
    (fun r hr => by
      rw [uIcc_of_le (show (0 : ℝ≥0) ≤ s from zero_le)] at hr
      exact congrArg w.val (min_eq_left hr.2)) (ell (w.val 0) i)
  have hw := PathLift.lpath_carried w i s
  simp [causalPosition, advance, endpoint, he, ell, hw, position, PathLift.extend_coe]

/-- Markov for the pinned lift in the common completed configuration past.
The state used on the right is the entire sequence in its carried order. -/
def LabeledMarkov : Prop :=
  ∀ᵐ ξ ∂mu, ∀ (s t : ℝ≥0) (A : Set UPath) (B : Set Init),
    MeasurableSet[completeAt (GinConfKernel.P ξ) (past s)] A → MeasurableSet B →
      GinConfKernel.P ξ (A ∩ (fun w => position w (s+t)) ⁻¹' B) =
        ∫⁻ w in A, labelTransition t (position w s) B ∂GinConfKernel.P ξ

private theorem label_markov_raw (ξ : Conf) (hW : ∀ᵐ w ∂GinConfKernel.P ξ, w ∈ WNE)
    (s t : ℝ≥0) (A : Set UPath) (B : Set Init)
    (hA : MeasurableSet[past (X := Conf) s] A) (hB : MeasurableSet B) :
    GinConfKernel.P ξ (A ∩ (fun w => position w (s+t)) ⁻¹' B) =
      ∫⁻ w in A, labelTransition t (position w s) B ∂GinConfKernel.P ξ := by
  let ν := GinConfKernel.P ξ
  let z (w : UPath) := (A.indicator (fun _ : UPath => (1 : ℝ≥0∞)) w, causalPosition s w)
  let F (p : (ℝ≥0∞ × Init) × UPath) :=
    p.1.1 * B.indicator (1 : Init → ℝ≥0∞) (advance t p.1.2 p.2)
  have hz : Measurable[past (X := Conf) s] z :=
    (measurable_const.indicator hA).prodMk (measurable_causalPosition s)
  have hF : Measurable F := measurable_fst.fst.mul ((measurable_const.indicator hB).comp
    ((measurable_advance t).comp (measurable_fst.snd.prodMk measurable_snd)))
  have hp : past (X := Conf) s ≤ (inferInstance : MeasurableSpace UPath) :=
    iSup_le fun q => (ContinuousMap.measurable_eval q.val).comap_le
  have hA' : MeasurableSet A := hp A hA
  have hm (r : ℝ≥0) : Measurable (fun w => position w r) :=
    (ContinuousMap.measurable_eval r).comp VanIdentification.measurable_liftTotal
  change ν _ = _
  calc
    _ = ∫⁻ w, F (z w, shift s w) ∂ν := by
      rw [← lintegral_indicator_one (hA'.inter (hm _ hB))]
      apply lintegral_congr_ae
      filter_upwards [hW] with w hw
      let v : PathLift.W := ⟨w, hw⟩
      have hc := causalPosition_eq v s
      have ha := advance_shift v s t
      change causalPosition s w = position w s at hc
      change advance t (position w s) (shift s w) = position w (s+t) at ha
      simp only [F, z, hc, ha]
      by_cases hx : w ∈ A <;> by_cases hy : position w (s+t) ∈ B <;> simp [hx, hy]
    _ = ∫⁻ w, ∫⁻ v, F (z w,v) ∂GinConfKernel.P (w s) ∂ν :=
      OccurrenceSemigroup.markov_parameter ξ s hz hF
    _ = _ := by
      rw [← lintegral_indicator hA']
      apply lintegral_congr_ae
      filter_upwards [hW] with w hw
      let v : PathLift.W := ⟨w, hw⟩
      have hc := causalPosition_eq v s
      have hd := decode_position v s
      change causalPosition s w = position w s at hc
      change VanIdentification.decode (position w s) = w s at hd
      simp only [F, z, hc]
      by_cases hx : w ∈ A
      · simp only [indicator_of_mem hx, one_mul, labelTransition, Kernel.coe_mk, hd]
        have hm' : Measurable (advance t (position w s)) :=
          (measurable_advance t).comp measurable_prodMk_left
        rw [Measure.map_apply hm' hB]
        change (∫⁻ v, ((advance t (position w s)) ⁻¹' B).indicator 1 v ∂GinConfKernel.P (w s)) = _
        exact lintegral_indicator_one (hm' hB)
      · simp [hx]

theorem ginInf_labeledMarkov : LabeledMarkov := by
  filter_upwards [Measure.ae_ae_of_ae_bind GinConfKernel.P.aemeasurable NonCollision.ae_WNE]
    with ξ hW
  intro s t A B hA hB
  obtain ⟨A', hA', hEq⟩ := hA
  rw [measure_congr (hEq.inter Filter.EventuallyEq.rfl), setLIntegral_congr hEq]
  exact label_markov_raw ξ hW s t A' B hA' hB

/-- The same Markov property in the completed natural filtration of the
actual labelled path rows. -/
def LabeledNaturalMarkov : Prop :=
    ∀ᵐ ξ ∂mu, ∀ (s t : ℝ≥0) (A : Set Labels) (B : Set Init),
      MeasurableSet[completeAt (VanIdentification.P ξ) (past s)] A → MeasurableSet B →
        VanIdentification.P ξ (A ∩ (fun v => v (s+t)) ⁻¹' B) =
          ∫⁻ v in A, labelTransition t (v s) B ∂VanIdentification.P ξ

theorem ginInf_labeledMarkov_natural : LabeledNaturalMarkov := by
  filter_upwards [ginInf_labeledMarkov,
    Measure.ae_ae_of_ae_bind GinConfKernel.P.aemeasurable NonCollision.ae_WNE] with ξ hMarkov hW
  have hpres : MeasurePreserving VanIdentification.liftTotal (GinConfKernel.P ξ)
      (VanIdentification.P ξ) :=
    ⟨VanIdentification.measurable_liftTotal,
      (Kernel.map_apply _ VanIdentification.measurable_liftTotal ξ).symm⟩
  intro s t A B hA hB
  obtain ⟨A', hA', hEq⟩ := hA
  rw [measure_congr (hEq.inter Filter.EventuallyEq.rfl), setLIntegral_congr hEq]
  have hRaw : MeasurableSet A' :=
    (iSup_le fun q : Iic s => (ContinuousMap.measurable_eval (Y := Init) q.val).comap_le) A' hA'
  have hp : Measurable[completeAt (GinConfKernel.P ξ) (past s), past s]
      VanIdentification.liftTotal := by
    apply measurable_history (fun r (v : Labels) => v r)
    intro r hr
    have hle : past (X := Conf) r ≤ past s :=
      iSup_le fun q : Iic r => le_iSup (fun u : Iic s =>
        MeasurableSpace.comap (fun w : UPath => w u.val) _) ⟨q.val, q.property.trans hr⟩
    have h := (measurable_causalPosition r).mono hle le_rfl
    exact h.eventuallyMeasurable_of_eventuallyEq
      (hW.mono fun w hw => (causalPosition_eq ⟨w,hw⟩ r).symm)
  have h := hMarkov s t _ B (hp hA') hB
  have hm : Measurable (fun v : Labels => labelTransition t (v s) B) :=
    ((labelTransition t).measurable_coe hB).comp (ContinuousMap.measurable_eval s)
  rw [← hpres.map_eq,
    Measure.map_apply hpres.measurable (hRaw.inter ((ContinuousMap.measurable_eval (s+t)) hB)),
    setLIntegral_map hRaw hm hpres.measurable]
  exact h

/-- The fixed coordinate projection on the full labelled path. -/
abbrev labelTrajectory := WindowTransferGinibre.Xlab

/-- The exact dF4 endpoint proposition, with the same root and test as dF1. -/
def WindowTransferTarget : Prop :=
  ∀ (R : Kernel Conf UPath) (Q : Kernel Init Labels),
    VanUpperAssoc R → VanVersions R Q →
    GinibreCenter.PublishedCollapse labelledGin Q labelTrajectory →
    Tendsto (fun T : ℝ => ∫ v : JointPath,
      GinibreWitness.phi ((Real.sqrt T)⁻¹ • (v T.toNNReal).1) ∂(RootLaw.rootLaw)) atTop (𝓝 0)

/-- The version-universal refutation targets Van, Theorem 1.1 and Remark 1.1. -/
def VanRefutation : Prop :=
  ∀ (R : Kernel Conf UPath) (Q : Kernel Init Labels),
    VanUpperAssoc R → VanVersions R Q →
    ¬ GinibreCenter.PublishedCollapse labelledGin Q labelTrajectory

/-- The bounded test cannot both have its positive uniform lower bound and
converge to zero. Collapse enters only inside the proof of the negation. -/
theorem ginInf_not_publishedCollapse (hE4 : E4Full relativeForm)
    (hF4 : WindowTransferTarget) : VanRefutation := by
  intro R Q hR hQ hCollapse
  have hlim := hF4 R Q hR hQ hCollapse
  have hlower := BoundedWitnessGinibre.ginInf_boundedWitness_of_E4 hE4
  have hz : 2 * T1a.witness^2 / 7 ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => hlower T hT)
  have hpos : 0 < 2 * T1a.witness^2 / 7 := by
    have := DS0.staticDS0.1
    positivity
  exact (not_le_of_gt hpos) hz

private theorem measurable_rescaled_trajectory (i : ℕ) (ε : ℝ) :
    Measurable (fun v => GinibreCenter.rescale ε (labelTrajectory i v)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((measurable_pi_apply i).comp
    (ContinuousMap.measurable_eval (Real.toNNReal ((t : ℝ) / ε^2)))).const_smul ε

/-- The same antecedent pulled back to the pinned configuration rows. This
uses dF3 on the probability of each test event, hence only a.e. row identity. -/
theorem publishedCollapse_iff_pinned (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) :
    GinibreCenter.PublishedCollapse labelledGin Q labelTrajectory ↔
      GinibreCenter.PublishedCollapse mu VanIdentification.P labelTrajectory := by
  let : IsMarkovKernel Q := hQ.1
  have hrow := VanIdentification.ginInf_T5_ID R Q hR hQ
  have hLabel : Measurable ell := Labeling.measurable_labelTotal
  have h (i : ℕ) (F : C(ℝ≥0, ℂ) →ᵇ ℝ) (κ ε : ℝ) :
      labelledGin {a | κ < |∫ w, F (GinibreCenter.rescale ε (labelTrajectory i w)) ∂Q a - F 0|} =
      mu {ξ | κ < |∫ w, F (GinibreCenter.rescale ε (labelTrajectory i w)) ∂VanIdentification.P ξ - F 0|} := by
    let f (w : Labels) := F (GinibreCenter.rescale ε (labelTrajectory i w))
    have hf : Measurable f := F.continuous.measurable.comp (measurable_rescaled_trajectory i ε)
    have hm : Measurable (fun a => ∫ w, f w ∂Q a) :=
      (hf.comp (measurable_snd : Measurable (Prod.snd : Init × Labels → Labels))).stronglyMeasurable.integral_kernel_prod_right' (κ := Q) |>.measurable
    have hB : MeasurableSet {a | κ < |(∫ w, f w ∂Q a) - F 0|} :=
      measurableSet_lt measurable_const (hm.sub_const _).abs
    change (mu.map ell) {a | κ < |(∫ w, f w ∂Q a) - F 0|} =
      mu {ξ | κ < |(∫ w, f w ∂VanIdentification.P ξ) - F 0|}
    rw [Measure.map_apply hLabel hB]
    apply measure_congr
    filter_upwards [hrow] with ξ hξ
    change (κ < |(∫ w, f w ∂Q (ell ξ)) - F 0|) =
      (κ < |(∫ w, f w ∂VanIdentification.P ξ) - F 0|)
    rw [hξ]
  constructor
  · intro hc i F κ hκ
    simpa only [h i F κ] using hc i F κ hκ
  · intro hc i F κ hκ
    simpa only [← h i F κ] using hc i F κ hκ

theorem ginInf_not_pinnedCollapse (hE4 : E4Full relativeForm)
    (hF4 : WindowTransferTarget) :
    ¬ GinibreCenter.PublishedCollapse mu VanIdentification.P labelTrajectory := by
  obtain ⟨R, Q, hR, hQ⟩ := VanIdentification.versions_nonempty
  exact fun h => ginInf_not_publishedCollapse hE4 hF4 R Q hR hQ
    ((publishedCollapse_iff_pinned R Q hR hQ).mpr h)

/-! The E3 predicate below uses the literal DE345-SPEC frozen contract and the
existing definitions of label observations and planar coordinates. -/
section E3Contract

open LabelOccupation (equilibrium labelX labelY TimeL2)
open SegmentLaw (root)
open VarianceT3 (coord)

abbrev ConfigPath := UPath

def forceTime {Ω : Type*} (Y : ℝ≥0 → Ω → Conf) (t : ℝ≥0) (w : Ω) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ), Force2.b (Y r.toNNReal w)

def BLabel (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  labelX i t w - labelX i 0 w - forceTime (labelY i) t w

def Gauss {ι : Type*} (A : Finset ι) (u : ℝ≥0) : Measure ((↥A × Fin 2) → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 u

def BrownianFamily {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (history : ℝ≥0 → MeasurableSpace Ω) (B : ι → ℝ≥0 → Ω → ℂ) : Prop :=
  (∀ i t, Measurable (B i t) ∧ Measurable[completeAt m (history t)] (B i t)) ∧
  (∀ᵐ w ∂m, ∀ i, B i 0 w = 0 ∧ Continuous (fun t => B i t w)) ∧
  ∀ (A : Finset ι) (s t : ℝ≥0), s ≤ t →
    ∀ (C : Set Ω), MeasurableSet[history s] C →
      (m.restrict C).map (fun w (j : ↥A × Fin 2) =>
        coord j.2 (B j.1.val t w - B j.1.val s w)) =
        m C • Gauss A (t - s)

def PhysicalEq {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (Y : ℝ≥0 → Ω → Conf)
    (B : ℝ≥0 → Ω → ℂ) (w : Ω) : Prop :=
  ∀ t, X t w - X 0 w = B t w + forceTime Y t w

def X (t : ℝ≥0) (w : JointPath) : ℂ := (w t).1
def Y (t : ℝ≥0) (w : JointPath) : Conf := (w t).2
def BRoot (t : ℝ≥0) (w : JointPath) : ℂ := X t w - X 0 w - forceTime Y t w

def LabSDE : Prop :=
  (∀ i t, Measurable[completeAt equilibrium (past t)] (labelX i t)) ∧
  BrownianFamily equilibrium past BLabel ∧
  (∀ᵐ w ∂equilibrium, ∀ i,
    TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w) ∧
  (∀ᵐ ξ ∂mu, (∀ i t, Measurable[completeAt (GinConfKernel.P ξ) (past t)] (labelX i t)) ∧
    BrownianFamily (GinConfKernel.P ξ) past BLabel ∧
    ∀ᵐ w ∂GinConfKernel.P ξ, ∀ i,
      TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w)

def RootSDE : Prop :=
  BrownianFamily root past (fun (_ : Unit) => BRoot) ∧
  (∀ᵐ w ∂root, TimeL2 Y w ∧ PhysicalEq X Y BRoot w)

def E3 : Prop :=
  (∀ i t, Measurable[completeAt equilibrium (past t)] (labelX i t)) ∧
  BrownianFamily equilibrium past BLabel ∧
  (∀ᵐ w ∂equilibrium, ∀ i,
    TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w) ∧
  (∀ᵐ ξ ∂mu, (∀ i t, Measurable[completeAt (GinConfKernel.P ξ) (past t)] (labelX i t)) ∧
    BrownianFamily (GinConfKernel.P ξ) past BLabel ∧
    ∀ᵐ w ∂GinConfKernel.P ξ, ∀ i,
      TimeL2 (labelY i) w ∧ PhysicalEq (labelX i) (labelY i) (BLabel i) w) ∧
  BrownianFamily root past (fun (_ : Unit) => BRoot) ∧
  (∀ᵐ w ∂root, TimeL2 Y w ∧ PhysicalEq X Y BRoot w)

end E3Contract

/-- W1–W4 and labelled Markov at the actual process. The first three
equalities pin all subsequent physical clauses to the existential witness. -/
structure IsGinibreLabeledDiffusion (m : ProbabilityMeasure Conf) (l : Conf → Init)
    (L : Kernel Conf Labels) : Prop where
  law_eq : m = GinibreLimit.ginInf
  label_eq : l = ell
  kernel_eq : L = VanIdentification.P
  label : MeasurableSet Labeling.simpleInfinite ∧
    (∀ᵐ ξ ∂(m : Measure Conf), ξ ∈ Labeling.simpleInfinite) ∧
    Measurable l ∧ Labeling.IsInitialLabel (fun ξ : ↥Labeling.simpleInfinite => l ξ)
  lift_law : L = GinConfKernel.P.map VanIdentification.liftTotal
  starts : ∀ᵐ ξ ∂(m : Measure Conf), ∀ᵐ v ∂(L ξ), v 0 = l ξ
  startLaw : ((m : Measure Conf).bind L).map VanIdentification.eval0 = (m : Measure Conf).map l
  all_time : ∀ᵐ w ∂(m : Measure Conf).bind GinConfKernel.P,
    ∀ t, Function.Injective (position w t) ∧
      Measure.sum (fun i : ℕ => Measure.dirac (position w t i)) = (w t).toMeasure ∧
      ∀ i, «continue?» w 0 t (l (w 0) i) = some (position w t i)
  association : UnmarkedDiffusion.proper GinForm.ginForm GinConfKernel.P ∧
    VanUpperAssoc GinConfKernel.P
  markov : LabeledMarkov ∧ LabeledNaturalMarkov
  sde : LabSDE

/-- The D13′ outputs on the pinned marked, coupled and rooted path laws. -/
def D13Prime : Prop :=
  CoupledForm.analyticTarget ∧ JointCoupledIdentification.pathTarget ∧
  JointCovariance.D3 ∧ RootLaw.D4 ∧ FullEnvironmentEndpoint.D2c ∧ RootedReversal.D5 ∧ RootSDE

/-- Exact equilibrium-initial-law terminal with the R1 universal source
quantifier. The existential witness makes W1–W4 and D13′ concrete. -/
def T6Short : Prop :=
  ∃ (m : ProbabilityMeasure Conf) (l : Conf → Init) (L : Kernel Conf Labels) (d₀ : ℝ),
    GinibreLimit.IsGin m ∧ IsGinibreLabeledDiffusion m l L ∧ D13Prime ∧
      (∀ (R : Kernel Conf UPath) (Q : Kernel Init Labels),
        VanUpperAssoc R → VanVersions R Q → ∀ᵐ ξ ∂(m : Measure Conf), L ξ = Q (l ξ)) ∧
      DS0.StaticDS0 d₀ ∧ VarianceT3.T3 ∧ VanRefutation

private theorem ginInf_labelledDiffusion_of_labSDE (hLab : LabSDE) :
    IsGinibreLabeledDiffusion GinibreLimit.ginInf ell VanIdentification.P := by
  refine ⟨rfl, rfl, rfl, ⟨Labeling.measurableSet_simpleInfinite,
    Labeling.ae_ginInf_simpleInfinite, Labeling.measurable_labelTotal,
    PathLift.isInitialLabel_labelAt⟩, rfl, VanIdentification.ae_lift_start, ?_, ?_,
    ⟨UnmarkedDiffusion.ginInf_unmarked_proper, VanIdentification.pinned_vanUpperAssoc⟩,
    ⟨ginInf_labeledMarkov, ginInf_labeledMarkov_natural⟩, hLab⟩
  · have hLabel : Measurable ell := Labeling.measurable_labelTotal
    ext B hB
    rw [Measure.map_apply VanIdentification.measurable_eval0 hB,
      Measure.bind_apply (VanIdentification.measurable_eval0 hB) VanIdentification.P.aemeasurable,
      Measure.map_apply hLabel hB, ← lintegral_indicator_one (hLabel hB)]
    apply lintegral_congr_ae
    filter_upwards [VanIdentification.ae_lift_start] with ξ hξ
    rw [← lintegral_indicator_one (VanIdentification.measurable_eval0 hB)]
    calc
      _ = ∫⁻ _ : Labels, (ell ⁻¹' B).indicator 1 ξ ∂VanIdentification.P ξ := by
        apply lintegral_congr_ae
        filter_upwards [hξ] with w hw
        by_cases hs : ell ξ ∈ B <;> simp [hw, hs]
      _ = _ := by simp
  · filter_upwards [NonCollision.ae_WNE] with w hw t
    let v : PathLift.W := ⟨w, hw⟩
    change Function.Injective (position v.val t) ∧
      Measure.sum (fun i : ℕ => Measure.dirac (position v.val t i)) = (v.val t).toMeasure ∧
      ∀ i, «continue?» v.val 0 t (ell (v.val 0) i) = some (position v.val t i)
    exact ⟨position_injective v t,
      by simpa only [position, PathLift.extend_coe] using PathLift.lpath_unlabel v t,
      fun i => by simpa only [position, PathLift.extend_coe] using PathLift.lpath_carried v i t⟩

private theorem ginInf_d13_of_rootSDE (hD2c : FullEnvironmentTarget) (hRoot : RootSDE) :
    D13Prime := by
  have h₃ := RootedEndpoints.ginInf_jointTranslationCovariance
  exact ⟨RootedEndpoints.ginInf_coupledIdentification.1, RootedEndpoints.ginInf_coupled_path,
    h₃, RootedEndpoints.ginInf_rootLaw,
    hD2c RootedEndpoints.ginInf_coupled_path ⟨h₃.1, h₃.2.2.1, h₃.2.2.2⟩,
    RootedEndpoints.ginInf_rootedPathReversal, hRoot⟩

/-- The moment and source-negation consequences from the three node inputs.
The common W4 output is supplied separately by the E3 assembly. -/
theorem ginInf_T6_short_consequences_of_inputs (hE4 : E4Full relativeForm)
    (hD2c : FullEnvironmentTarget) (hF4 : WindowTransferTarget) :
    0 < T1a.witness ∧ T1a.witness ≤ DS0.dCoef ∧ VarianceT3.T3 ∧
      FullEnvironmentEndpoint.D2c ∧ VanRefutation := by
  have h₃ := RootedEndpoints.ginInf_jointTranslationCovariance
  exact ⟨DS0.staticDS0.1, DS0.staticDS0.2.2.2.1, hE4.2,
    hD2c RootedEndpoints.ginInf_coupled_path ⟨h₃.1, h₃.2.2.1, h₃.2.2.2⟩,
    ginInf_not_publishedCollapse hE4 hF4⟩

/-- Assembly from the existing node statements, including both the laboratory
and rooted pieces of E3 while that ancestor is open. -/
theorem ginInf_T6_short_with_dependencies (hE3 : E3) (hE4 : E4Full relativeForm)
    (hD2c : FullEnvironmentTarget) (hF4 : WindowTransferTarget) : T6Short := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := hE3
  refine ⟨GinibreLimit.ginInf, ell, VanIdentification.P, T1a.witness, GinibreLimit.ginInf_isGin,
    ginInf_labelledDiffusion_of_labSDE ⟨ha, hb, hc, hd⟩,
    ginInf_d13_of_rootSDE hD2c ⟨he, hf⟩, ?_,
    DS0.staticDS0, hE4.2, ginInf_not_publishedCollapse hE4 hF4⟩
  exact VanIdentification.ginInf_T5_ID

/-- Full witness assembly after the dD2c and dF4 closures. The all-label and
rooted SDE output is still a separate frozen ancestor of the moment theorem. -/
theorem ginInf_T6_short_of_E3 (hE3 : E3) (hE4 : E4Full relativeForm) : T6Short :=
  ginInf_T6_short_with_dependencies hE3 hE4
    FullEnvironmentEndpoint.ginInf_fullEnvironmentIdentification
    WindowTransferGinibre.ginInf_windowTransfer

end Ginibre.Dyn.T6
