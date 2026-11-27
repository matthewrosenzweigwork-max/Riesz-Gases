import Ginibre.Fluct.CompactWiener
import Mathlib.MeasureTheory.Integral.Gamma

/-! Reference path laws and Borel path maps for the T3 comparison. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.Dyn
open Ginibre.ConfSpace (Conf)
open JointCovariance (JointPath)
open RelativeForm (RelDom)
open Ginibre.Fluct (root rootProb IsPlanarWiener toBox)

namespace Ginibre.Fluct.T3

abbrev ScalarPath := C(ℝ≥0, ℝ)
abbrev PlanarPath := C(ℝ≥0, ℂ)
abbrev MacroPath := C(ℝ≥0, ℝ × ℝ)
abbrev TwoSidedPath := C(ℝ, ℝ)
abbrev OffsetPath (a b : ℝ) := C(Icc a b, ℝ)
abbrev TimeWindow (a b : ℝ≥0) := C(Icc a b, ℝ)

abbrev d := Ginibre.Static.DS0.dCoef
abbrev E := RelativeForm.relativeForm.energy
abbrev RealProcess := ℝ≥0 → JointPath → ℝ
abbrev X := RootedSDE.X

def scalarDisp (e : ℂ) (t : ℝ≥0) (w : JointPath) : ℝ := inner ℝ e (X t w - X 0 w)

structure ClockData where
  u : RelDom
  u₂ : RelDom
  v : RelDom
  h : RelDom
  uState : Conf → ℝ
  hState : Conf → ℝ
  uPath : JointPath → ScalarPath
  hPath : JointPath → ScalarPath
  envMart : RelDom → RealProcess
  martPath : JointPath → ScalarPath
  clockPath : JointPath → ScalarPath

def K (c : ClockData) : ℝ := E c.h c.h

def IsFullPlanarWiener (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ R : ℝ≥0, IsPlanarWiener R (P.map (toBox R))

def FullWiener : Prop :=
  ∃! P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P

def FullBrownianVersion : Prop :=
  ∃ B : JointPath → PlanarPath, Measurable B ∧
    (∀ᵐ w ∂root, ∀ t : ℝ≥0, B w t = RootedSDE.BRoot t w) ∧
    IsFullPlanarWiener (rootProb.map B)

/-- Reuse the measurable continuous version already supplied by the T1 contract. -/
def FullBrownianVersionFromT1 : Prop :=
  Ginibre.Fluct.CompactMaps → Ginibre.Fluct.BrownianVersion → FullBrownianVersion

/-- Compact restrictions determine laws on the continuous half-line path space. -/
def BoxRestrictionsDetermineFullLaw : Prop :=
  ∀ P Q : ProbabilityMeasure PlanarPath, (∀ R : ℝ≥0, P.map (toBox R) = Q.map (toBox R)) → P = Q

/-- Transfer the T1 compact laws and their uniqueness to the half-line. -/
def FullWienerFromT1 : Prop :=
  Ginibre.Fluct.CompactMaps → Ginibre.Fluct.BrownianVersion → Ginibre.Fluct.WienerExistsUnique → FullWiener

def oneSided (P : ProbabilityMeasure PlanarPath) : ProbabilityMeasure ScalarPath :=
  P.map (fun w => ⟨fun t => (w t).re, by fun_prop⟩)

def productLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : ProbabilityMeasure α) (q : ProbabilityMeasure β) : ProbabilityMeasure (α × β) :=
  ⟨(p : Measure α).prod (q : Measure β), inferInstance⟩

def iidLaw {α : Type*} [MeasurableSpace α] (n : ℕ) (p : ProbabilityMeasure α) :
    ProbabilityMeasure (Fin n → α) :=
  ⟨Measure.pi (fun _ : Fin n => (p : Measure α)), inferInstance⟩

def macroLaw (P : ProbabilityMeasure PlanarPath) (c : ClockData) : ProbabilityMeasure MacroPath :=
  (productLaw (oneSided P) (oneSided P)).map
    (fun w => ⟨fun t => (Real.sqrt d * w.1 t, Real.sqrt (8*K c) * w.2 t), by fun_prop⟩)

def glue (w : ScalarPath × ScalarPath) : TwoSidedPath :=
  ⟨fun x => w.1 x.toNNReal - w.1 0 + (w.2 (-x).toNNReal - w.2 0), by fun_prop⟩

def twoSided (P : ProbabilityMeasure PlanarPath) : ProbabilityMeasure TwoSidedPath :=
  (productLaw (oneSided P) (oneSided P)).map glue

def oriented (b : TwoSidedPath) (s x : ℝ) : ℝ :=
  Real.sqrt d * (b x - b (x-s/d))

def WindowCovariance : Prop :=
  ∀ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P →
    ∀ s x y : ℝ,
      let m := (twoSided P : Measure TwoSidedPath)
      MemLp (fun b => oriented b s x) 2 m ∧
      (∫ b, oriented b s x ∂m) = 0 ∧
      (∫ b, oriented b s x * oriented b s y ∂m) = max 0 (|s| - d*|x-y|)

def normal01 : ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩

def halfPow (T : ℝ≥0) : ℝ := Real.sqrt (T : ℝ)
def quarterPow (T : ℝ≥0) : ℝ := Real.sqrt (halfPow T)

def macroPath (e : ℂ) (c : ClockData) (T : ℝ≥0) (w : JointPath) : MacroPath :=
  ⟨fun t => ((halfPow T)⁻¹ * scalarDisp e (T*t) w,
    (halfPow T)⁻¹ * (c.clockPath w (T*t) - d * ((T*t : ℝ≥0) : ℝ))), by
    unfold scalarDisp X RootedSDE.X
    fun_prop⟩

def rawError (e : ℂ) (B : JointPath → ScalarPath) (t : ℝ≥0) (w : JointPath) : ℝ :=
  scalarDisp e t w - B w (d.toNNReal*t)

def localTime (T t : ℝ≥0) (x : ℝ) : ℝ≥0 :=
  ((T*t : ℝ≥0) + halfPow T*x : ℝ).toNNReal

def localError (e : ℂ) (B : JointPath → ScalarPath)
    (T t : ℝ≥0) (a b : ℝ) (w : JointPath) : OffsetPath a b :=
  ⟨fun x => (quarterPow T)⁻¹ * rawError e B (localTime T t x.val) w, by
    unfold rawError localTime scalarDisp X RootedSDE.X
    fun_prop⟩

def errorOn (e : ℂ) (B : JointPath → ScalarPath)
    (T a b : ℝ≥0) (w : JointPath) : TimeWindow a b :=
  ⟨fun t => (quarterPow T)⁻¹ * rawError e B (T*t.val) w, by
    unfold rawError scalarDisp X RootedSDE.X
    fun_prop⟩

def windowLimit {n : ℕ} (c : ClockData) (P : ProbabilityMeasure PlanarPath)
    (t : Fin n → ℝ≥0) (a b : ℝ) :
    ProbabilityMeasure (MacroPath × (Fin n → OffsetPath a b)) :=
  (productLaw (macroLaw P c) (iidLaw n (twoSided P))).map (fun w =>
    (w.1, fun j => ⟨fun x => oriented (w.2 j) ((w.1 (t j)).2) x.val, by
      unfold oriented
      fun_prop⟩))

def centreLimit {n : ℕ} (c : ClockData) (P : ProbabilityMeasure PlanarPath)
    (t : Fin n → ℝ≥0) : ProbabilityMeasure (MacroPath × (Fin n → ℝ)) :=
  (productLaw (macroLaw P c) (iidLaw n normal01)).map (fun w =>
    (w.1, fun j => Real.sqrt |(w.1 (t j)).2| * w.2 j))

def StandardizedLaw : ProbabilityMeasure ℝ :=
  (productLaw normal01 normal01).map (fun w =>
    Real.sqrt (Real.sqrt (Real.pi/2)) * Real.sqrt |w.1| * w.2)

def BorelPathMaps : Prop :=
  (∀ e c T, Measurable c.clockPath → Measurable (macroPath e c T)) ∧
  (∀ e (B : JointPath → ScalarPath) T t a b, Measurable B →
    Measurable (localError e B T t a b)) ∧
  (∀ e (B : JointPath → ScalarPath) T a b, Measurable B →
    Measurable (errorOn e B T a b)) ∧
  Measurable glue ∧
  ∀ (n : ℕ) (t : Fin n → ℝ≥0) (a b : ℝ),
    Measurable (fun w : MacroPath × (Fin n → TwoSidedPath) =>
      (w.1, fun j => (⟨fun x : Icc a b => oriented (w.2 j) ((w.1 (t j)).2) x.val,
        by unfold oriented; fun_prop⟩ : OffsetPath a b)))


/-- The joint evaluation map is Borel in the path and time variables. -/
private theorem measurable_evalPair {A B : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology C(A, B)] :
    Measurable (fun p : C(A, B) × A => p.1 p.2) :=
  continuous_eval.measurable

private theorem measures_eq_of_finite_evaluations {V : Type*}
    [MetricSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (P Q : ProbabilityMeasure C(ℝ≥0, V))
    (h : ∀ s : Finset ℝ≥0, (P : Measure C(ℝ≥0, V)).map (fun w (i : s) => w i.val) =
      (Q : Measure C(ℝ≥0, V)).map (fun w (i : s) => w i.val)) :
    P = Q := by
  let μ := (P : Measure C(ℝ≥0, V))
  let ν := (Q : Measure C(ℝ≥0, V))
  let ev (w : C(ℝ≥0, V)) (t : ℝ≥0) := w t
  have hev : Measurable ev := measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have hμ : IsProbabilityMeasure (μ.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure (ν.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have heq : μ.map ev = ν.map ev := by
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℝ≥0 => V))
      (fun _ => univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
      (iUnion_const (ι := ℕ) _) (fun _ => univ_mem_measurableCylinders _)
      (fun _ => measure_ne_top _ _) ?_
    intro U hU
    obtain ⟨s, D, hD, rfl⟩ := (mem_measurableCylinders _).mp hU
    rw [Measure.map_apply hev hD.cylinder, Measure.map_apply hev hD.cylinder]
    have hs : Measurable (fun (w : C(ℝ≥0, V)) (i : s) => w i.val) :=
      measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval i.val
    exact (Measure.map_apply hs hD).symm.trans
      ((congrArg (fun m => m D) (h s)).trans (Measure.map_apply hs hD))
  have hspace : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, V)) =
      MeasurableSpace.pi.comap ev := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, ev]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.pi.comap ev] A := by
    rw [← hspace]
    exact hA
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  exact (Measure.map_apply hev hD).symm.trans
    ((congrArg (fun m => m D) heq).trans (Measure.map_apply hev hD))

theorem boxRestrictionsDetermineFullLaw : BoxRestrictionsDetermineFullLaw := by
  intro P Q h
  apply measures_eq_of_finite_evaluations
  intro s
  let R : ℝ≥0 := s.sup id
  let evalOnBox (w : Ginibre.Fluct.BoxPath R) (i : s) :=
    w ⟨i.val, zero_le, Finset.le_sup (f := id) i.property⟩
  have hm : Measurable evalOnBox :=
    measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have heq := congrArg (fun m : ProbabilityMeasure (Ginibre.Fluct.BoxPath R) =>
    (m : Measure (Ginibre.Fluct.BoxPath R)).map evalOnBox) (h R)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hm (Ginibre.Fluct.measurable_toBox R)] at heq
  exact heq

theorem fullBrownianVersionFromT1 : FullBrownianVersionFromT1 := by
  intro hMaps hB
  obtain ⟨B, hBm, hBae, hBox⟩ := hB
  refine ⟨B, hBm, hBae, fun R => ?_⟩
  have heq : (rootProb.map B).map (toBox R) = rootProb.map (toBox R ∘ B) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (hMaps.1 R) hBm]
  exact heq ▸ (hBox R).1

theorem fullBrownianVersion : FullBrownianVersion :=
  fullBrownianVersionFromT1 Ginibre.Fluct.compactMaps Ginibre.Fluct.brownianVersion

theorem fullWienerFromT1 : FullWienerFromT1 := by
  intro hMaps hVer hUnique
  obtain ⟨B, _, _, hB⟩ := fullBrownianVersionFromT1 hMaps hVer
  refine ⟨rootProb.map B, hB, fun P hP => boxRestrictionsDetermineFullLaw _ _ fun R => ?_⟩
  obtain ⟨Q, _, hQ⟩ := hUnique R
  exact (hQ _ (hP R)).trans (hQ _ (hB R)).symm

theorem fullWiener : FullWiener :=
  fullWienerFromT1 Ginibre.Fluct.compactMaps Ginibre.Fluct.brownianVersion
    Ginibre.Fluct.wienerExistsUnique

/-- The full planar reference law with unit variance rate in each coordinate. -/
def planarWiener : ProbabilityMeasure PlanarPath := Classical.choose fullWiener.exists

theorem isFullPlanarWiener_planarWiener : IsFullPlanarWiener planarWiener :=
  Classical.choose_spec fullWiener.exists

private theorem measurable_scalarDisp (e : ℂ) (t : ℝ≥0) :
    Measurable (scalarDisp e t) := by
  change Measurable (fun w : JointPath => inner ℝ e ((w t).1 - (w 0).1))
  fun_prop

theorem measurable_glue : Measurable glue := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun w : ScalarPath × ScalarPath =>
    w.1 x.toNNReal - w.1 0 + (w.2 (-x).toNNReal - w.2 0))
  exact (((ContinuousMap.measurable_eval _).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval _).comp measurable_fst)).add
    (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval _).comp measurable_snd))

theorem borelPathMaps : BorelPathMaps := by
  refine ⟨?_, ?_, ?_, measurable_glue, ?_⟩
  · intro e c T hc
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : JointPath => ((halfPow T)⁻¹ * scalarDisp e (T*t) w,
      (halfPow T)⁻¹ * (c.clockPath w (T*t) - d * ((T*t : ℝ≥0) : ℝ))))
    exact (measurable_const.mul (measurable_scalarDisp e _)).prodMk
      (measurable_const.mul (((ContinuousMap.measurable_eval _).comp hc).sub measurable_const))
  · intro e B T t a b hB
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    change Measurable (fun w : JointPath => (quarterPow T)⁻¹ *
      (scalarDisp e (localTime T t x.val) w - B w (d.toNNReal * localTime T t x.val)))
    exact measurable_const.mul ((measurable_scalarDisp e _).sub
      ((ContinuousMap.measurable_eval _).comp hB))
  · intro e B T a b hB
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : JointPath => (quarterPow T)⁻¹ *
      (scalarDisp e (T*t.val) w - B w (d.toNNReal * (T*t.val))))
    exact measurable_const.mul ((measurable_scalarDisp e _).sub
      ((ContinuousMap.measurable_eval _).comp hB))
  · intro n t a b
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
      ContinuousMap.measurable_iff_eval.mpr fun x => ?_)
    let bPath (w : MacroPath × (Fin n → TwoSidedPath)) := w.2 j
    let shift (w : MacroPath × (Fin n → TwoSidedPath)) :=
      x.val - ((w.1 (t j)).2) / d
    have hb : Measurable bPath := (measurable_pi_apply j).comp measurable_snd
    have hs : Measurable shift := measurable_const.sub
      ((((ContinuousMap.measurable_eval _).comp measurable_fst).snd).div_const d)
    change Measurable (fun w => Real.sqrt d * (bPath w x.val - bPath w (shift w)))
    exact measurable_const.mul (((ContinuousMap.measurable_eval x.val).comp hb).sub
      (measurable_evalPair.comp (hb.prodMk hs)))

/-- Real projection as a Borel map on the full path space. -/
theorem measurable_realProjection :
    Measurable (fun w : PlanarPath => (⟨fun t => (w t).re, by fun_prop⟩ : ScalarPath)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    Complex.continuous_re.measurable.comp (ContinuousMap.measurable_eval t)

/-- The two Brownian paths are scaled independently in the macro law. -/
theorem measurable_macroLawMap (c : ClockData) :
    Measurable (fun w : ScalarPath × ScalarPath => (⟨fun t =>
      (Real.sqrt d * w.1 t, Real.sqrt (8*K c) * w.2 t), by fun_prop⟩ : MacroPath)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_const.mul ((ContinuousMap.measurable_eval t).comp measurable_fst)).prodMk
      (measurable_const.mul ((ContinuousMap.measurable_eval t).comp measurable_snd))

theorem measurable_centreLimitMap {n : ℕ} (t : Fin n → ℝ≥0) :
    Measurable (fun w : MacroPath × (Fin n → ℝ) =>
      (w.1, fun j => Real.sqrt |(w.1 (t j)).2| * w.2 j)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
    (Real.continuous_sqrt.measurable.comp
      (((ContinuousMap.measurable_eval _).comp measurable_fst).snd.abs)).mul
      ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_standardizedMap :
    Measurable (fun w : ℝ × ℝ =>
      Real.sqrt (Real.sqrt (Real.pi/2)) * Real.sqrt |w.1| * w.2) :=
  (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_fst.abs)).mul measurable_snd

open ProbabilityTheory
open Ginibre.Dirichlet.CharacteristicBrownian (coord)

def realIncrementArray {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (w : ScalarPath)
    (i : Fin n) : ℝ :=
  w (t i.succ) - w (t i.castSucc)

def realGaussianArray {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (t i.succ - t i.castSucc))

/-- A scalar path starts at zero and has the specified independent normal increments
on every ordered grid starting at zero. -/
def IsFullRealWiener (P : ProbabilityMeasure ScalarPath) : Prop :=
  (∀ᵐ w ∂(P : Measure ScalarPath), w 0 = 0) ∧
  ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → t 0 = 0 →
    (P : Measure ScalarPath).map (realIncrementArray t) = realGaussianArray t

def FullRealWiener : Prop :=
  ∃! P : ProbabilityMeasure ScalarPath, IsFullRealWiener P

private theorem measurable_realIncrementArray {n : ℕ} (t : Fin (n+1) → ℝ≥0) :
    Measurable (realIncrementArray t) :=
  measurable_pi_iff.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

private theorem gaussianGrid_map_real {n : ℕ} (v : Fin n → ℝ≥0) :
    (Measure.pi (fun ij : Fin n × Fin 2 => gaussianReal 0 (v ij.1))).map
      (fun u i => u (i,0)) = Measure.pi (fun i => gaussianReal 0 (v i)) := by
  classical
  symm
  apply Measure.pi_eq
  intro S hS
  let U (ij : Fin n × Fin 2) := if ij.2 = 0 then S ij.1 else (univ : Set ℝ)
  have hp : (fun u : Fin n × Fin 2 → ℝ => fun i => u (i,0)) ⁻¹' pi univ S = pi univ U := by
    ext u
    simp only [mem_preimage, mem_univ_pi, Prod.forall, U]
    constructor
    · intro h i j
      by_cases h0 : j = 0
      · simpa [h0] using h i
      · simp [h0]
    · intro h i
      simpa using h i (0 : Fin 2)
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_pi_apply (i,0))
    (MeasurableSet.univ_pi hS), hp, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  simp [U]

theorem isFullRealWiener_oneSided {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) : IsFullRealWiener (oneSided P) := by
  let realPath : PlanarPath → ScalarPath := fun w => ⟨fun t => (w t).re, by fun_prop⟩
  have hreal : Measurable realPath := measurable_realProjection
  change IsFullRealWiener (P.map realPath)
  constructor
  · have hz : ∀ᵐ w ∂((P.map (toBox 0)) : Measure (Ginibre.Fluct.BoxPath 0)),
        w ⟨0, by simp, by simp⟩ = 0 :=
      (hP 0).1.mono fun w hw => hw _ rfl
    rw [ProbabilityMeasure.toMeasure_map] at hz ⊢
    have hz' := (ae_map_iff (Ginibre.Fluct.measurable_toBox 0).aemeasurable
      ((ContinuousMap.measurable_eval (⟨0, by simp, by simp⟩ : Ginibre.Fluct.TimeBox 0))
        (measurableSet_singleton (0 : ℂ)))).mp hz
    apply (ae_map_iff hreal.aemeasurable
      ((ContinuousMap.measurable_eval (0 : ℝ≥0)) (measurableSet_singleton (0 : ℝ)))).mpr
    exact hz'.mono fun w hw => congrArg Complex.re hw
  · intro n t ht ht0
    let R := t (Fin.last n)
    let tBox (i : Fin (n+1)) : Ginibre.Fluct.TimeBox R :=
      ⟨t i, zero_le, ht (Fin.le_last _)⟩
    have htBox : Monotone tBox := fun _ _ h => ht h
    have hbox := (hP R).2 n tBox htBox ht0
    let proj (a : Fin n × Fin 2 → ℝ) (i : Fin n) := a (i,0)
    have hproj : Measurable proj := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have heq : realIncrementArray t ∘ realPath =
        proj ∘ Ginibre.Fluct.planarIncrementArray tBox ∘ toBox R := by
      funext w i
      simp [realIncrementArray, realPath, proj, Ginibre.Fluct.planarIncrementArray,
        toBox, coord, tBox]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_realIncrementArray t) hreal,
      heq, ← Measure.map_map hproj ((Ginibre.Fluct.measurable_planarIncrementArray tBox).comp
        (Ginibre.Fluct.measurable_toBox R)),
      ← Measure.map_map (Ginibre.Fluct.measurable_planarIncrementArray tBox)
        (Ginibre.Fluct.measurable_toBox R), ← ProbabilityMeasure.toMeasure_map, hbox]
    exact gaussianGrid_map_real (fun i => t i.succ - t i.castSucc)

private theorem realGrid_sum_increment {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (w : ScalarPath) (i : Fin (n+1)) :
    (∑ j ∈ Finset.range i.val,
      if h : j < n then realIncrementArray t w ⟨j,h⟩ else 0) = w (t i) - w (t 0) := by
  let v (j : ℕ) := w (t ⟨min n j, Nat.lt_succ_of_le (min_le_left _ _)⟩)
  calc
    _ = ∑ j ∈ Finset.range i.val, (v (j+1) - v j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
      rw [dite_eq_left hjn]
      have ha : (⟨j,hjn⟩ : Fin n).castSucc =
          (⟨min n j, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) :=
        Fin.ext (min_eq_right hjn.le).symm
      have hb : (⟨j,hjn⟩ : Fin n).succ =
          (⟨min n (j+1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) :=
        Fin.ext (min_eq_right (Nat.succ_le_of_lt hjn)).symm
      simp only [realIncrementArray, ha, hb, v]
    _ = v i.val - v 0 := Finset.sum_range_sub v i.val
    _ = _ := by simp [v, min_eq_right (Nat.le_of_lt_succ i.isLt)]

theorem isFullRealWiener_unique {P Q : ProbabilityMeasure ScalarPath}
    (hP : IsFullRealWiener P) (hQ : IsFullRealWiener Q) : P = Q := by
  classical
  apply measures_eq_of_finite_evaluations
  intro s
  let S := insert (0 : ℝ≥0) s
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨0, hz⟩)
  let e : Fin (n+1) ≃o S := S.orderIsoOfFin hn
  let t (i : Fin (n+1)) : ℝ≥0 := (e i).val
  have ht : Monotone t := fun _ _ h => e.monotone h
  have ht0 : t 0 = 0 := by
    have hle := ht (show (0 : Fin (n+1)) ≤ e.symm ⟨0, hz⟩ from Fin.zero_le _)
    change t 0 ≤ (e (e.symm ⟨0,hz⟩)).val at hle
    exact le_antisymm (by simpa only [OrderIso.apply_symm_apply] using hle) zero_le
  let k (i : s) : Fin (n+1) := e.symm ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  let reconstruct (a : Fin n → ℝ) (i : s) :=
    ∑ j ∈ Finset.range (k i).val, if h : j < n then a ⟨j,h⟩ else 0
  have hm : Measurable reconstruct := by
    apply measurable_pi_iff.mpr
    intro i
    apply Finset.measurable_sum
    intro j hj
    have h : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ (k i).isLt)
    simpa only [dite_eq_left h] using measurable_pi_apply (⟨j,h⟩ : Fin n)
  have hf (w : ScalarPath) (hw : w 0 = 0) :
      (fun i : s => w i.val) = reconstruct (realIncrementArray t w) := by
    funext i
    rw [show reconstruct (realIncrementArray t w) i = w (t (k i)) - w (t 0) from
      realGrid_sum_increment t w (k i), ht0, hw, sub_zero]
    simp [t,k]
  calc
    _ = (realGaussianArray t).map reconstruct := by
      rw [← hP.2 n t ht ht0, Measure.map_map hm (measurable_realIncrementArray t)]
      exact Measure.map_congr (hP.1.mono hf)
    _ = _ := by
      rw [← hQ.2 n t ht ht0, Measure.map_map hm (measurable_realIncrementArray t)]
      exact (Measure.map_congr (hQ.1.mono hf)).symm

def realWiener : ProbabilityMeasure ScalarPath := oneSided planarWiener

theorem isFullRealWiener_realWiener : IsFullRealWiener realWiener :=
  isFullRealWiener_oneSided isFullPlanarWiener_planarWiener

theorem fullRealWiener : FullRealWiener :=
  ⟨realWiener, isFullRealWiener_realWiener, fun _ h =>
    isFullRealWiener_unique h isFullRealWiener_realWiener⟩


theorem productLaw_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (P : ProbabilityMeasure U) (Q : ProbabilityMeasure V) :
    MeasurePreserving Prod.fst (productLaw P Q : Measure (U × V)) P :=
  measurePreserving_fst

theorem productLaw_snd {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (P : ProbabilityMeasure U) (Q : ProbabilityMeasure V) :
    MeasurePreserving Prod.snd (productLaw P Q : Measure (U × V)) Q :=
  measurePreserving_snd

theorem iidLaw_eval {U : Type*} [MeasurableSpace U]
    (n : ℕ) (P : ProbabilityMeasure U) (i : Fin n) :
    MeasurePreserving (Function.eval i) (iidLaw n P : Measure (Fin n → U)) P :=
  measurePreserving_eval (fun _ : Fin n => (P : Measure U)) i

theorem productLaw_independent {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (P : ProbabilityMeasure U) (Q : ProbabilityMeasure V) :
    IndepFun Prod.fst Prod.snd (productLaw P Q : Measure (U × V)) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem iidLaw_independent {U : Type*} [MeasurableSpace U]
    (n : ℕ) (P : ProbabilityMeasure U) :
    iIndepFun (fun (i : Fin n) (w : Fin n → U) => w i) (iidLaw n P : Measure (Fin n → U)) :=
  iIndepFun_pi (μ := fun _ : Fin n => (P : Measure U)) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)

/-- Splitting the macro path into its two coordinate paths recovers the
product of the two independently scaled scalar Wiener laws. -/
theorem macroLaw_coordinatePaths (P : ProbabilityMeasure PlanarPath) (c : ClockData) :
    (macroLaw P c).map (fun w => ((⟨fun t => (w t).1, by fun_prop⟩ : ScalarPath),
      (⟨fun t => (w t).2, by fun_prop⟩ : ScalarPath))) =
    productLaw ((oneSided P).map (fun w => (⟨fun t => Real.sqrt d * w t, by fun_prop⟩ : ScalarPath)))
      ((oneSided P).map (fun w => (⟨fun t => Real.sqrt (8*K c) * w t, by fun_prop⟩ : ScalarPath))) := by
  let split (w : MacroPath) : ScalarPath × ScalarPath :=
    (⟨fun t => (w t).1, by fun_prop⟩, ⟨fun t => (w t).2, by fun_prop⟩)
  have hsplit : Measurable split := by
    refine (show Measurable (fun w => (split w).1) from ?_).prodMk
      (show Measurable (fun w => (split w).2) from ?_)
    · exact ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t).fst
    · exact ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t).snd
  let scale (a : ℝ) (w : ScalarPath) : ScalarPath := ⟨fun t => a * w t, by fun_prop⟩
  have hscale (a : ℝ) : Measurable (scale a) :=
    ContinuousMap.measurable_iff_eval.mpr fun t => measurable_const.mul (ContinuousMap.measurable_eval t)
  let merge (w : ScalarPath × ScalarPath) : MacroPath :=
    ⟨fun t => (Real.sqrt d * w.1 t, Real.sqrt (8*K c) * w.2 t), by fun_prop⟩
  have hmerge : Measurable merge := measurable_macroLawMap c
  let p := oneSided P
  change ((productLaw p p).map merge).map split =
    productLaw (p.map (scale (Real.sqrt d))) (p.map (scale (Real.sqrt (8*K c))))
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map hsplit hmerge]
  change ((p : Measure ScalarPath).prod p).map (split ∘ merge) =
    ((p.map (scale (Real.sqrt d)) : ProbabilityMeasure ScalarPath) : Measure ScalarPath).prod
      ((p.map (scale (Real.sqrt (8*K c))) : ProbabilityMeasure ScalarPath) : Measure ScalarPath)
  simp only [ProbabilityMeasure.toMeasure_map]
  exact (Measure.map_prod_map p p (hscale _) (hscale _)).symm

/-- Restriction to the positive and reflected negative half-lines. -/
def halfPaths (b : TwoSidedPath) : ScalarPath × ScalarPath :=
  (⟨fun t => b t, by fun_prop⟩, ⟨fun t => b (-(t : ℝ)), by fun_prop⟩)

theorem measurable_halfPaths : Measurable halfPaths := by
  refine (show Measurable (fun b => (halfPaths b).1) from ?_).prodMk
    (show Measurable (fun b => (halfPaths b).2) from ?_)
  · exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t : ℝ)
  · exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (-(t : ℝ))

theorem twoSided_map_halfPaths {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P) :
    (twoSided P).map halfPaths = productLaw (oneSided P) (oneSided P) := by
  let q := oneSided P
  have hz := (isFullRealWiener_oneSided hP).1
  have hfst := (productLaw_fst q q).quasiMeasurePreserving.ae hz
  have hsnd := (productLaw_snd q q).quasiMeasurePreserving.ae hz
  apply ProbabilityMeasure.toMeasure_injective
  simp only [twoSided, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_halfPaths measurable_glue]
  have hcomp : halfPaths ∘ glue =ᵐ[(productLaw q q : Measure (ScalarPath × ScalarPath))] id := by
    filter_upwards [hfst, hsnd] with w h₁ h₂
    change w.1 0 = 0 at h₁
    change w.2 0 = 0 at h₂
    apply Prod.ext <;> ext t
    · have ht : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr t.coe_nonneg)
      simp [halfPaths, glue, ht, h₁, h₂]
    · have ht : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr t.coe_nonneg)
      simp [halfPaths, glue, ht, h₁, h₂]
  rw [Measure.map_congr hcomp, Measure.map_id]

theorem twoSided_start_zero (P : ProbabilityMeasure PlanarPath) :
    ∀ᵐ b ∂(twoSided P : Measure TwoSidedPath), b 0 = 0 := by
  rw [twoSided, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_glue.aemeasurable
    (ContinuousMap.measurable_eval (0 : ℝ) (measurableSet_singleton (0 : ℝ)))).mpr
  exact Eventually.of_forall fun w => by simp [glue]

private theorem realIncrementLaw_of_le {Q : ProbabilityMeasure ScalarPath}
    (hQ : IsFullRealWiener Q) {x y : ℝ≥0} (h : y ≤ x) :
    HasLaw (fun w : ScalarPath => w x - w y) (gaussianReal 0 (x-y)) (Q : Measure ScalarPath) := by
  let t : Fin 3 → ℝ≥0 := ![0, y, x]
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hg := hQ.2 2 t ht rfl
  let v (j : Fin 2) := gaussianReal 0 (t j.succ - t j.castSucc)
  have hproj := (measurePreserving_eval (μ := v) (1 : Fin 2)).map_eq
  have hm : Measurable (fun w : ScalarPath => w x - w y) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  refine ⟨hm.aemeasurable, ?_⟩
  have heq : (fun w : ScalarPath => w x - w y) =
      Function.eval (1 : Fin 2) ∘ realIncrementArray t := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply _) (measurable_realIncrementArray t), hg]
  exact hproj

theorem realIncrementLaw {Q : ProbabilityMeasure ScalarPath}
    (hQ : IsFullRealWiener Q) (x y : ℝ≥0) :
    HasLaw (fun w : ScalarPath => w x - w y) (gaussianReal 0 |(x : ℝ)-y|.toNNReal)
      (Q : Measure ScalarPath) := by
  rcases le_total y x with h | h
  · have heq : |(x : ℝ)-y|.toNNReal = x-y := by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      rw [← NNReal.coe_sub h, Real.toNNReal_coe]
    rw [heq]
    exact realIncrementLaw_of_le hQ h
  · have heq : |(x : ℝ)-y|.toNNReal = y-x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      rw [← NNReal.coe_sub h, Real.toNNReal_coe]
    rw [heq]
    simpa only [neg_zero, Pi.neg_def, neg_sub] using (gaussianReal_neg (realIncrementLaw_of_le hQ h))

private theorem abs_pos_neg_piece (x y : ℝ) :
    |(x.toNNReal : ℝ) - y.toNNReal| + |(((-x).toNNReal) : ℝ) - (-y).toNNReal| =
      |x-y| := by
  simp only [Real.coe_toNNReal', abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- On the joined law, an increment over arbitrary real endpoints is centered
normal with variance the distance between its endpoints. -/
theorem twoSided_incrementLaw {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (x y : ℝ) :
    HasLaw (fun b : TwoSidedPath => b x - b y) (gaussianReal 0 |x-y|.toNNReal)
      (twoSided P : Measure TwoSidedPath) := by
  let q := oneSided P
  have hq := isFullRealWiener_oneSided hP
  let f (w : ScalarPath) := w x.toNNReal - w y.toNNReal
  let g (w : ScalarPath) := w (-x).toNNReal - w (-y).toNNReal
  have hfm : Measurable f := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hgm : Measurable g := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hf := (realIncrementLaw hq x.toNNReal y.toNNReal).comp
    (show HasLaw Prod.fst q (productLaw q q : Measure (ScalarPath × ScalarPath)) from
      ⟨measurable_fst.aemeasurable, (productLaw_fst q q).map_eq⟩)
  have hg := (realIncrementLaw hq (-x).toNNReal (-y).toNNReal).comp
    (show HasLaw Prod.snd q (productLaw q q : Measure (ScalarPath × ScalarPath)) from
      ⟨measurable_snd.aemeasurable, (productLaw_snd q q).map_eq⟩)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hfm hgm) hf hg
  have hv : |(x.toNNReal : ℝ)-y.toNNReal|.toNNReal +
      |(((-x).toNNReal) : ℝ)-(-y).toNNReal|.toNNReal = |x-y|.toNNReal := by
    apply NNReal.eq
    simpa only [NNReal.coe_add, Real.coe_toNNReal', max_eq_left (abs_nonneg (_ : ℝ))] using abs_pos_neg_piece x y
  have hm : Measurable (fun b : TwoSidedPath => b x - b y) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [twoSided, ProbabilityMeasure.toMeasure_map, Measure.map_map hm measurable_glue]
  have heq : (fun b : TwoSidedPath => b x - b y) ∘ glue = (f ∘ Prod.fst) + (g ∘ Prod.snd) := by
    funext w
    change (w.1 x.toNNReal - w.1 0 + (w.2 (-x).toNNReal - w.2 0)) -
      (w.1 y.toNNReal - w.1 0 + (w.2 (-y).toNNReal - w.2 0)) = f w.1 + g w.2
    dsimp [f,g]
    ring
  rw [heq]
  change Measure.map ((fun w : ScalarPath × ScalarPath => f w.1) + fun w => g w.2)
    ((q : Measure ScalarPath).prod q) = _
  rw [hsum, add_zero, hv]


private theorem gaussianSecond (v : ℝ≥0) :
    (∫ z, z^2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

private theorem twoSided_increment_moments {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (x y : ℝ) :
    let m := (twoSided P : Measure TwoSidedPath)
    MemLp (fun b : TwoSidedPath => b x - b y) 2 m ∧
    (∫ b, b x - b y ∂m) = 0 ∧ (∫ b, (b x - b y)^2 ∂m) = |x-y| := by
  have hl := twoSided_incrementLaw hP x y
  refine ⟨hl.memLp (memLp_id_gaussianReal 2), hl.integral_eq.trans integral_id_gaussianReal, ?_⟩
  exact (hl.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable).trans
    ((gaussianSecond _).trans (Real.coe_toNNReal _ (abs_nonneg _)))

private theorem abs_overlap (a k : ℝ) :
    (|k+a| + |k-a|) / 2 - |k| = max 0 (|a|-|k|) := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem windowCovariance : WindowCovariance := by
  intro P hP s x y
  let m := (twoSided P : Measure TwoSidedPath)
  let a := s/d
  have hd : 0 < d := Ginibre.Static.DS0.staticDS0.1.trans_le Ginibre.Static.DS0.staticDS0.2.2.2.1
  have hx := twoSided_increment_moments hP x (x-a)
  refine ⟨hx.1.const_mul _, ?_, ?_⟩
  · change (∫ b, Real.sqrt d * (b x - b (x-a)) ∂m) = 0
    rw [integral_const_mul, hx.2.1, mul_zero]
  · let sq (u v : ℝ) (b : TwoSidedPath) := (b u - b v)^2
    have hi (u v : ℝ) : Integrable (sq u v) m :=
      (twoSided_increment_moments hP u v).1.integrable_sq
    have hsq (u v : ℝ) : (∫ b, sq u v b ∂m) = |u-v| :=
      (twoSided_increment_moments hP u v).2.2
    have hpoint (b : TwoSidedPath) :
        oriented b s x * oriented b s y = (d/2) *
          ((sq x (y-a) b + sq (x-a) y b) - (sq x y b + sq (x-a) (y-a) b)) := by
      unfold oriented sq
      have hroot := Real.sq_sqrt hd.le
      calc
        _ = (Real.sqrt d)^2 * ((b x - b (x-a)) * (b y - b (y-a))) := by
          change Real.sqrt d * (b x - b (x-a)) * (Real.sqrt d * (b y - b (y-a))) = _
          ring
        _ = _ := by rw [hroot]; ring
    change (∫ b, oriented b s x * oriented b s y ∂m) = _
    simp_rw [hpoint]
    have hsub := integral_sub ((hi x (y-a)).add (hi (x-a) y)) ((hi x y).add (hi (x-a) (y-a)))
    simp only [Pi.add_apply] at hsub
    rw [integral_const_mul, hsub, integral_add (hi x (y-a)) (hi (x-a) y),
      integral_add (hi x y) (hi (x-a) (y-a))]
    simp only [hsq]
    have h₁ : x - (y-a) = (x-y)+a := by ring
    have h₂ : x-a-y = (x-y)-a := by ring
    have h₃ : x-a-(y-a) = x-y := by ring
    rw [h₁,h₂,h₃]
    calc
      _ = d * ((|(x-y)+a| + |(x-y)-a|)/2 - |x-y|) := by ring
      _ = d * max 0 (|a|-|x-y|) := by rw [abs_overlap]
      _ = max 0 (|s| - d*|x-y|) := by
        rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub]
        congr 1
        rw [show |a| = |s| / d by simp [a, abs_div, abs_of_pos hd]]
        field_simp


def StandardizedMoments : Prop :=
  let m := (StandardizedLaw : Measure ℝ)
  MemLp (id : ℝ → ℝ) 4 m ∧ (∫ r, r ∂m) = 0 ∧
    (∫ r, r^2 ∂m) = 1 ∧ (∫ r, r^4 ∂m) = 3*Real.pi/2

private theorem stdGaussian_abs_moment (n : ℕ) :
    (∫ z, |z|^n ∂gaussianReal 0 1) =
      (Real.sqrt (2*Real.pi))⁻¹ *
        ((1/2 : ℝ) ^ (-((n : ℝ)+1)/2) * Real.Gamma (((n : ℝ)+1)/2)) := by
  have hpdf : ∀ z : ℝ, gaussianPDFReal 0 1 z • |z|^n =
      (Real.sqrt (2*Real.pi))⁻¹ * (|z|^n * Real.exp (-(1/2 : ℝ)*|z|^2)) := by
    intro z
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
    ring_nf
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [hpdf]
  rw [integral_const_mul, integral_comp_abs (f := fun z => z^n * Real.exp (-(1/2 : ℝ)*z^2))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := 1/2)
    (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  simp only [Real.rpow_two, Real.rpow_natCast] at h
  rw [h]
  ring

private theorem stdGaussian_abs_first :
    (∫ z, |z| ∂gaussianReal 0 1) = 2 / Real.sqrt (2 * Real.pi) := by
  have h := stdGaussian_abs_moment 1
  norm_num [Real.Gamma_one, Real.rpow_neg_one] at h
  rw [h, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  ring

private theorem stdGaussian_fourth :
    (∫ z, z^4 ∂gaussianReal 0 1) = 3 := by
  have h := stdGaussian_abs_moment 4
  simp only [Nat.cast_ofNat] at h
  have hg₁ := Real.Gamma_add_one (s := 1/2) (by norm_num)
  have hg₂ := Real.Gamma_add_one (s := 3/2) (by norm_num)
  rw [show (1/2 : ℝ)+1 = 3/2 by norm_num, Real.Gamma_one_half_eq] at hg₁
  rw [show (3/2 : ℝ)+1 = 5/2 by norm_num, hg₁] at hg₂
  have hroot : Real.sqrt (1/2 : ℝ) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hp : (1/2 : ℝ) ^ (-((4 : ℝ)+1)/2) = 4 * Real.sqrt 2 := by
    rw [show -((4 : ℝ)+1)/2 = -(2 + 1/2) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    have hq : (1/2 : ℝ)^2 = 1/4 := by norm_num
    rw [hq]
    field_simp [show Real.sqrt (1/2 : ℝ) ≠ 0 by positivity]
    nlinarith
  have hs : (fun z : ℝ => z^4) = (fun z => |z|^4) := by
    funext z
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
  rw [hs, h, hp, show ((4 : ℝ)+1)/2 = 5/2 by norm_num, hg₂]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity,
    show Real.sqrt Real.pi ≠ 0 from (Real.sqrt_pos.2 Real.pi_pos).ne']
  ring

theorem standardizedMoments : StandardizedMoments := by
  let Φ := gaussianReal 0 1
  let F (w : ℝ × ℝ) := Real.sqrt (Real.sqrt (Real.pi/2)) * Real.sqrt |w.1| * w.2
  have hm : Measurable F := measurable_standardizedMap
  have hμ : (StandardizedLaw : Measure ℝ) = (Φ.prod Φ).map F := rfl
  have h₂ (w : ℝ × ℝ) : F w ^ 2 = Real.sqrt (Real.pi/2) * (|w.1| * w.2^2) := by
    dsimp [F]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    ring
  have h₄ (w : ℝ × ℝ) : F w ^ 4 = (Real.pi/2) * (w.1^2 * w.2^4) := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, h₂, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity [Real.pi_pos]), sq_abs, ← pow_mul]
  change MemLp id 4 (StandardizedLaw : Measure ℝ) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμ, ← integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
    have hpow : (fun r : ℝ => ‖r‖ ^ (4 : ℝ≥0∞).toReal) =
        (fun r => r^4) := by
      funext r
      rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_eq_abs, show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
    rw [show (fun r : ℝ => ‖id r‖ ^ (4 : ℝ≥0∞).toReal) = _ from hpow,
      integrable_map_measure (by fun_prop) hm.aemeasurable]
    simp only [Function.comp_def, h₄]
    have hf : Integrable (fun r : ℝ => r^2) Φ := (memLp_id_gaussianReal 2).integrable_sq
    have hg : Integrable (fun r : ℝ => r^4) Φ := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by decide)
      have heq (r : ℝ) : ‖r‖^4 = r^4 := by
        rw [Real.norm_eq_abs, show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
      simpa only [id_eq, heq] using h
    exact (hf.smul_prod hg).const_mul _
  · rw [hμ, integral_map hm.aemeasurable (measurable_id'.aestronglyMeasurable)]
    change (∫ w, (Real.sqrt (Real.sqrt (Real.pi/2)) * Real.sqrt |w.1|) * w.2 ∂Φ.prod Φ) = 0
    rw [integral_prod_mul (fun r : ℝ => Real.sqrt (Real.sqrt (Real.pi/2)) * Real.sqrt |r|)
      (fun r : ℝ => r), integral_id_gaussianReal, mul_zero]
  · rw [hμ, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [h₂]
    rw [integral_const_mul, integral_prod_mul (fun r : ℝ => |r|) (fun r : ℝ => r^2)]
    dsimp [Φ]
    rw [stdGaussian_abs_first, gaussianSecond]
    have h : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi/2) := by
      rw [show 2 * Real.pi = 4 * (Real.pi/2) by ring, Real.sqrt_mul (by norm_num)]
      norm_num
    rw [h]
    norm_num
    field_simp [show Real.sqrt (Real.pi/2) ≠ 0 from (Real.sqrt_pos.2 (by positivity [Real.pi_pos])).ne']
  · rw [hμ, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [h₄]
    rw [integral_const_mul, integral_prod_mul (fun r : ℝ => r^2) (fun r : ℝ => r^4)]
    dsimp [Φ]
    rw [gaussianSecond, stdGaussian_fourth]
    norm_num
    ring

end Ginibre.Fluct.T3
