import Ginibre.Dirichlet.RegularKernels
import Ginibre.Dirichlet.RationalUpcrossings
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Uniqueness of canonical continuous-path laws for the same Dirichlet form. -/

noncomputable section

namespace Ginibre.Dirichlet.DiffusionUniqueness

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev Path (X : Type*) [TopologicalSpace X] := C(ℝ≥0, X)

def ev (t : ℝ≥0) (w : Path X) := w t

def shift (t : ℝ≥0) (w : Path X) : Path X :=
  ⟨fun s => w (t+s), w.continuous.comp (continuous_const.add continuous_id)⟩

def pt (P : Kernel X (Path X)) (t : ℝ≥0) : Kernel X X := P.map (ev t)

@[instance_reducible] def past (t : ℝ≥0) : MeasurableSpace (Path X) :=
  ⨆ s : Iic t, MeasurableSpace.comap (ev (X := X) s.val) inferInstance

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} (G : ClosedForm (Lp ℝ 2 m) D)

def good (P : Kernel X (Path X)) (Y : Set X) : Prop :=
  MeasurableSet Y ∧ G.cap Yᶜ = 0 ∧ ∀ x ∈ Y, ∀ᵐ w ∂(P x), ev 0 w = x ∧ ∀ t, ev t w ∈ Y

/-- A competitor has canonical continuous paths, proper positive-time rows and
the deterministic whole-future Markov identity on its defining set. -/
def competitor (P : Kernel X (Path X)) : Prop :=
  IsMarkovKernel P ∧ ∃ Y, good G P Y ∧
    (∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (pt P t)) ∧
    ∀ x ∈ Y, ∀ t : ℝ≥0, ∀ A : Set (Path X), MeasurableSet[past t] A →
      ∀ B : Set (Path X), MeasurableSet B →
        P x (A ∩ shift t ⁻¹' B) = ∫⁻ w in A, P (ev t w) B ∂(P x)

/-- Capacity zero implies nullity for the underlying form measure, also on Conf. -/
theorem measure_zero_of_polar {A : Set X} (hA : G.cap A = 0) : m A = 0 :=
  le_antisymm ((G.measure_le_cap A).trans hA.le) bot_le

omit [BorelSpace X] in
/-- Uniqueness of quasi-continuous versions on the original carrier. -/
theorem cap_ne_of_isQRep (hD : G.IsDirichlet) {v : Lp ℝ 2 m} {f g : X → ℝ}
    (hf : G.IsQRep v f) (hg : G.IsQRep v g) : G.cap {x | f x ≠ g x} = 0 :=
  G.quasiContinuous_unique hD hf.2.1 hg.2.1 (hf.2.2.symm.trans hg.2.2)

private theorem measurable_ev (t : ℝ≥0) : Measurable (ev (X := X) t) :=
  ContinuousMap.measurable_eval t

private theorem pt_apply (P : Kernel X (Path X)) (t : ℝ≥0) (x : X) :
    pt P t x = (P x).map (ev t) :=
  Kernel.map_apply P (measurable_ev t) x

variable [IsFiniteMeasure m] [SecondCountableTopology X]

/-- Two Markov kernels representing the same operator agree as measures off
one Borel polar set. This uses a countable generating algebra, and so needs
no compactness of the state carrier. -/
theorem representsQC_unique (hD : G.IsDirichlet) {T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m}
    {K L : Kernel X X} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : G.RepresentsQC T K) (hL : G.RepresentsQC T L) :
    ∃ N : Set X, MeasurableSet N ∧ G.cap N = 0 ∧ ∀ x ∉ N, K x = L x := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  let : Countable C := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace X› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hm (B : C) : MeasurableSet (B : Set X) := by
    rw [← hgen]
    exact MeasurableSpace.measurableSet_generateFrom B.property
  have hzero (B : C) : G.cap {x | K x B ≠ L x B} = 0 := by
    let f : X → ℝ := (B : Set X).indicator 1
    have hf : MemLp f 2 m := (memLp_const 1).indicator (hm B)
    have hfm : Measurable f := measurable_const.indicator (hm B)
    have hb : ∃ c : ℝ, ∀ x, |f x| ≤ c := ⟨1, fun x => by
      by_cases hx : x ∈ (B : Set X) <;> simp [f, hx]⟩
    have he : {x | K x B ≠ L x B} = {x | ClosedForm.act K f x ≠ ClosedForm.act L f x} := by
      ext x
      simp only [mem_ofPred_eq, ClosedForm.act, f, integral_indicator_one (hm B), measureReal_def]
      exact not_congr (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).symm
    rw [he]
    exact cap_ne_of_isQRep G hD (hK f hfm hb hf) (hL f hfm hb hf)
  obtain ⟨N, hNm, hsub, hN⟩ := G.exists_borel_polar_superset
    (show G.cap (⋃ B : C, {x | K x B ≠ L x B}) = 0 from
      measure_iUnion_null (μ := G.capacityOuterMeasure hD) hzero)
  refine ⟨N, hNm, hN, fun x hx => ?_⟩
  apply ext_of_generate_finite C hgen.symm
  · exact fun A hA B hB _ => isSetAlgebra_generateSetAlgebra.inter_mem hA hB
  · intro A hA
    by_contra h
    exact hx (hsub (mem_iUnion.mpr ⟨⟨A, hA⟩, h⟩))
  · simp

private def cylinder (a : ℚ≥0) (I : Finset ℚ≥0) (B : ℚ≥0 → Set X) : Set (Path X) :=
  {w | ∀ q ∈ I, ev ((q - a : ℚ≥0) : ℝ≥0) w ∈ B q}

omit [SecondCountableTopology X] in
private theorem measurableSet_cylinder (a : ℚ≥0) (I : Finset ℚ≥0) {B : ℚ≥0 → Set X}
    (hB : ∀ q, MeasurableSet (B q)) : MeasurableSet (cylinder a I B) := by
  have he : cylinder a I B =
      ⋂ q : I, ev ((q.val - a : ℚ≥0) : ℝ≥0) ⁻¹' B q.val := by
    ext w
    simp [cylinder]
  rw [he]
  exact MeasurableSet.iInter fun q => measurable_ev _ (hB q.val)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem cylinder_split {I : Finset ℚ≥0} {d a : ℚ≥0} (hd : d ∈ I)
    (hmin : ∀ q ∈ I, d ≤ q) (ha : a ≤ d) (B : ℚ≥0 → Set X) :
    cylinder a I B = ev ((d - a : ℚ≥0) : ℝ≥0) ⁻¹' B d ∩
      shift ((d - a : ℚ≥0) : ℝ≥0) ⁻¹' cylinder d (I.erase d) B := by
  classical
  ext w
  have he (q : ℚ≥0) (hq : q ∈ I) :
      ev ((q - d : ℚ≥0) : ℝ≥0) (shift ((d - a : ℚ≥0) : ℝ≥0) w) =
        ev ((q - a : ℚ≥0) : ℝ≥0) w := by
    change w (((d - a : ℚ≥0) : ℝ≥0) + ((q - d : ℚ≥0) : ℝ≥0)) = w ((q - a : ℚ≥0) : ℝ≥0)
    rw [← NNRat.cast_add, add_comm, tsub_add_tsub_cancel (hmin q hq) ha]
  constructor
  · intro hw
    refine ⟨hw d hd, fun q hq => ?_⟩
    have hq' := Finset.mem_of_mem_erase hq
    rw [he q hq']
    exact hw q hq'
  · rintro ⟨hw, hnext⟩ q hq
    by_cases hqd : q = d
    · subst q
      exact hw
    · exact (he q hq) ▸ hnext q (Finset.mem_erase.mpr ⟨hqd, hq⟩)

omit [SecondCountableTopology X] in
private theorem restart {P : Kernel X (Path X)} {x : X} {t : ℝ≥0}
    {U : Set X} {B : Set (Path X)} (hU : MeasurableSet U) (hB : MeasurableSet B)
    (hMark : ∀ A : Set (Path X), MeasurableSet[past t] A →
      ∀ C : Set (Path X), MeasurableSet C →
        P x (A ∩ shift t ⁻¹' C) = ∫⁻ w in A, P (ev t w) C ∂(P x)) :
    P x (ev t ⁻¹' U ∩ shift t ⁻¹' B) = ∫⁻ y in U, P y B ∂(pt P t x) := by
  have hmPast : Measurable[past t] (ev (X := X) t) :=
    Measurable.of_comap_le (le_iSup
      (fun s : Iic t => MeasurableSpace.comap (ev (X := X) s.val) inferInstance)
      ⟨t, mem_Iic.mpr le_rfl⟩)
  rw [hMark _ (hmPast hU) _ hB, pt_apply, ← lintegral_indicator hU,
    lintegral_map (((P.measurable_coe hB).indicator hU)) (measurable_ev t),
    ← lintegral_indicator (measurable_ev t hU)]
  apply lintegral_congr
  intro w
  by_cases hw : ev t w ∈ U <;> simp [hw]

omit [SecondCountableTopology X] in
private theorem pt_zero_of_normal {P : Kernel X (Path X)} [IsMarkovKernel P] {x : X}
    (hx : ∀ᵐ w ∂P x, ev 0 w = x) : pt P 0 x = Measure.dirac x := by
  rw [pt_apply, Measure.map_congr hx, Measure.map_const, measure_univ, one_smul]

variable [MetrizableSpace X]

private theorem rationalTrace_generates :
    (inferInstance : MeasurableSpace (Path X)) =
      MeasurableSpace.comap (fun (w : Path X) (q : ℚ≥0) => w (q : ℝ≥0)) MeasurableSpace.pi := by
  let trace (w : Path X) (q : ℚ≥0) := w (q : ℝ≥0)
  have hm : Measurable trace := Measurable.of_eval fun q => measurable_ev (q : ℝ≥0)
  let s : MeasurableSpace (Path X) := MeasurableSpace.comap trace MeasurableSpace.pi
  change ContinuousMap.measurableSpace = s
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => Measurable.comap_le ?_
    let right := RationalUpcrossings.right t
    have : NeBot right := RationalUpcrossings.right_neBot t
    have : right.IsCountablyGenerated := by unfold right RationalUpcrossings.right; infer_instance
    apply @measurable_of_tendsto_metrizable' (Path X) X s _ _ _ _ ℚ≥0
      (fun q w => w (q : ℝ≥0)) (ev t) right _ _
    · intro q
      exact (measurable_pi_apply q).comp (Measurable.of_comap_le le_rfl : Measurable[s] trace)
    · rw [tendsto_pi_nhds]
      intro w
      exact w.continuous.continuousAt.tendsto.comp
        (tendsto_comap.mono_right nhdsWithin_le_nhds)
  · exact measurable_iff_comap_le.mp hm

private theorem pathLaw_ext {P Q : Measure (Path X)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : ∀ (I : Finset ℚ≥0) (B : ℚ≥0 → Set X),
      (∀ q, MeasurableSet (B q)) → P (cylinder 0 I B) = Q (cylinder 0 I B)) : P = Q := by
  let trace (w : Path X) (q : ℚ≥0) := w (q : ℝ≥0)
  let C : Set (Set (ℚ≥0 → X)) := squareCylinders (fun _ => {B : Set X | MeasurableSet B})
  have hgen : (inferInstance : MeasurableSpace (Path X)) =
      MeasurableSpace.generateFrom (preimage trace '' C) := by
    rw [rationalTrace_generates, ← generateFrom_squareCylinders (α := fun _ : ℚ≥0 => X),
      MeasurableSpace.comap_generateFrom]
  apply ext_of_generate_finite _ hgen
  · have hpi : IsPiSystem C := isPiSystem_squareCylinders
      (fun _ _ hA _ hB _ => MeasurableSet.inter hA hB) (fun _ => MeasurableSet.univ)
    exact hpi.comap trace
  · rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
    have he : trace ⁻¹' ((I : Set ℚ≥0).pi B) = cylinder 0 I B := by
      ext w
      simp [trace, cylinder, Set.mem_pi, ev]
    rw [he]
    exact h I B (fun q => hB q (mem_univ q))
  · simp

/-- Two continuous-path competitors for the same form agree as path measures
from a single Borel co-polar set, simultaneously at every retained start. -/
theorem exists_pathLaw_eq (hD : G.IsDirichlet) {P Q : Kernel X (Path X)}
    (hP : competitor G P) (hQ : competitor G Q) :
    ∃ Y : Set X, MeasurableSet Y ∧ G.cap Yᶜ = 0 ∧ ∀ x ∈ Y, P x = Q x := by
  classical
  obtain ⟨hPK, YP, ⟨_, hYP, hPn⟩, hPr, hPm⟩ := hP
  obtain ⟨hQK, YQ, ⟨_, hYQ, hQn⟩, hQr, hQm⟩ := hQ
  let _ := hPK
  let _ := hQK
  let K (q : ℚ≥0) := pt P (q : ℝ≥0)
  let L (q : ℚ≥0) := pt Q (q : ℝ≥0)
  have hK (q : ℚ≥0) : IsMarkovKernel (K q) := Kernel.IsMarkovKernel.map P (measurable_ev _)
  have hL (q : ℚ≥0) : IsMarkovKernel (L q) := Kernel.IsMarkovKernel.map Q (measurable_ev _)
  let Positive := {q : ℚ≥0 // 0 < q}
  let : Countable Positive := inferInstanceAs (Countable {q : ℚ≥0 // 0 < q})
  have hrow (q : Positive) : ∃ E : Set X, MeasurableSet E ∧ G.cap E = 0 ∧
      ∀ x ∉ E, K q.val x = L q.val x := by
    let _ := hK q.val
    let _ := hL q.val
    have hq : 0 < (q.val : ℝ≥0) := NNRat.cast_pos.mpr q.property
    exact representsQC_unique G hD (hPr _ hq) (hQr _ hq)
  choose E _ hE hEq using hrow
  let seed := (YPᶜ ∪ YQᶜ) ∪ ⋃ q, E q
  have hseed : G.cap seed = 0 := by
    change (G.capacityOuterMeasure hD) seed = 0
    exact measure_union_null (measure_union_null hYP hYQ) (measure_iUnion_null hE)
  let _ (q : Positive) : IsFiniteKernel (K q.val) := by
    let _ := hK q.val
    infer_instance
  obtain ⟨N, hNm, hN, hsub, hav⟩ := G.invariant_polar_hull hD
    (fun q : Positive => K q.val) (fun q : Positive => G.semigroup (q.val : ℝ≥0))
    (fun q => hPr _ (NNRat.cast_pos.mpr q.property)) hseed
  have hp (x : X) (hx : x ∉ N) : x ∈ YP :=
    not_not.mp fun h => hx (hsub (Or.inl (Or.inl h)))
  have hq (x : X) (hx : x ∉ N) : x ∈ YQ :=
    not_not.mp fun h => hx (hsub (Or.inl (Or.inr h)))
  have heq (x : X) (hx : x ∉ N) (q : ℚ≥0) : K q x = L q x := by
    rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ q from zero_le) with he | hpos
    · subst q
      have hpn := (hPn x (hp x hx)).mono fun _ h => h.1
      have hqn := (hQn x (hq x hx)).mono fun _ h => h.1
      simpa only [K, L, NNRat.cast_zero] using
        (pt_zero_of_normal hpn).trans (pt_zero_of_normal hqn).symm
    · exact hEq ⟨q, hpos⟩ x fun he => hx (hsub (Or.inr (mem_iUnion.mpr ⟨⟨q, hpos⟩, he⟩)))
  have hstay (x : X) (hx : x ∉ N) (q : ℚ≥0) : ∀ᵐ y ∂K q x, y ∉ N := by
    apply compl_mem_ae_iff.mpr
    rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ q from zero_le) with he | hpos
    · subst q
      have hpn := (hPn x (hp x hx)).mono fun _ h => h.1
      change pt P ((0 : ℚ≥0) : ℝ≥0) x N = 0
      rw [NNRat.cast_zero, pt_zero_of_normal hpn, Measure.dirac_apply' _ hNm]
      simp [hx]
    · exact hav x hx ⟨q, hpos⟩
  refine ⟨Nᶜ, hNm.compl, by simpa only [compl_compl] using hN, fun x hx => ?_⟩
  apply pathLaw_ext
  intro I B hB
  suffices h : ∀ (a : ℚ≥0), (∀ r ∈ I, a ≤ r) → ∀ y ∉ N,
      P y (cylinder a I B) = Q y (cylinder a I B) from h 0 (fun _ _ => zero_le) x hx
  refine Finset.strongInductionOn I ?_
  intro I ih a ha y hy
  rcases I.eq_empty_or_nonempty with rfl | hn
  · have : cylinder a ∅ B = univ := by ext w; simp [cylinder]
    simp [this]
  · let d := I.min' hn
    have hd := I.min'_mem hn
    have hmin (r : ℚ≥0) (hr : r ∈ I) : d ≤ r := I.min'_le r hr
    let A := cylinder d (I.erase d) B
    have hA : MeasurableSet A := measurableSet_cylinder d _ hB
    rw [cylinder_split hd hmin (ha d hd), restart (hB d) hA (hPm y (hp y hy) _),
      restart (hB d) hA (hQm y (hq y hy) _)]
    change (∫⁻ z in B d, P z A ∂K (d - a) y) = ∫⁻ z in B d, Q z A ∂L (d - a) y
    rw [← heq y hy (d - a)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (hstay y hy (d - a))] with z hz
    exact ih (I.erase d) (Finset.erase_ssubset hd) d
      (fun r hr => hmin r (Finset.mem_of_mem_erase hr)) z hz

/-- The reference localization output at the continuous-path carrier.
It is supplied by nest localization and transport in P8.C–D. -/
def CanRefineGood (R : Kernel X (Path X)) : Prop :=
  ∀ B : Set X, MeasurableSet B → G.cap Bᶜ = 0 →
    ∃ Y : Set X, Y ⊆ B ∧ good G R Y

/-- Comparison using a single common invariant set, obtained by refining the
reference realization and transferring its pathwise goodness by row equality. -/
theorem exists_common_good (hD : G.IsDirichlet) {R P Q : Kernel X (Path X)}
    (hR : competitor G R) (hrefine : CanRefineGood G R)
    (hP : competitor G P) (hQ : competitor G Q) :
    ∃ Y : Set X, good G P Y ∧ good G Q Y ∧ ∀ x ∈ Y, P x = Q x := by
  obtain ⟨A, hAm, hA, hPA⟩ := exists_pathLaw_eq G hD hP hR
  obtain ⟨B, hBm, hB, hQB⟩ := exists_pathLaw_eq G hD hQ hR
  have hab : G.cap (A ∩ B)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null (μ := G.capacityOuterMeasure hD) hA hB
  obtain ⟨Y, hsub, hYm, hY, hYpaths⟩ := hrefine (A ∩ B) (hAm.inter hBm) hab
  have hp (x : X) (hx : x ∈ Y) : P x = R x := hPA x (hsub hx).1
  have hq (x : X) (hx : x ∈ Y) : Q x = R x := hQB x (hsub hx).2
  refine ⟨Y, ⟨hYm, hY, ?_⟩, ⟨hYm, hY, ?_⟩, fun x hx => (hp x hx).trans (hq x hx).symm⟩
  · intro x hx
    rw [hp x hx]
    exact hYpaths x hx
  · intro x hx
    rw [hq x hx]
    exact hYpaths x hx

omit [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure m] [SecondCountableTopology X]
  [MetrizableSpace X] in
private theorem closedEmbedding_path_comp {S : Type*} [TopologicalSpace S]
    {j : C(S, X)} (hj : Topology.IsClosedEmbedding j) :
    Topology.IsClosedEmbedding (j.comp : Path S → Path X) := by
  have hRange : range (j.comp : Path S → Path X) =
      ⋂ t : ℝ≥0, (fun w : Path X => w t) ⁻¹' range j := by
    ext w
    rw [mem_iInter]
    constructor
    · rintro ⟨v, rfl⟩ t
      exact ⟨v t, rfl⟩
    · intro hw
      choose z hz using fun t => (show w t ∈ range j from hw t)
      have hcomp : (j : S → X) ∘ z = w := funext hz
      have hzcont : Continuous z := hj.isEmbedding.continuous_iff.mpr (hcomp ▸ w.continuous)
      exact ⟨⟨z, hzcont⟩, ContinuousMap.ext hz⟩
  exact ⟨ContinuousMap.isEmbedding_postcomp j hj.isEmbedding,
    hRange ▸ isClosed_iInter (fun _ => hj.isClosed_range.preimage (continuous_eval_const _))⟩

omit [IsFiniteMeasure m] [SecondCountableTopology X] [MetrizableSpace X] in
/-- Transfer arbitrary co-polar localization on the reference's compact carrier
to the very same reference law on the full state space, via its support law. -/
theorem canRefineGood_of_transport
    {S Z Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace Z] [MeasurableSpace Z] [MeasurableSpace Ω] {ν : Measure Z}
    (H : ClosedForm (Lp ℝ 2 ν) D)
    {j : C(S, X)} {q : S → Z} (hj : Topology.IsClosedEmbedding j)
    (hq : MeasurableEmbedding q)
    (hH : H.IsDirichlet) (hcap : ∀ A : Set X, G.cap A = H.cap (q '' (j ⁻¹' A)))
    {L : Kernel Z Ω} {P : Kernel S (Path S)} {R : Kernel X (Path X)} {C : Set Z}
    (hC : MeasurableSet C) (hCcap : H.cap Cᶜ = 0) (coord : ℝ≥0 → Ω → Z)
    (localize : ∀ B : Set Z, MeasurableSet B → H.cap Bᶜ = 0 →
      ∃ Y : Set Z, MeasurableSet Y ∧ H.cap Yᶜ = 0 ∧ Y ⊆ B ∧
        ∀ z ∈ Y, ∀ᵐ w ∂L z, ∀ t : ℝ≥0, coord t w ∈ Y)
    (encode : Path S → Ω) (hm : Measurable encode)
    (hmap : ∀ s, q s ∈ C → (P s).map encode = L (q s))
    (hext : ∀ s, q s ∈ C → R (j s) = (P s).map j.comp)
    (hzero : ∀ s, q s ∈ C → ∀ᵐ w ∂P s, ev 0 w = s)
    (hcoord : ∀ t w, coord t (encode w) = q (ev t w)) :
    CanRefineGood G R := by
  intro B hB hBcap
  have hjm := hj.measurableEmbedding
  let K := q '' (j ⁻¹' Bᶜ)
  have hK : H.cap K = 0 := (hcap Bᶜ).symm.trans hBcap
  have hCK : H.cap (C ∩ Kᶜ)ᶜ = 0 := by
    rw [compl_inter, compl_compl]
    exact measure_union_null (μ := H.capacityOuterMeasure hH) hCcap hK
  obtain ⟨Y, hYm, hYcap, hsub, hstay⟩ :=
    localize (C ∩ Kᶜ) (hC.inter (hq.measurableSet_image' (hjm.measurable hB.compl)).compl) hCK
  let A := j '' (q ⁻¹' Y)
  have hA : G.cap Aᶜ = 0 := by
    rw [hcap]
    apply le_antisymm _ bot_le
    refine (H.cap_mono ?_).trans hYcap.le
    rintro _ ⟨s, hs, rfl⟩ hqs
    exact hs ⟨s, hqs, rfl⟩
  refine ⟨A, ?_, hjm.measurableSet_image' (hq.measurable hYm), hA, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    by_contra hbad
    exact (hsub hs).2 ⟨s, hbad, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hqC := (hsub hs).1
    have ht := hstay (q s) hs
    rw [← hmap s hqC] at ht
    rw [hext s hqC, (closedEmbedding_path_comp hj).measurableEmbedding.ae_map_iff]
    filter_upwards [ae_of_ae_map hm.aemeasurable ht, hzero s hqC] with w hw h0
    refine ⟨congrArg j h0, fun t => ⟨ev t w, ?_, rfl⟩⟩
    change q (ev t w) ∈ Y
    simpa only [hcoord] using hw t

end Ginibre.Dirichlet.DiffusionUniqueness
