import Ginibre.Dirichlet.DiffusionUniqueness
import Ginibre.Dirichlet.EquilibriumPotential
import Ginibre.Dyn.TaggedQR

/-! Uniqueness of the one-mark Campbell diffusion, via σ-finite transition tests. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Ginibre.Dirichlet.ClosedForm

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

local notation "V" => Lp ℝ 2 μ

/-- Null sets for the base measure are avoided by a representing kernel
outside a polar set, for each fixed measurable null set. -/
private theorem avoid_null (hD : F.IsDirichlet) {T : V →L[ℝ] V} {K : Kernel X X}
    [IsFiniteKernel K] (hr : F.RepresentsQC T K) {A : Set X} (hm : MeasurableSet A)
    (hA : F.cap A = 0) : ∀ᶠ x in F.qFilter hD, K x A = 0 := by
  let f := A.indicator (fun _ : X => (1:ℝ))
  have hnull : μ A = 0 := le_antisymm ((F.measure_le_cap _).trans hA.le) bot_le
  have hf : MemLp f 2 μ := memLp_indicator_const 2 hm 1 (Or.inr (hnull.trans_ne ENNReal.zero_ne_top))
  have hzero : hf.toLp f = 0 := by
    apply Lp.ext
    refine hf.coeFn_toLp.trans (?_ : f =ᵐ[μ] (0 : X → ℝ)) |>.trans (Lp.coeFn_zero ..).symm
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact indicator_of_notMem hx _
  have hr' := hr f (measurable_const.indicator hm) ⟨1, fun x => by
    by_cases hx : x ∈ A <;> simp [f,hx]⟩ hf
  rw [hzero,map_zero] at hr'
  have he := F.quasiContinuous_unique hD hr'.2.1 (QuasiContinuous.const F 0)
    (hr'.2.2.symm.trans (Lp.coeFn_zero ..))
  have hqe : ∀ᶠ x in F.qFilter hD, act K f x = 0 := ae_iff.mpr he
  filter_upwards [hqe] with x hx
  change ∫ y, A.indicator (1 : X → ℝ) y ∂K x = 0 at hx
  rw [integral_indicator_one hm,measureReal_def,ENNReal.toReal_eq_zero_iff] at hx
  exact hx.resolve_right (measure_ne_top _ _)

/-- Enlarge a prescribed polar seed to a Borel polar set avoided by every
row off it, simultaneously for a countable family of representing kernels. -/
theorem invariant_polar_hull_of_rep {ι : Type*} [Countable ι] (hD : F.IsDirichlet)
    (K : ι → Kernel X X) [∀ j, IsFiniteKernel (K j)] (T : ι → V →L[ℝ] V)
    (hr : ∀ j, F.RepresentsQC (T j) (K j)) {A : Set X} (hA : F.cap A = 0) :
    ∃ N : Set X, MeasurableSet N ∧ F.cap N = 0 ∧ A ⊆ N ∧
      ∀ x ∉ N, ∀ j, K j x N = 0 := by
  classical
  let S := {B : Set X // MeasurableSet B ∧ F.cap B = 0}
  obtain ⟨B,hBm,hAB,hB⟩ := F.exists_borel_polar_superset hA
  let grow (B : S) : S := ⟨B.val ∪ ⋃ j, {x | K j x B.val ≠ 0},
    B.property.1.union (MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((K j).measurable_coe B.property.1) measurable_const).compl),
    by
      change (F.capacityOuterMeasure hD) _ = 0
      apply measure_union_null B.property.2
      exact measure_iUnion_null fun j => ae_iff.mp (F.avoid_null hD (hr j) B.property.1 B.property.2)⟩
  let seq (n : ℕ) := grow^[n] (⟨B,hBm,hB⟩ : S)
  let N := ⋃ n, (seq n).val
  refine ⟨N, MeasurableSet.iUnion fun n => (seq n).property.1, ?_,
    hAB.trans (subset_iUnion (fun n => (seq n).val) 0), ?_⟩
  · change (F.capacityOuterMeasure hD) _ = 0
    exact measure_iUnion_null fun n => (seq n).property.2
  · intro x hx j
    apply measure_iUnion_null
    intro n
    by_contra hn
    apply hx
    apply mem_iUnion.mpr
    refine ⟨n+1, ?_⟩
    change x ∈ (grow^[n+1] _).val
    rw [Function.iterate_succ_apply']
    exact Or.inr (mem_iUnion.mpr ⟨j,hn⟩)

end Ginibre.Dirichlet.ClosedForm

namespace Ginibre.Dirichlet.DiffusionUniqueness

open private measurable_ev pt_apply cylinder measurableSet_cylinder cylinder_split restart
  pt_zero_of_normal pathLaw_ext from Ginibre.Dirichlet.DiffusionUniqueness

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} [SigmaFinite m] (G : ClosedForm (Lp ℝ 2 m) D)
  [SecondCountableTopology X]

/-- Markov rows with the same QC action agree off one Borel polar set. Intersect the countable
determining algebra with finite-mass windows before taking its indicators as (L^2) tests. -/
theorem representsQC_unique_sigmaFinite (hD : G.IsDirichlet) {T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m}
    {K L : Kernel X X} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : G.RepresentsQC T K) (hL : G.RepresentsQC T L) :
    ∃ N : Set X, MeasurableSet N ∧ G.cap N = 0 ∧ ∀ x ∉ N, K x = L x := by
  classical
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  let : Countable C := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace X› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  let cut (p : C × ℕ) : Set X := (p.1 : Set X) ∩ spanningSets m p.2
  have hzero (p : C × ℕ) : G.cap {x | K x (cut p) ≠ L x (cut p)} = 0 := by
    have hm : MeasurableSet (cut p) :=
      ((hgen ▸ MeasurableSpace.measurableSet_generateFrom p.1.property) :
        MeasurableSet (p.1 : Set X)).inter (measurableSet_spanningSets m _)
    have hfin : m (cut p) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top m _)
    let f : X → ℝ := (cut p).indicator 1
    have hf : MemLp f 2 m := memLp_indicator_const 2 hm 1 (Or.inr hfin.ne)
    have hfm : Measurable f := measurable_const.indicator hm
    have hb : ∃ c : ℝ, ∀ x, |f x| ≤ c := ⟨1, fun x => by
      by_cases hx : x ∈ cut p <;> simp [f, hx]⟩
    have he : {x | K x (cut p) ≠ L x (cut p)} =
        {x | ClosedForm.act K f x ≠ ClosedForm.act L f x} := by
      ext x
      simp only [mem_ofPred_eq, ClosedForm.act, f, integral_indicator_one hm, measureReal_def]
      exact not_congr (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).symm
    rw [he]
    exact cap_ne_of_isQRep G hD (hK f hfm hb hf) (hL f hfm hb hf)
  obtain ⟨N, hNm, hsub, hN⟩ := G.exists_borel_polar_superset
    (show G.cap (⋃ p : C × ℕ, {x | K x (cut p) ≠ L x (cut p)}) = 0 from
      measure_iUnion_null (μ := G.capacityOuterMeasure hD) hzero)
  refine ⟨N, hNm, hN, fun x hx => ?_⟩
  apply ext_of_generate_finite C hgen.symm
  · exact fun A hA B hB _ => isSetAlgebra_generateSetAlgebra.inter_mem hA hB
  · intro A hA
    let B (n : ℕ) := cut (⟨A, hA⟩, n)
    have he (n : ℕ) : K x (B n) = L x (B n) := by
      by_contra h
      exact hx (hsub (mem_iUnion.mpr ⟨(⟨A,hA⟩,n), h⟩))
    have hm : Monotone B := fun _ _ hij => inter_subset_inter_right _ (monotone_spanningSets m hij)
    have hU : ⋃ n, B n = A := by
      simp only [B, cut, ← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [← hU, hm.measure_iUnion, hm.measure_iUnion]
    exact iSup_congr he
  · simp

variable [MetrizableSpace X]

/-- Two continuous-path competitors for the same form agree as path measures
from a single Borel co-polar set, simultaneously at every retained start. -/
theorem exists_pathLaw_eq_sigmaFinite (hD : G.IsDirichlet) {P Q : Kernel X (Path X)}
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
    exact representsQC_unique_sigmaFinite G hD (hPr _ hq) (hQr _ hq)
  choose E _ hE hEq using hrow
  let seed := (YPᶜ ∪ YQᶜ) ∪ ⋃ q, E q
  have hseed : G.cap seed = 0 := by
    change (G.capacityOuterMeasure hD) seed = 0
    exact measure_union_null (measure_union_null hYP hYQ) (measure_iUnion_null hE)
  let _ (q : Positive) : IsFiniteKernel (K q.val) := by
    let _ := hK q.val
    infer_instance
  obtain ⟨N, hNm, hN, hsub, hav⟩ := G.invariant_polar_hull_of_rep hD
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
  · have : cylinder a ∅ B = univ := by
      ext w
      change (∀ q ∈ (∅ : Finset ℚ≥0), ev ((q - a : ℚ≥0) : ℝ≥0) w ∈ B q) ↔ w ∈ univ
      simp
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

/-- Comparison using a single common invariant set, obtained by refining the
reference realization and transferring its pathwise goodness by row equality. -/
theorem exists_common_good_sigmaFinite (hD : G.IsDirichlet) {R P Q : Kernel X (Path X)}
    (hR : competitor G R) (hrefine : CanRefineGood G R)
    (hP : competitor G P) (hQ : competitor G Q) :
    ∃ Y : Set X, good G P Y ∧ good G Q Y ∧ ∀ x ∈ Y, P x = Q x := by
  obtain ⟨A, hAm, hA, hPA⟩ := exists_pathLaw_eq_sigmaFinite G hD hP hR
  obtain ⟨B, hBm, hB, hQB⟩ := exists_pathLaw_eq_sigmaFinite G hD hQ hR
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


section PolarAvoidance

-- The finite-observation argument of PolarHitting on the continuous-path carrier.
private abbrev qPast (t : ℚ≥0) : MeasurableSpace (Path X) := past (t : ℝ≥0)
private abbrev PosTime := {q : ℚ≥0 // 0 < q}
private abbrev ratTimeC (q : PosTime) : ℝ≥0 := q.val

omit [SecondCountableTopology X] [MetrizableSpace X] in
private theorem qPast_le (t : ℚ≥0) : qPast (X := X) t ≤ (inferInstance : MeasurableSpace (Path X)) :=
  iSup_le fun q => (measurable_ev q.val).comap_le

omit [BorelSpace X] [SecondCountableTopology X] [MetrizableSpace X] in
private theorem eval_qPast {t q : ℚ≥0} (hq : q ≤ t) :
    @Measurable _ _ (qPast t) _ (ev (X := X) (q : ℝ≥0)) :=
  Measurable.of_comap_le (le_iSup
    (fun r : Iic (t : ℝ≥0) => MeasurableSpace.comap (ev (X := X) r.val) inferInstance)
    ⟨(q : ℝ≥0), mem_Iic.mpr (NNRat.cast_le.mpr hq)⟩)

private abbrev RestartLaw (P : Kernel X (Path X)) (x : X) :=
  ∀ (t : ℝ≥0) (A : Set (Path X)), MeasurableSet[past t] A →
    ∀ B : Set (Path X), MeasurableSet B →
      P x (A ∩ shift t ⁻¹' B) = ∫⁻ w in A, P (ev t w) B ∂P x

omit [SecondCountableTopology X] [MetrizableSpace X] in
private theorem markov_lintegral {P : Kernel X (Path X)} {x : X} (hMark : RestartLaw P x)
    (t s : ℚ≥0) {H : Set (Path X)} (hH : MeasurableSet[qPast t] H)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in H, f (w (t + s : ℚ≥0)) ∂P x) =
      ∫⁻ w in H, ∫⁻ y, f y ∂pt P (s : ℝ≥0) (w t) ∂P x := by
  let M := (P x).restrict H
  let κ (w : Path X) := pt P (s : ℝ≥0) (w t)
  have hκ : Measurable κ := (pt P (s : ℝ≥0)).measurable.comp (measurable_ev (t : ℝ≥0))
  have heval : Measurable (fun w : Path X => w (t + s : ℚ≥0)) := measurable_ev _
  have hm : M.map (fun w : Path X => w (t + s : ℚ≥0)) = M.bind κ := by
    ext A hA
    rw [Measure.map_apply heval hA, Measure.bind_apply hA hκ.aemeasurable,
      Measure.restrict_apply (heval hA), inter_comm]
    have h := hMark (t : ℝ≥0) H hH (ev (s : ℝ≥0) ⁻¹' A) (measurable_ev _ hA)
    simpa only [M, κ, pt_apply, Measure.map_apply (measurable_ev _) hA, NNRat.cast_add,
      ev, shift, ContinuousMap.coe_mk, ← preimage_comp, Function.comp_def] using h
  change (∫⁻ w, f (w (t + s : ℚ≥0)) ∂M) = ∫⁻ w, ∫⁻ y, f y ∂κ w ∂M
  rw [← lintegral_map hf heval, hm, Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]

private def gridHit (A : Set X) (s : Finset ℚ≥0) : Set (Path X) :=
  ⋃ q ∈ (s : Set ℚ≥0), (fun w : Path X => w q) ⁻¹' A

omit [BorelSpace X] [SecondCountableTopology X] [MetrizableSpace X] in
private theorem gridHit_past {A : Set X} (hA : MeasurableSet A) (s : Finset ℚ≥0) :
    @MeasurableSet _ (qPast (s.sup id)) (gridHit A s) := by
  unfold gridHit
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    (eval_qPast (Finset.le_sup (f := id) hq)) hA

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MetrizableSpace X] in
private theorem gridHit_insert {A : Set X} (t : ℚ≥0) (s : Finset ℚ≥0) :
    gridHit A (insert t s) = gridHit A s ∪ (fun w : Path X => w t) ⁻¹' A := by
  ext w
  simp only [gridHit, Finset.coe_insert, mem_iUnion, mem_preimage, mem_insert_iff, mem_union]
  constructor
  · rintro ⟨q, rfl | hq, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨q, hq, h⟩
  · rintro (⟨q, hq, hw⟩ | hw)
    · exact ⟨q, Or.inr hq, hw⟩
    · exact ⟨t, Or.inl rfl, hw⟩

/-- A visit at some nonnegative rational observation time at or before the horizon. -/
private def visitBy (A : Set X) (T : ℝ≥0) : Set (Path X) :=
  ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, (fun w : Path X => w q.val) ⁻¹' A

private def discount (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t : ℝ)))

private def discounted (e : X → ℝ) (q : ℚ≥0) (w : Path X) : ℝ≥0∞ :=
  discount (q : ℝ≥0) * ENNReal.ofReal (e (w q))

omit [SecondCountableTopology X] [MetrizableSpace X] in
private theorem lintegral_discounted_le {P : Kernel X (Path X)} [IsMarkovKernel P]
    {x : X} (hMark : RestartLaw P x) {Y : Set X}
    (hstay : ∀ᵐ w ∂P x, ∀ (q : ℚ≥0), w q ∈ Y) {e : X → ℝ}
    (he : Measurable e) (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (hex : ∀ y ∈ Y, ∀ q : PosTime,
      Real.exp (-(q.val : ℝ)) * ClosedForm.act (pt P (ratTimeC q)) e y ≤ e y)
    {s t : ℚ≥0} (hst : s ≤ t) {H : Set (Path X)} (hH : @MeasurableSet _ (qPast s) H) :
    ∫⁻ w in H, discounted e t w ∂P x ≤ ∫⁻ w in H, discounted e s w ∂P x := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  let d := t - s
  have hsd : s + d = t := add_tsub_cancel_of_le hst
  let q : PosTime := ⟨d, tsub_pos_of_lt hlt⟩
  have hq : (d : ℝ≥0) = ratTimeC q := rfl
  have hd : discount (t : ℝ≥0) = discount (s : ℝ≥0) * discount (d : ℝ≥0) := by
    rw [← hsd]
    simp only [discount, NNRat.cast_add, NNReal.coe_add, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hm (r : ℚ≥0) : Measurable (fun w : Path X => ENNReal.ofReal (e (w r))) :=
    he.ennreal_ofReal.comp (measurable_ev (r : ℝ≥0))
  unfold discounted
  rw [lintegral_const_mul _ (hm t), ← hsd, markov_lintegral hMark s d hH he.ennreal_ofReal,
    hsd, lintegral_const_mul _ (hm s), hd, mul_assoc]
  gcongr
  have hfin : discount (d : ℝ≥0) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono_ae
  filter_upwards [hstay.filter_mono ae_restrict_le] with w hw
  let _ : IsMarkovKernel (pt P (d : ℝ≥0)) := Kernel.IsMarkovKernel.map _ (measurable_ev _)
  have hi : Integrable e (pt P (d : ℝ≥0) (w s)) :=
    Integrable.of_bound he.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hb y).1), discount,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hq]
  change Real.exp (-(q.val : ℝ)) * ClosedForm.act (pt P (ratTimeC q)) e (w s) ≤ e (w s)
  exact hex (w s) (hw s) q

omit [SecondCountableTopology X] [MetrizableSpace X] in
private theorem gridHit_bound {P : Kernel X (Path X)} [IsMarkovKernel P]
    {x : X} (hMark : RestartLaw P x) (hinitial : ∀ᵐ w ∂P x, ev 0 w = x)
    {Y A : Set X}
    (hstay : ∀ᵐ w ∂P x, ∀ (q : ℚ≥0), w q ∈ Y) (hA : MeasurableSet A) {e : X → ℝ}
    (he : Measurable e) (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (heq : ∀ y ∈ Y, y ∈ A → e y = 1)
    (hex : ∀ y ∈ Y, ∀ q : PosTime,
      Real.exp (-(q.val : ℝ)) * ClosedForm.act (pt P (ratTimeC q)) e y ≤ e y)
    (T : ℝ≥0) (s : Finset ℚ≥0) (hs : ∀ q ∈ s, (q : ℝ≥0) ≤ T) :
    discount T * P x (gridHit A s) ≤ ENNReal.ofReal (e x) := by
  classical
  have hgrid (l : Finset ℚ≥0) (hl : ∀ q ∈ l, (q : ℝ≥0) ≤ T) :
      discount T * P x (gridHit A l) +
        ∫⁻ w in (gridHit A l)ᶜ, discounted e (l.sup id) w ∂P x ≤ ENNReal.ofReal (e x) := by
    induction l using Finset.induction_on_max with
    | empty =>
      have h0 : gridHit A ∅ = ∅ := by simp [gridHit]
      rw [h0, measure_empty, mul_zero, zero_add, compl_empty, Measure.restrict_univ]
      change ∫⁻ w, discounted e 0 w ∂P x ≤ _
      have hinit : (fun w => discounted e 0 w) =ᵐ[P x] fun _ => ENNReal.ofReal (e x) :=
        hinitial.mono fun w hw => by
          simp [discounted, discount, ev] at hw ⊢
          rw [hw]
      rw [lintegral_congr_ae hinit, lintegral_const, measure_univ, mul_one]
    | insert t l hmax ih =>
      have hle : l.sup id ≤ t := Finset.sup_le fun q hq => (hmax q hq).le
      have hT := hl t (Finset.mem_insert_self _ _)
      have hLt (q : ℚ≥0) (hq : q ∈ l) := hl q (Finset.mem_insert_of_mem hq)
      let H := gridHit A l
      let W := (fun w : Path X => w t) ⁻¹' A
      let B := W \ H
      let C := (H ∪ W)ᶜ
      have hHp : @MeasurableSet _ (qPast (l.sup id)) H := gridHit_past hA l
      have hH : MeasurableSet H := (qPast_le _) H hHp
      have hW : MeasurableSet W := (measurable_ev (t : ℝ≥0)) hA
      have hB : MeasurableSet B := hW.diff hH
      have hC : MeasurableSet C := (hH.union hW).compl
      have hHB : Disjoint H B := by
        apply Set.disjoint_left.mpr
        exact fun _ ha hb' => hb'.2 ha
      have hBC : Disjoint B C := by
        apply Set.disjoint_left.mpr
        exact fun _ hb' hc => hc (Or.inr hb'.1)
      have hsplit : H ∪ B = H ∪ W := by
        ext w
        change (w ∈ H ∨ w ∈ W ∧ w ∉ H) ↔ w ∈ H ∨ w ∈ W
        tauto
      have hsurv : B ∪ C = Hᶜ := by
        ext w
        change (w ∈ W ∧ w ∉ H ∨ ¬ (w ∈ H ∨ w ∈ W)) ↔ w ∉ H
        tauto
      have hstep := lintegral_discounted_le hMark hstay he hb hex hle hHp.compl
      have hcharge : discount T * P x B ≤ ∫⁻ w in B, discounted e t w ∂P x := by
        rw [← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB, hstay.filter_mono ae_restrict_le] with w hw hy
        have h1 := heq (w t) (hy t) hw.1
        rw [discounted, h1, ENNReal.ofReal_one, mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (neg_le_neg (NNReal.coe_le_coe.mpr hT)))
      rw [gridHit_insert, Finset.sup_insert, id, sup_eq_left.mpr hle]
      change discount T * P x (H ∪ W) + ∫⁻ w in C, discounted e t w ∂P x ≤ _
      calc
        _ = discount T * P x H +
            (discount T * P x B + ∫⁻ w in C, discounted e t w ∂P x) := by
          rw [← hsplit, measure_union hHB hB, mul_add, add_assoc]
        _ ≤ discount T * P x H +
            ((∫⁻ w in B, discounted e t w ∂P x) + ∫⁻ w in C, discounted e t w ∂P x) :=
          add_le_add_right (add_le_add_left hcharge _) _
        _ = discount T * P x H + ∫⁻ w in Hᶜ, discounted e t w ∂P x := by
          rw [← lintegral_union hC hBC, hsurv]
        _ ≤ discount T * P x H + ∫⁻ w in Hᶜ, discounted e (l.sup id) w ∂P x :=
          add_le_add_right hstep _
        _ ≤ _ := ih hLt
  exact le_self_add.trans (hgrid s hs)

omit [SecondCountableTopology X] [MetrizableSpace X] in
/-- Finite-horizon hitting estimate with exact discount factor for a bounded
equilibrium representative on a rationally invariant set of starts. -/
private theorem measure_visitBy_le {P : Kernel X (Path X)} [IsMarkovKernel P]
    {x : X} (hMark : RestartLaw P x) {Y A : Set X}
    (hinitial : ∀ᵐ w ∂P x, ev 0 w = x)
    (hstay : ∀ᵐ w ∂P x, ∀ (q : ℚ≥0), w q ∈ Y)
    (hA : MeasurableSet A) {e : X → ℝ} (he : Measurable e)
    (hb : ∀ y, e y ∈ Icc (0 : ℝ) 1)
    (heq : ∀ y ∈ Y, y ∈ A → e y = 1)
    (hex : ∀ y ∈ Y, ∀ q : PosTime,
      Real.exp (-(q.val : ℝ)) * ClosedForm.act (pt P (ratTimeC q)) e y ≤ e y)
    (T : ℝ≥0) :
    P x (visitBy A T) ≤ ENNReal.ofReal (Real.exp (T : ℝ) * e x) := by
  classical
  let E (s : Finset ℚ≥0) := gridHit A (s.filter fun q => (q : ℝ≥0) ≤ T)
  have hbound (s : Finset ℚ≥0) :
      discount T * P x (E s) ≤ ENNReal.ofReal (e x) :=
    gridHit_bound hMark hinitial hstay hA he hb heq hex T _ fun _ hq => (Finset.mem_filter.mp hq).2
  have hmono : Monotone E := by
    intro s t hst w hw
    obtain ⟨q, hq⟩ := mem_iUnion.mp hw
    obtain ⟨hs, hwq⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨Finset.filter_subset_filter _ hst hs, hwq⟩⟩
  have hdir : Directed (· ⊆ ·) E := fun s t =>
    ⟨s ∪ t, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have ht : visitBy A T = ⋃ s, E s := by
    ext w
    constructor
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨{q.val}, mem_iUnion.mpr
        ⟨q.val, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, q.2⟩, hq⟩⟩⟩
    · intro hw
      obtain ⟨s, hs⟩ := mem_iUnion.mp hw
      obtain ⟨q, hq'⟩ := mem_iUnion.mp hs
      obtain ⟨hq, hqw⟩ := mem_iUnion.mp hq'
      exact mem_iUnion.mpr ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, hqw⟩
  rw [ht, hdir.measure_iUnion]
  apply iSup_le
  intro s
  have hd : ENNReal.ofReal (Real.exp (T : ℝ)) * discount T = 1 := by
    rw [discount, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ← one_mul (P x (E s)), ← hd, mul_assoc]
  gcongr
  exact hbound s


omit [SigmaFinite m] [SecondCountableTopology X] [MetrizableSpace X] in
private theorem equilibrium_qrep
    (hD : G.IsDirichlet) (hd : Dense {u : D | ∃ f : C(X, ℝ), G.incl u =ᵐ[m] f})
    {A : Set X} (hA : IsOpen A) (hfin : G.cap A < ∞) :
    ∃ (u : D) (e : X → ℝ), G.IsEquilibriumPotential A u ∧ G.IsQRep (G.incl u) e ∧
      (∀ x, e x ∈ Icc (0 : ℝ) 1) ∧ G.cap {x | x ∈ A ∧ e x ≠ 1} = 0 := by
  obtain ⟨u, hu, _⟩ := G.existsUnique_equilibriumPotential hA hfin
  obtain ⟨g, hg⟩ := G.exists_qrep hD hd u
  let clip (r : ℝ) := max 0 (min 1 r)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hb : ∀ᵐ x ∂m, G.incl u x ∈ Icc (0 : ℝ) 1 := hu.unitBox G hD
  have hrep : G.IsQRep (G.incl u) (clip ∘ g) := by
    refine ⟨hclip.measurable.comp hg.1,
      ClosedForm.QuasiContinuous.comp_continuous G hg.2.1 hclip, ?_⟩
    filter_upwards [hg.2.2, hb] with x hx hbox
    change G.incl u x = max 0 (min 1 (g x))
    rw [← hx, min_eq_right hbox.2, max_eq_right hbox.1]
  have hbox (x : X) : (clip ∘ g) x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  exact ⟨u, clip ∘ g, hu, hrep, hbox, hu.qe_eq_one_on G hD hrep hbox⟩

omit [BorelSpace X] [SigmaFinite m] [SecondCountableTopology X] [MetrizableSpace X] in
private theorem equilibrium_excessive_qe {P : Kernel X (Path X)} {A : Set X} {u : D}
    (hD : G.IsDirichlet) (hu : G.IsEquilibriumPotential A u)
    (hPr : ∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (pt P t))
    {e : X → ℝ} (he : G.IsQRep (G.incl u) e) (hb : ∀ x, e x ∈ Icc (0 : ℝ) 1) (q : PosTime) :
    G.cap {x | e x < Real.exp (-(q.val : ℝ)) * ClosedForm.act (pt P (ratTimeC q)) e x} = 0 := by
  have hm : MemLp e 2 m := (Lp.memLp (G.incl u)).ae_eq he.2.2
  have hto : hm.toLp e = G.incl u := Lp.ext (hm.coeFn_toLp.trans he.2.2.symm)
  have habs : ∃ C : ℝ, ∀ x, |e x| ≤ C := ⟨1, fun x => by
    rw [abs_of_nonneg (hb x).1]
    exact (hb x).2⟩
  have hp := hPr (ratTimeC q) (NNRat.cast_pos.mpr q.property) e he.1 habs hm
  rw [hto] at hp
  let c := Real.exp (-(q.val : ℝ))
  have hc : G.QuasiContinuous (fun x => c * ClosedForm.act (pt P (ratTimeC q)) e x) :=
    ClosedForm.QuasiContinuous.smul G hp.2.1 c
  apply ClosedForm.QuasiContinuous.le_qe G hD hc he.2.1
  have hle : c • G.semigroup (ratTimeC q) (G.incl u) ≤ G.incl u := hu.semigroup_le G hD (ratTimeC q)
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_smul c (G.semigroup (ratTimeC q) (G.incl u)),
    hp.2.2, he.2.2] with x h hx hpx hex
  rwa [hx, Pi.smul_apply, smul_eq_mul, hpx, hex] at h

omit [SigmaFinite m] [SecondCountableTopology X] [MetrizableSpace X] in
/-- An open cover of small capacity gives a measurable null envelope for visits to a polar set. -/
private theorem refineAvoid (hD : G.IsDirichlet)
    (hd : Dense {u : D | ∃ f : C(X, ℝ), G.incl u =ᵐ[m] f})
    {P : Kernel X (Path X)} [IsMarkovKernel P] {Y B : Set X} (hY : good G P Y)
    (hPr : ∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (pt P t))
    (hMark : ∀ x ∈ Y, RestartLaw P x) (hB : G.cap B = 0) :
    ∃ S : Set X, MeasurableSet S ∧ G.cap Sᶜ = 0 ∧ S ⊆ Y \ B ∧
      ∀ x ∈ S, ∀ᵐ w ∂P x, ∀ t : ℝ≥0, w t ∉ B := by
  classical
  let r (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hO (n : ℕ) : ∃ A : {A : Set X // IsOpen A ∧ B ⊆ A}, G.capOpen A < r n := by
    apply iInf_lt_iff.mp
    change G.cap B < r n
    rw [hB]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose A hA using hO
  let O (n : ℕ) := (A n).val
  have hopen (n : ℕ) : IsOpen (O n) := (A n).property.1
  have hsmall (n : ℕ) : G.cap (O n) < r n := by
    rw [G.cap_eq_capOpen (hopen n)]
    exact hA n
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcap : Tendsto (fun n => G.cap (O n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le)
      (fun n => (hsmall n).le)
  choose u e hu he hb h1 using fun n =>
    equilibrium_qrep G hD hd (hopen n) ((hsmall n).trans_le le_top)
  have hnorm (n : ℕ) : ‖u n‖ = Real.sqrt ((G.cap (O n)).toReal) := by
    rw [(hu n).minimizes, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    have hr' : Tendsto (fun n => (G.cap (O n)).toReal) atTop (𝓝 (0 : ℝ)) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hcap
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr'
  have hz : G.incl (0 : D) =ᵐ[m] (fun _ : X => (0 : ℝ)) := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨φ, _, hφ⟩ := G.exists_qe_tendsto_subseq hD hu0 (fun n => (he n).2.1)
    (ClosedForm.QuasiContinuous.const G 0) (fun n => (he n).2.2) hz
  let B₁ := ⋃ n, {x | x ∈ O n ∧ e n x ≠ 1}
  let B₂ := ⋃ p : ℕ × PosTime,
    {x | e p.1 x < Real.exp (-(p.2.val : ℝ)) * ClosedForm.act (pt P (ratTimeC p.2)) (e p.1) x}
  let B₃ := {x | ¬ Tendsto (fun n => e (φ n) x) atTop (𝓝 0)}
  let seed := (Yᶜ ∪ B) ∪ (B₁ ∪ (B₂ ∪ B₃))
  have hB₁ : G.cap B₁ = 0 := measure_iUnion_null (μ := G.capacityOuterMeasure hD) h1
  have hB₂ : G.cap B₂ = 0 :=
    measure_iUnion_null (μ := G.capacityOuterMeasure hD) fun p =>
      equilibrium_excessive_qe G hD (hu p.1) hPr (he p.1) (hb p.1) p.2
  have hseed : G.cap seed = 0 := by
    change (G.capacityOuterMeasure hD) seed = 0
    exact measure_union_null (measure_union_null hY.2.1 hB)
      (measure_union_null hB₁ (measure_union_null hB₂ hφ))
  let _ (q : PosTime) : IsMarkovKernel (pt P (ratTimeC q)) :=
    Kernel.IsMarkovKernel.map _ (measurable_ev _)
  obtain ⟨N, hNm, hNcap, hsub, hInv⟩ := G.invariant_polar_hull_of_rep hD
    (fun q : PosTime => pt P (ratTimeC q)) (fun q => G.semigroup (ratTimeC q))
    (fun q => hPr _ (NNRat.cast_pos.mpr q.property)) hseed
  have hSY : Nᶜ ⊆ Y \ B := by
    intro x hx
    exact ⟨not_not.mp fun h => hx (hsub (Or.inl (Or.inl h))),
      fun h => hx (hsub (Or.inl (Or.inr h)))⟩
  refine ⟨Nᶜ, hNm.compl, by simpa only [compl_compl] using hNcap, hSY, fun x hx => ?_⟩
  have hinitial := (hY.2.2 x (hSY hx).1).mono fun _ hw => hw.1
  have hstay : ∀ᵐ w ∂P x, ∀ q : ℚ≥0, w q ∈ Nᶜ := by
    apply ae_all_iff.mpr
    intro q
    rcases eq_or_lt_of_le (zero_le : (0 : ℚ≥0) ≤ q) with rfl | hq
    · exact hinitial.mono fun w hw => by
        have heq : w ((0 : ℚ≥0) : ℝ≥0) = x := by simpa [ev] using hw
        rw [heq]
        exact hx
    · have hz := hInv x hx ⟨q, hq⟩
      change pt P (q : ℝ≥0) x N = 0 at hz
      rw [pt_apply, Measure.map_apply (measurable_ev _) hNm] at hz
      exact compl_mem_ae_iff.mpr hz
  have hh (n : ℕ) (T : ℝ≥0) :
      P x (visitBy (O n) T) ≤ ENNReal.ofReal (Real.exp (T : ℝ) * e n x) := by
    refine measure_visitBy_le (hMark x (hSY hx).1) hinitial hstay
      (hopen n).measurableSet (he n).1 (hb n) ?_ ?_ T
    · intro y hy hyO
      by_contra hbad
      exact hy (hsub (Or.inr (Or.inl (mem_iUnion.mpr ⟨n, hyO, hbad⟩))))
    · intro y hy q
      by_contra! hbad
      exact hy (hsub (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨(n,q), hbad⟩)))))
  have hfinite (T : ℝ≥0) : P x (⋂ k, visitBy (O k) T) = 0 := by
    have hxe : Tendsto (fun n => e (φ n) x) atTop (𝓝 0) :=
      not_not.mp fun hbad => hx (hsub (Or.inr (Or.inr (Or.inr hbad))))
    have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (T : ℝ) * e (φ n) x))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp (hxe.const_mul (Real.exp (T : ℝ)))
    exact le_antisymm (ge_of_tendsto' hlim fun n =>
      (measure_mono (iInter_subset _ (φ n))).trans (hh (φ n) T)) zero_le
  let bad := ⋃ n : ℕ, ⋂ k, visitBy (O k) (n : ℝ≥0)
  have hnull : P x bad = 0 := measure_iUnion_null fun n => hfinite (n : ℝ≥0)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw t ht
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hrat : Tendsto (fun q : ℚ≥0 => (q : ℝ≥0)) (RationalUpcrossings.right t) (𝓝 t) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have := RationalUpcrossings.right_neBot t
  apply hw (mem_iUnion.mpr ⟨n, mem_iInter.mpr fun k => ?_⟩)
  have hhit := (w.continuous.continuousAt.tendsto.comp hrat)
    ((hopen k).mem_nhds ((A k).property.2 ht))
  have htime : ∀ᶠ q : ℚ≥0 in RationalUpcrossings.right t, (q : ℝ≥0) < (n : ℝ≥0) :=
    hrat (Iio_mem_nhds hn)
  obtain ⟨q, hq, hqk⟩ := (htime.and hhit).exists
  exact mem_iUnion.mpr ⟨⟨q, hq.le⟩, hqk⟩

omit [SigmaFinite m] [SecondCountableTopology X] [MetrizableSpace X] in
/-- Every competitor can refine a co-polar restriction to a set it stays in at all real times.
The domain density supplies Borel equilibrium representatives for the polar-cover argument. -/
theorem canRefineGood_of_competitor (hD : G.IsDirichlet)
    (hd : Dense {u : D | ∃ f : C(X, ℝ), G.incl u =ᵐ[m] f})
    {P : Kernel X (Path X)} (hP : competitor G P) : CanRefineGood G P := by
  classical
  obtain ⟨hPK, Y, hY, hPr, hMark⟩ := hP
  let _ := hPK
  intro B hBm hBc
  let Good := {S : Set X // MeasurableSet S ∧ G.cap Sᶜ = 0}
  have step (S : Good) : ∃ T : Good, T.val ⊆ S.val ∩ Y ∧
      ∀ x ∈ T.val, ∀ᵐ w ∂P x, ∀ t : ℝ≥0, w t ∈ S.val := by
    obtain ⟨T, hTm, hTc, hTY, havoid⟩ := refineAvoid G hD hd hY hPr hMark S.property.2
    refine ⟨⟨T,hTm,hTc⟩, fun x hx => ⟨not_not.mp (hTY hx).2, (hTY hx).1⟩, ?_⟩
    exact fun x hx => (havoid x hx).mono fun w hw t => not_not.mp (hw t)
  choose next hnext using step
  let chain : ℕ → Good := Nat.rec ⟨B,hBm,hBc⟩ (fun _ S => next S)
  let S := ⋂ n, (chain n).val
  refine ⟨S, iInter_subset _ 0, MeasurableSet.iInter (fun n => (chain n).property.1), ?_, ?_⟩
  · change (G.capacityOuterMeasure hD) (⋂ n, (chain n).val)ᶜ = 0
    rw [compl_iInter]
    exact measure_iUnion_null fun n => (chain n).property.2
  · intro x hx
    have hxY : x ∈ Y := ((hnext (chain 0)).1 (mem_iInter.mp hx 1)).2
    have hstay (n : ℕ) : ∀ᵐ w ∂P x, ∀ t : ℝ≥0, w t ∈ (chain n).val :=
      (hnext (chain n)).2 x (mem_iInter.mp hx (n+1))
    filter_upwards [hY.2.2 x hxY, ae_all_iff.mpr hstay] with w hw ha
    exact ⟨hw.1, fun t => mem_iInter.mpr fun n => ha n t⟩

end PolarAvoidance

end Ginibre.Dirichlet.DiffusionUniqueness

namespace Ginibre.Dyn.MarkedUniqueness

open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.TaggedCore (Lab Γ)
open Ginibre.Dyn.TaggedForm (markedForm)
open Ginibre.Dirichlet.DiffusionUniqueness

/-- Bounded tag disks exhaust the laboratory Campbell measure. -/
instance gammaSigmaFinite : SigmaFinite Γ where
  out' := ⟨{
    set := fun n => Metric.ball (0 : ℂ) ((n : ℝ) + 1) ×ˢ (univ : Set Conf)
    set_mem := fun _ => trivial
    finite := fun n => by
      let _ := MarkedWindowBounds.gamma_tag_window_finite
        (A := Metric.ball (0 : ℂ) ((n : ℝ) + 1)) Metric.isOpen_ball.measurableSet
        Metric.isBounded_ball
      simpa only [Measure.restrict_apply_univ] using
        (measure_lt_top (Γ.restrict (Metric.ball (0 : ℂ) ((n : ℝ) + 1) ×ˢ (univ : Set Conf))) univ)
    spanning := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨n, hn⟩ := exists_nat_gt (dist q.1 0)
      exact mem_iUnion.mpr ⟨n, (show dist q.1 0 < (n : ℝ) + 1 by linarith), mem_univ _⟩
  }⟩

abbrev MarkPath := Path Lab

/-- The R1 uniqueness contract for the one-mark Campbell diffusion. -/
def MarkedUnique (Q : Kernel Lab MarkPath) : Prop :=
  competitor markedForm Q ∧
  ∀ Q' : Kernel Lab MarkPath, competitor markedForm Q' →
    ∃ Y, good markedForm Q Y ∧ good markedForm Q' Y ∧ ∀ q ∈ Y, Q q = Q' q


/-- Each marked competitor admits a common all-time localization inside any Borel co-polar set. -/
theorem marked_canRefineGood {Q : Kernel Lab MarkPath} (hQ : competitor markedForm Q) :
    CanRefineGood markedForm Q := by
  apply canRefineGood_of_competitor markedForm TaggedFormCalculus.markedForm_isDirichlet _ hQ
  apply TaggedForm.denseRange_coreEmbed.mono
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨f.1, TaggedQR.continuous_of_mem_LabTensor f.2.1⟩, ?_⟩
  rw [TaggedForm.markedForm_incl_coreEmbed]
  exact MemLp.coeFn_toLp f.2.2.1

/-- The marked form has unique continuous-path laws among its competitors. -/
theorem markedUnique {Q : Kernel Lab MarkPath} (hQ : competitor markedForm Q) :
    MarkedUnique Q :=
  ⟨hQ, fun _ hQ' => exists_common_good_sigmaFinite markedForm
    TaggedFormCalculus.markedForm_isDirichlet hQ (marked_canRefineGood hQ) hQ hQ'⟩

/-- Any two marked competitors agree on one invariant Borel co-polar set. -/
theorem exists_common_good_marked {P Q : Kernel Lab MarkPath}
    (hP : competitor markedForm P) (hQ : competitor markedForm Q) :
    ∃ Y, good markedForm P Y ∧ good markedForm Q Y ∧ ∀ q ∈ Y, P q = Q q :=
  (markedUnique hP).2 Q hQ

end Ginibre.Dyn.MarkedUniqueness
