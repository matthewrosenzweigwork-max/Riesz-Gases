import Ginibre.Dirichlet.RationalPathLaw
import Ginibre.Dirichlet.KernelRegularity

/-! The rational skeleton contract, with increment cylinders and the natural past. -/

noncomputable section

namespace Ginibre.Dirichlet.RationalSkeleton

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Z : Type*} [MeasurableSpace Z]

abbrev Raw (Z : Type*) := ℚ≥0 → Z

/-- Each increment advances the time before applying its test set. -/
def rectangle (b : ℚ≥0) : List (ℚ≥0 × Set Z) → Set (Raw Z)
  | [] => univ
  | (d, A) :: ds => {w | w (b+d) ∈ A} ∩ rectangle (b+d) ds

def chain (p : ℚ≥0 → Kernel Z Z) : List (ℚ≥0 × Set Z) → Z → ℝ≥0∞
  | [], _ => 1
  | (d, A) :: ds, x => ∫⁻ z in A, chain p ds z ∂p d x

private theorem measurable_chain (p : ℚ≥0 → Kernel Z Z) (ds : List (ℚ≥0 × Set Z))
    (hm : ∀ a ∈ ds, MeasurableSet a.2) : Measurable (chain p ds) := by
  induction ds with
  | nil => exact measurable_const
  | cons a ds ih =>
    rw [show chain p (a :: ds) = (fun x =>
      ∫⁻ z in a.2, chain p ds z ∂p a.1 x) from rfl]
    simp only [← lintegral_indicator (hm a (by simp))]
    exact ((ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))).indicator
      (hm a (by simp))).lintegral_kernel

/-- A zero increment after the first time imposes a second test at that same
coordinate. Keep its intersection in the first test. -/
private def prepend (a : ℚ≥0 × Set Z) :
    List (ℚ≥0 × Set Z) → List (ℚ≥0 × Set Z)
  | [] => [a]
  | (d, A) :: ds => if d = 0 then (a.1, a.2 ∩ A) :: ds else a :: (d, A) :: ds

private def mergeZero : List (ℚ≥0 × Set Z) → List (ℚ≥0 × Set Z)
  | [] => []
  | a :: ds => prepend a (mergeZero ds)

omit [MeasurableSpace Z] in
private theorem rectangle_prepend (a : ℚ≥0 × Set Z) (ds : List (ℚ≥0 × Set Z))
    (b : ℚ≥0) : rectangle b (prepend a ds) = rectangle b (a :: ds) := by
  rcases a with ⟨d,A⟩
  rcases ds with _ | ⟨⟨e,B⟩, ds⟩
  · rfl
  by_cases he : e = 0
  · subst e
    ext w
    simp [prepend, rectangle, and_assoc]
  · simp [prepend, he]

private theorem chain_prepend (p : ℚ≥0 → Kernel Z Z) (hzero : p 0 = Kernel.id)
    (a : ℚ≥0 × Set Z) (ds : List (ℚ≥0 × Set Z))
    (hm : ∀ b ∈ a :: ds, MeasurableSet b.2) (x : Z) :
    chain p (prepend a ds) x = chain p (a :: ds) x := by
  rcases a with ⟨d,A⟩
  rcases ds with _ | ⟨⟨e,B⟩, ds⟩
  · rfl
  by_cases he : e = 0
  · subst e
    have hB : MeasurableSet B := hm (0,B) (by simp)
    have hF : Measurable (chain p ds) :=
      measurable_chain p ds (fun b hb => hm b (by simp [hb]))
    have hp : prepend (d,A) ((0,B) :: ds) = (d,A ∩ B) :: ds := by simp [prepend]
    rw [hp]
    simp only [chain, hzero, Kernel.id_apply]
    simp_rw [← lintegral_indicator hB, lintegral_dirac' _ (hF.indicator hB)]
    rw [lintegral_indicator hB, Measure.restrict_restrict hB, inter_comm B A]
  · simp [prepend, he]

private theorem mergeZero_measurable (ds : List (ℚ≥0 × Set Z))
    (hm : ∀ a ∈ ds, MeasurableSet a.2) : ∀ a ∈ mergeZero ds, MeasurableSet a.2 := by
  induction ds with
  | nil => simp [mergeZero]
  | cons a ds ih =>
    have ha := hm a (by simp)
    have hb := ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))
    simp only [mergeZero]
    cases he : mergeZero ds with
    | nil =>
      intro c hc
      have h : c = a := List.mem_singleton.mp hc
      exact h ▸ ha
    | cons b bs =>
      rw [he] at hb
      have hbm : MeasurableSet b.2 := hb b (by simp)
      intro c hc
      by_cases hz : b.1 = 0
      · simp only [prepend, hz, ite_true, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha.inter hbm
        · exact hb c (List.mem_cons_of_mem _ hc)
      · simp only [prepend, hz, ite_false, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact ha
        · exact hbm
        · exact hb c (List.mem_cons_of_mem _ hc)

omit [MeasurableSpace Z] in
private theorem mergeZero_pos (ds : List (ℚ≥0 × Set Z)) :
    ∀ a ∈ (mergeZero ds).tail, 0 < a.1 := by
  induction ds with
  | nil => simp [mergeZero]
  | cons a ds ih =>
    simp only [mergeZero]
    cases he : mergeZero ds with
    | nil => simp [prepend]
    | cons b bs =>
      rw [he] at ih
      by_cases hz : b.1 = 0
      · simpa [prepend, hz] using ih
      · intro c hc
        simp only [prepend, hz, ite_false, List.tail_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact pos_of_ne_zero hz
        · exact ih c hc

omit [MeasurableSpace Z] in
private theorem rectangle_mergeZero (ds : List (ℚ≥0 × Set Z)) (b : ℚ≥0) :
    rectangle b (mergeZero ds) = rectangle b ds := by
  induction ds generalizing b with
  | nil => rfl
  | cons a ds ih =>
    obtain ⟨d,A⟩ := a
    rw [mergeZero, rectangle_prepend]
    simp only [rectangle, ih]

private theorem chain_mergeZero (p : ℚ≥0 → Kernel Z Z) (hzero : p 0 = Kernel.id)
    (ds : List (ℚ≥0 × Set Z)) (hm : ∀ a ∈ ds, MeasurableSet a.2) (x : Z) :
    chain p (mergeZero ds) x = chain p ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons a ds ih =>
    have htail (b) (hb : b ∈ ds) := hm b (List.mem_cons_of_mem _ hb)
    have hmerged (b) (hb : b ∈ a :: mergeZero ds) : MeasurableSet b.2 :=
      (List.mem_cons.mp hb).elim (fun he => he ▸ hm a (by simp))
        (mergeZero_measurable ds htail b)
    obtain ⟨d,A⟩ := a
    rw [mergeZero, chain_prepend p hzero _ _ hmerged]
    simp only [chain]
    exact lintegral_congr fun z => ih htail z

private def times (b : ℚ≥0) : List (ℚ≥0 × Set Z) → List ℚ≥0
  | [] => []
  | (d, _) :: ds => (b+d) :: times (b+d) ds

omit [MeasurableSpace Z] in
private theorem le_of_mem_times (b : ℚ≥0) (ds : List (ℚ≥0 × Set Z)) :
    ∀ t ∈ times b ds, b ≤ t := by
  induction ds generalizing b with
  | nil => simp [times]
  | cons a ds ih =>
    obtain ⟨d,A⟩ := a
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_add_right le_rfl
    · exact (le_add_right le_rfl).trans (ih _ t ht)

omit [MeasurableSpace Z] in
private theorem lt_of_mem_times_cons (b : ℚ≥0) (d : ℚ≥0) (A : Set Z)
    (ds : List (ℚ≥0 × Set Z)) (hd : 0 < d) :
    ∀ t ∈ times b ((d,A) :: ds), b < t := by
  intro t ht
  have hb : b < b+d := lt_add_of_pos_right _ hd
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hb
  · exact hb.trans_le (le_of_mem_times _ _ _ ht)

omit [MeasurableSpace Z] in
private theorem times_pairwise (b : ℚ≥0) (ds : List (ℚ≥0 × Set Z))
    (hpos : ∀ a ∈ ds.tail, 0 < a.1) : (times b ds).Pairwise (· < ·) := by
  induction ds generalizing b with
  | nil => simp [times]
  | cons a ds ih =>
    obtain ⟨d,A⟩ := a
    have hd : ∀ a ∈ ds, 0 < a.1 := hpos
    refine List.pairwise_cons.mpr ⟨?_, ih _ (fun a ha => hd a (List.mem_of_mem_tail ha))⟩
    cases ds with
    | nil => simp [times]
    | cons c ds =>
      obtain ⟨e,B⟩ := c
      exact lt_of_mem_times_cons _ e B ds (hd (e,B) (by simp))

private theorem iterated_congr (p : ℚ≥0 → Kernel Z Z) {A B : ℚ≥0 → Set Z}
    (b : ℚ≥0) (ts : List ℚ≥0) (h : ∀ t ∈ ts, A t = B t) (x : Z) :
    RationalPathLaw.iterated p b A (fun _ => 1) ts x =
      RationalPathLaw.iterated p b B (fun _ => 1) ts x := by
  induction ts generalizing b x with
  | nil => rfl
  | cons t ts ih =>
    simp only [RationalPathLaw.iterated, h t (by simp)]
    exact lintegral_congr fun y => ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)) y

private theorem rectangle_chain_absolute_aux (p : ℚ≥0 → Kernel Z Z)
    (b : ℚ≥0) (ds : List (ℚ≥0 × Set Z)) (hm : ∀ a ∈ ds, MeasurableSet a.2)
    (hpos : ∀ a ∈ ds.tail, 0 < a.1) :
    ∃ C : ℚ≥0 → Set Z, (∀ t, MeasurableSet (C t)) ∧
      rectangle b ds = RationalPathLaw.rectangle (times b ds) C ∧
      ∀ x, chain p ds x = RationalPathLaw.iterated p b C (fun _ => 1) (times b ds) x := by
  induction ds generalizing b with
  | nil =>
    exact ⟨fun _ => univ, fun _ => MeasurableSet.univ,
      by simp [rectangle, times, RationalPathLaw.rectangle], fun _ => rfl⟩
  | cons a ds ih =>
    obtain ⟨d,A⟩ := a
    have ha : MeasurableSet A := hm (d,A) (by simp)
    obtain ⟨C, hC, hr, hc⟩ := ih (b+d)
      (fun a ha => hm a (List.mem_cons_of_mem _ ha))
      (fun a ha => hpos a (List.mem_of_mem_tail ha))
    let C' := Function.update C (b+d) A
    have hne (t) (ht : t ∈ times (b+d) ds) : t ≠ b+d :=
      (List.pairwise_cons.mp (times_pairwise b ((d,A) :: ds) hpos)).1 t ht |>.ne'
    have hCt (t) (ht : t ∈ times (b+d) ds) : C t = C' t :=
      (Function.update_of_ne (hne t ht) A C).symm
    refine ⟨C', fun t => ?_, ?_, fun x => ?_⟩
    · by_cases he : t = b+d
      · subst t
        simpa [C'] using ha
      · simpa [C', Function.update_of_ne he] using hC t
    · have htail : RationalPathLaw.rectangle (times (b+d) ds) C =
          RationalPathLaw.rectangle (times (b+d) ds) C' := by
        ext w
        simp only [RationalPathLaw.rectangle, Set.mem_ofPred_eq]
        exact ⟨fun h t ht => hCt t ht ▸ h t ht, fun h t ht => (hCt t ht).symm ▸ h t ht⟩
      rw [rectangle, hr, htail]
      ext w
      simp [times, RationalPathLaw.rectangle, C']
    · have he : (b+d)-b = d := add_tsub_cancel_left _ _
      simp only [times, chain, RationalPathLaw.iterated, C', Function.update_self, he]
      exact lintegral_congr fun z => (hc z).trans (iterated_congr p _ _ hCt z)

/-- Every increment cylinder has an absolute-time representation on a strictly
ordered finite time set. Repeated times combine their test sets by intersection. -/
theorem rectangle_chain_absolute (p : ℚ≥0 → Kernel Z Z) (hzero : p 0 = Kernel.id)
    (b : ℚ≥0) (ds : List (ℚ≥0 × Set Z)) (hm : ∀ a ∈ ds, MeasurableSet a.2) :
    ∃ I : Finset ℚ≥0, ∃ C : ℚ≥0 → Set Z, (∀ t, MeasurableSet (C t)) ∧
      rectangle b ds = RationalPathLaw.rectangle I.sort C ∧
      ∀ x, chain p ds x = RationalPathLaw.iterated p b C (fun _ => 1) I.sort x := by
  let ts := times b (mergeZero ds)
  let I := ts.toFinset
  have he : I.sort = ts := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) I.sortedLT_sort.pairwise
      (times_pairwise b _ (mergeZero_pos ds))
    intro t
    simp [I, ts]
  obtain ⟨C, hC, hr, hc⟩ := rectangle_chain_absolute_aux p b _ (mergeZero_measurable ds hm)
    (mergeZero_pos ds)
  refine ⟨I, C, hC, ?_, fun x => ?_⟩
  · rw [he, ← hr, rectangle_mergeZero]
  · rw [he, ← hc, chain_mergeZero p hzero ds hm]

/-- Read absolute-time tests as increments from the preceding observation. -/
def increments (b : ℚ≥0) (C : ℚ≥0 → Set Z) : List ℚ≥0 → List (ℚ≥0 × Set Z)
  | [] => []
  | t :: ts => (t-b, C t) :: increments t C ts

/-- Nondecreasing absolute times after the base time give back the chronological
cylinder and the iterated integral, including repeated times. -/
theorem rectangle_chain_increments (p : ℚ≥0 → Kernel Z Z) (b : ℚ≥0)
    (C : ℚ≥0 → Set Z) (ts : List ℚ≥0) (hord : ts.Pairwise (· ≤ ·))
    (hbase : ∀ t ∈ ts, b ≤ t) :
    rectangle b (increments b C ts) = RationalPathLaw.rectangle ts C ∧
      ∀ x, chain p (increments b C ts) x =
        RationalPathLaw.iterated p b C (fun _ => 1) ts x := by
  induction ts generalizing b with
  | nil => exact ⟨by simp [increments, rectangle, RationalPathLaw.rectangle], fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨hr, hc⟩ := ih t (List.pairwise_cons.mp hord).2 (List.pairwise_cons.mp hord).1
    refine ⟨?_, fun x => ?_⟩
    · have he : b + (t-b) = t := add_tsub_cancel_of_le (hbase t (by simp))
      rw [increments, rectangle, he, hr]
      ext w
      simp [RationalPathLaw.rectangle]
    · simp only [increments, chain, RationalPathLaw.iterated]
      exact lintegral_congr hc

abbrev ratPast (t : ℚ≥0) : MeasurableSpace (Raw Z) :=
  ⨆ u : {u : ℚ≥0 // u ≤ t}, MeasurableSpace.comap (fun w : Raw Z => w u.val) inferInstance

theorem past_comap (t : ℚ≥0) :
    MeasurableSpace.comap (RationalPathLaw.past (Y := Z) t) MeasurableSpace.pi = ratPast t := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

section PathLaw

variable [StandardBorelSpace Z] (p : ℚ≥0 → Kernel Z Z) [∀ t, IsMarkovKernel (p t)]
  (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s)

theorem fdd_of_pathLaw (hzero : p 0 = Kernel.id) (x : Z)
    (ds : List (ℚ≥0 × Set Z)) (hm : ∀ a ∈ ds, MeasurableSet a.2) :
    RationalPathLaw.pathLaw p hcomp x (rectangle 0 ds) = chain p ds x := by
  obtain ⟨I, C, hC, hr, hc⟩ := rectangle_chain_absolute p hzero 0 ds hm
  rw [hr, hc, RationalPathLaw.pathLaw_rectangle p hcomp I hC]

theorem ordinary_of_pathLaw (hzero : p 0 = Kernel.id) (x : Z) (t s : ℚ≥0)
    (A : Set (Raw Z)) (hA : @MeasurableSet _ (ratPast t) A) (B : Set Z) (hB : MeasurableSet B) :
    RationalPathLaw.pathLaw p hcomp x (A ∩ ((fun w : Raw Z => w (t+s)) ⁻¹' B)) =
      ∫⁻ w in A, p s (w t) B ∂RationalPathLaw.pathLaw p hcomp x := by
  rw [← past_comap t] at hA
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  rcases eq_zero_or_pos s with rfl | hs
  · have he : (fun w : Raw Z => p 0 (w t) B) =
        (((fun w : Raw Z => w t) ⁻¹' B).indicator fun _ => 1) := by
      funext w
      rw [hzero, Kernel.id_apply, Measure.dirac_apply' _ hB]
      rfl
    rw [add_zero, he, lintegral_indicator ((measurable_pi_apply t) hB),
      Measure.restrict_restrict ((measurable_pi_apply t) hB), lintegral_const, one_mul,
      Measure.restrict_apply_univ, inter_comm]
  · have ht := lt_add_of_pos_right t hs
    simpa only [add_tsub_cancel_left] using
      RationalPathLaw.pathLaw_markov_on p hcomp x ht hB hA'

local instance : Countable ℚ≥0 := Subtype.val_injective.countable

theorem pathLaw_ae_stays {S : Set Z} (hS : MeasurableSet S) (x : Z)
    (hinv : ∀ q, p q x Sᶜ = 0) :
    ∀ᵐ w ∂RationalPathLaw.pathLaw p hcomp x, ∀ q, w q ∈ S := by
  rw [ae_all_iff]
  intro q
  have he : RationalPathLaw.pathLaw p hcomp x ((fun w => w q) ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply q) hS.compl,
      RationalPathLaw.pathLaw_coordinate p hcomp x q, hinv]
  exact (measure_eq_zero_iff_ae_notMem.mp he).mono fun w hw => by simpa using hw

end PathLaw

section Analytic

open Ginibre.Dirichlet.ClosedForm

variable [TopologicalSpace Z]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} (G : ClosedForm (Lp ℝ 2 m) D) (J : G.AnalyticKernels)
  {N : Set Z}

def ratFam : ℚ≥0 → Kernel Z Z := fun q => J.p (q : ℝ≥0)

theorem ratFam_zero : ratFam G J 0 = Kernel.id := by
  simp [ratFam, J.p_zero]

theorem ratTime_eq_coe (q : ℚ≥0) (hq : 0 < q) :
    ratTime ⟨(q : ℚ), by exact_mod_cast hq⟩ = (q : ℝ≥0) := by
  ext
  simp [ratTime, ratRate]
  norm_cast

theorem ratFam_comp (hJ : J.StrictLaws G N) :
    ∀ s t : ℚ≥0, ratFam G J (s+t) = ratFam G J t ∘ₖ ratFam G J s := by
  intro s t
  rcases eq_zero_or_pos s with rfl | hs
  · simp [ratFam_zero]
  rcases eq_zero_or_pos t with rfl | ht
  · simp [ratFam_zero]
  apply Kernel.ext
  intro x
  have h := (hJ.rational x ⟨(s : ℚ), by exact_mod_cast hs⟩ ⟨(t : ℚ), by exact_mod_cast ht⟩
    ⟨1, one_pos⟩ ⟨1, one_pos⟩).1
  rw [ratTime_eq_coe s hs, ratTime_eq_coe t ht] at h
  simpa [ratFam] using h

theorem ratFam_markov (hp : ∀ t x, J.p t x univ = 1) (q : ℚ≥0) :
    IsMarkovKernel (ratFam G J q) :=
  ⟨fun x => ⟨hp _ x⟩⟩

variable (reg : KernelRegularity.Data G J N)

/-- Rational-path law, using exactly the increment and natural-past
conventions of the conservative skeleton contract. -/
structure Skeleton where
  law : Kernel Z (Raw Z)
  prob : IsMarkovKernel law
  fdd : ∀ x ds, (∀ p ∈ ds, MeasurableSet p.2) →
    law x (rectangle 0 ds) = chain (fun q => J.p (q : ℝ≥0)) ds x
  ordinary : ∀ x (t s : ℚ≥0) (A : Set (Raw Z)), @MeasurableSet _ (ratPast t) A →
    ∀ B : Set Z, MeasurableSet B →
      law x (A ∩ ((fun w : Raw Z => w (t+s)) ⁻¹' B)) =
        ∫⁻ w in A, J.p (s : ℝ≥0) (w t) B ∂(law x)
  stays : ∀ x ∈ reg.safe, ∀ᵐ w ∂(law x), ∀ q, w q ∈ reg.safe

variable {G J reg}

theorem Skeleton.coordinate (S : Skeleton G J reg) (x : Z) (q : ℚ≥0) :
    (S.law x).map (fun w => w q) = J.p (q : ℝ≥0) x := by
  ext B hB
  have h := S.fdd x [(q,B)] (by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hB)
  rw [Measure.map_apply (measurable_pi_apply q) hB]
  change S.law x {w : Raw Z | w q ∈ B} = J.p (q : ℝ≥0) x B
  simpa [rectangle, chain] using h

theorem Skeleton.start (S : Skeleton G J reg) (x : Z) :
    (S.law x).map (fun w => w 0) = Measure.dirac x := by
  rw [S.coordinate, NNRat.cast_zero, J.p_zero, Kernel.id_apply]

theorem Skeleton.normal [StandardBorelSpace Z] (S : Skeleton G J reg) (x : Z) :
    ∀ᵐ w ∂(S.law x), w 0 = x := by
  have hset : MeasurableSet ({x}ᶜ : Set Z) := (measurableSet_singleton x).compl
  have he : S.law x ((fun w => w 0) ⁻¹' ({x}ᶜ : Set Z)) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hset, S.start, Measure.dirac_apply' _ hset]
    simp
  exact (measure_eq_zero_iff_ae_notMem.mp he).mono fun w hw => by simpa using hw

theorem Skeleton.avoids (S : Skeleton G J reg) (x : Z) (hx : x ∈ reg.safe) :
    ∀ᵐ w ∂(S.law x), ∀ q, w q ∉ N :=
  (S.stays x hx).mono fun _w hw q => reg.avoids (reg.safeSub (hw q))

variable (G J reg)

/-- The conservative analytic kernels and the existing rational good set give a
skeleton on the original compact state carrier. -/
theorem exists_skeleton [StandardBorelSpace Z] (hJ : J.StrictLaws G N)
    (hp : ∀ t x, J.p t x univ = 1) : Nonempty (Skeleton G J reg) := by
  have _ := ratFam_markov G J hp
  let hk := ratFam_comp G J hJ
  refine ⟨⟨RationalPathLaw.pathLaw (ratFam G J) hk, inferInstance, ?_, ?_, ?_⟩⟩
  · exact fdd_of_pathLaw _ hk (ratFam_zero G J)
  · exact ordinary_of_pathLaw _ hk (ratFam_zero G J)
  · intro x hx
    apply pathLaw_ae_stays _ hk reg.borel x
    intro q
    rcases eq_zero_or_pos q with rfl | hq
    · rw [ratFam_zero G J, Kernel.id_apply, Measure.dirac_apply' _ reg.borel.compl]
      simp [hx]
    · let q' : PositiveRat := ⟨(q : ℚ), by exact_mod_cast hq⟩
      have he : ratTime q' = (q : ℝ≥0) := ratTime_eq_coe q hq
      have hh := (reg.invariant x hx).1 q'
      rw [he] at hh
      exact hh

end Analytic

end Ginibre.Dirichlet.RationalSkeleton
