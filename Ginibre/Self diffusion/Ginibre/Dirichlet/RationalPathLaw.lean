import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.NNRat.Defs
import Mathlib.Basic.Denumerable
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Option

/-! Finite chronological transition laws and their countable extension. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Preorder
open Finset hiding Iic
open scoped ENNReal NNReal

namespace Ginibre.Dirichlet.RationalPathLaw

variable {Y : Type*} [MeasurableSpace Y]

private def prefixSplit (n : ℕ) :
    ((i : Finset.Iic (n + 1)) → Y) ≃ᵐ ((i : Finset.Iic n) → Y) × Y :=
  ((MeasurableEquiv.refl ((i : Finset.Iic n) → Y)).prodCongr
    (MeasurableEquiv.piSingleton (X := fun _ => Y) n)).trans
    (MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => Y) (Nat.le_succ n)) |>.symm

private theorem prefixSplit_apply (n : ℕ) (w : (i : Finset.Iic (n+1)) → Y) :
    prefixSplit n w =
      (frestrictLe₂ (π := fun _ => Y) (Nat.le_succ n) w, w ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩) := rfl

/-- A consistent family of finite probability laws on a natural-number sequence
extends to a probability law. Disintegration supplies the successive kernels
for the Ionescu–Tulcea construction. -/
theorem exists_nat_projective_limit [StandardBorelSpace Y] [Nonempty Y]
    (laws : ∀ I : Finset ℕ, Measure (I → Y))
    [∀ I, IsProbabilityMeasure (laws I)]
    (hProj : IsProjectiveMeasureFamily (α := fun _ => Y) laws) :
    ∃ ν : Measure (ℕ → Y), IsProjectiveLimit (α := fun _ => Y) ν laws := by
  let v (n : ℕ) := (laws (Finset.Iic (n+1))).map (prefixSplit n)
  let k (n : ℕ) := (v n).condKernel
  let a := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => Y)
  let μ := (laws (Finset.Iic 0)).map a
  have hm : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff a.measurable.aemeasurable).2 inferInstance
  have hk (n : ℕ) : IsMarkovKernel (k n) := inferInstanceAs (IsMarkovKernel (v n).condKernel)
  let P := Kernel.trajMeasure (X := fun _ => Y) μ k
  refine ⟨P, (isProjectiveLimit_nat_iff hProj P).mpr ?_⟩
  intro n
  induction n with
  | zero =>
    rw [show P = (Kernel.traj (X := fun _ => Y) k 0) ∘ₘ (μ.map a.symm) from rfl,
      Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
    rw [show μ = (laws (Finset.Iic 0)).map a from rfl,
      Measure.map_map a.symm.measurable a.measurable]
    simp
  | succ n ih =>
    have hvfst : (v n).fst = laws (Finset.Iic n) := by
      rw [Measure.fst, show v n = (laws (Finset.Iic (n+1))).map (prefixSplit n) from rfl,
        Measure.map_map measurable_fst (prefixSplit n).measurable]
      simpa only [Function.comp_def, prefixSplit_apply, frestrictLe₂] using
        (hProj (Finset.Iic (n+1)) (Finset.Iic n) (Finset.Iic_subset_Iic.mpr (Nat.le_succ n))).symm
    have hj := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => Y) (μ₀ := μ) (κ := k) (a := n)
    change P.map (frestrictLe n) ⊗ₘ k n =
      P.map (fun x ↦ (frestrictLe n x, x (n + 1))) at hj
    rw [ih, ← hvfst] at hj
    have hmap : P.map (fun x ↦ (frestrictLe n x, x (n + 1))) = v n :=
      hj.symm.trans (Measure.disintegrate (v n) (k n))
    apply (prefixSplit n).measurableEmbedding.map_injective
    rw [Measure.map_map (prefixSplit n).measurable (measurable_frestrictLe (n+1))]
    have hsplit : (prefixSplit n : ((i : Finset.Iic (n+1)) → Y) → _) ∘ frestrictLe (n+1) =
        fun x : ℕ → Y => (frestrictLe n x, x (n+1)) := by
      funext w
      rw [Function.comp_apply, prefixSplit_apply]
      rfl
    rw [hsplit]
    exact hmap

section NaturalKernels

variable [StandardBorelSpace Y]

private theorem row_exists (K : ∀ I : Finset ℕ, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) (x : Y) :
    ∃ ν : Measure (ℕ → Y), IsProjectiveLimit (α := fun _ => Y) ν (fun I => K I x) := by
  let _ : Nonempty Y := ⟨x⟩
  exact exists_nat_projective_limit _ (hK x)

/-- The rowwise Ionescu–Tulcea extension of a projective family of finite
probability kernels is measurable in its initial state. -/
def extendNat (K : ∀ I : Finset ℕ, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) : Kernel Y (ℕ → Y) := by
  classical
  let ν (x : Y) := (row_exists K hK x).choose
  have hν (x : Y) : IsProjectiveLimit (α := fun _ => Y) (ν x) (fun I => K I x) :=
    (row_exists K hK x).choose_spec
  have hprob (x : Y) : IsProbabilityMeasure (ν x) := (hν x).isProbabilityMeasure
  refine ⟨ν, Measure.measurable_of_measurable_coe _ fun A hA => ?_⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => Measurable (fun x => ν x A))
    (s := measurableCylinders (fun _ : ℕ => Y))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by simp) (fun A hA => ?_) (fun A hm hh => ?_) (fun f hd hm hh => ?_) A hA
  · obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hA
    simpa only [funext (fun x => (hν x).measure_cylinder I hS)] using (K I).measurable_coe hS
  · simpa [measure_compl hm (measure_ne_top _ _)] using Measurable.const_sub hh (1 : ℝ≥0∞)
  · simpa only [measure_iUnion hd hm] using Measurable.tsum hh

theorem extendNat_isProjectiveLimit (K : ∀ I : Finset ℕ, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) (x : Y) :
    IsProjectiveLimit (α := fun _ => Y) (extendNat K hK x) (fun I => K I x) :=
  (row_exists K hK x).choose_spec

instance extendNat_isMarkovKernel (K : ∀ I : Finset ℕ, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) :
    IsMarkovKernel (extendNat K hK) :=
  ⟨fun x => (extendNat_isProjectiveLimit K hK x).isProbabilityMeasure⟩


end NaturalKernels

section Chronological

private def insertAt (t : ℚ≥0) (z : Y × (ℚ≥0 → Y)) : ℚ≥0 → Y :=
  Function.update z.2 t z.1

private theorem measurable_insertAt (t : ℚ≥0) : Measurable (insertAt (Y := Y) t) :=
  measurable_update'.comp (measurable_snd.prodMk measurable_fst)

/-- The chronological sampling kernel records the listed coordinates.
Unlisted coordinates are padded by the last sampled state (or the start). -/
def grid (p : ℚ≥0 → Kernel Y Y) (s : ℚ≥0) : List ℚ≥0 → Kernel Y (ℚ≥0 → Y)
  | [] => Kernel.deterministic (fun x _ => x) (Measurable.of_eval fun _ => measurable_id)
  | t :: ts =>
    ((p (t-s)) ⊗ₖ (grid p t ts).comap Prod.snd measurable_snd).map
      (insertAt t)

variable (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]

instance grid_isMarkovKernel (s : ℚ≥0) (ts : List ℚ≥0) : IsMarkovKernel (grid p s ts) := by
  induction ts generalizing s with
  | nil => rw [grid]; infer_instance
  | cons t ts ih =>
    rw [grid]
    have := ih t
    exact Kernel.IsMarkovKernel.map _ (measurable_insertAt t)

/-- Successive restricted integrals in chronological order. A terminal
payoff may be inserted at the last sampled state. -/
def iterated (p : ℚ≥0 → Kernel Y Y) (s : ℚ≥0)
    (A : ℚ≥0 → Set Y) (g : Y → ℝ≥0∞) (ts : List ℚ≥0) (x : Y) : ℝ≥0∞ :=
  match ts with
  | [] => g x
  | t :: ts => ∫⁻ y in A t, iterated p t A g ts y ∂p (t-s) x

omit [∀ t, IsMarkovKernel (p t)] in
private theorem measurable_iterated {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    {g : Y → ℝ≥0∞} (hg : Measurable g) (s : ℚ≥0) (ts : List ℚ≥0) :
    Measurable (iterated p s A g ts) := by
  induction ts generalizing s with
  | nil => exact hg
  | cons t ts ih =>
    simp only [iterated, ← lintegral_indicator (hA t)]
    exact ((ih t).indicator (hA t)).lintegral_kernel

/-- The event that each listed coordinate falls in its prescribed set. -/
def rectangle (ts : List ℚ≥0) (A : ℚ≥0 → Set Y) : Set (ℚ≥0 → Y) :=
  {w | ∀ t ∈ ts, w t ∈ A t}

theorem measurableSet_rectangle {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    (ts : List ℚ≥0) : MeasurableSet (rectangle ts A) := by
  induction ts with
  | nil => simp [rectangle]
  | cons t ts ih =>
    convert ((measurable_pi_apply t) (hA t)).inter ih using 1
    ext w
    simp [rectangle]

/-- Integration of a rectangular constraint and terminal payoff against the
chronological kernel gives the iterated integrals. -/
theorem grid_lintegral_rectangle {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    {g : Y → ℝ≥0∞} (hg : Measurable g) (s : ℚ≥0) (ts : List ℚ≥0) (hn : ts.Nodup) (x : Y) :
    ∫⁻ w in rectangle ts A, g (w (ts.getLastD s)) ∂grid p s ts x =
      iterated p s A g ts x := by
  classical
  induction ts generalizing s x with
  | nil =>
    simp only [grid, rectangle, List.not_mem_nil, false_implies, implies_true, ofPred_true,
      Measure.restrict_univ, List.getLastD_nil, iterated, Kernel.deterministic_apply]
    exact lintegral_dirac' _ (hg.comp (measurable_pi_apply s))
  | cons t ts ih =>
    have ht : IsMarkovKernel (grid p t ts) := grid_isMarkovKernel p t ts
    have hmeas : Measurable ((rectangle (t :: ts) A).indicator
        (fun w => g (w ((t :: ts).getLastD s)))) :=
      (hg.comp (measurable_pi_apply _)).indicator (measurableSet_rectangle hA _)
    rw [← lintegral_indicator (measurableSet_rectangle hA _), grid,
      Kernel.map_apply _ (measurable_insertAt t), lintegral_map hmeas (measurable_insertAt t)]
    let H := ((rectangle (t :: ts) A).indicator (fun w => g (w ((t :: ts).getLastD s)))) ∘
      insertAt t
    change (∫⁻ z, H z ∂(p (t-s) ⊗ₖ (grid p t ts).comap Prod.snd measurable_snd) x) = _
    rw [Kernel.lintegral_compProd _ _ _ (hmeas.comp (measurable_insertAt t) : Measurable H),
      iterated, ← lintegral_indicator (hA t)]
    simp only [Function.comp_apply, insertAt]
    · apply lintegral_congr
      intro y
      have hn' := List.nodup_cons.mp hn
      have hmem (w : ℚ≥0 → Y) :
          Function.update w t y ∈ rectangle (t :: ts) A ↔ y ∈ A t ∧ w ∈ rectangle ts A := by
        simp only [rectangle, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, Function.update_self]
        refine and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun hu => ?_
        have hne : u ≠ t := fun he => hn'.1 (he ▸ hu)
        rw [Function.update_of_ne hne]
      rw [Kernel.comap_apply]
      by_cases hy : y ∈ A t
      · rw [indicator_of_mem hy]
        by_cases hnil : ts = []
        · subst ts
          rw [grid, Kernel.deterministic_apply, iterated]
          have hf : Measurable (fun w : ℚ≥0 → Y =>
              (rectangle [t] A).indicator (fun w => g (w ([t].getLastD s)))
                (Function.update w t y)) := by
            exact hmeas.comp ((measurable_insertAt t).comp
              (measurable_const.prodMk measurable_id))
          rw [lintegral_dirac' _ hf]
          rw [indicator_of_mem ((hmem _).2 ⟨hy, by simp [rectangle]⟩)]
          simp
        · have hmLast : ts.getLastD t ∈ ts := by
            cases ts with
            | nil => exact (hnil rfl).elim
            | cons u us =>
              rw [List.getLastD_cons]
              exact List.getLastD_mem_cons
          rw [← ih t hn'.2 y, ← lintegral_indicator (measurableSet_rectangle hA _)]
          apply lintegral_congr
          intro w
          by_cases hw : w ∈ rectangle ts A
          · rw [indicator_of_mem ((hmem w).2 ⟨hy,hw⟩), indicator_of_mem hw,
              List.getLastD_cons]
            have hne : ts.getLastD t ≠ t := fun he => hn'.1 (he ▸ hmLast)
            rw [Function.update_of_ne hne]
          · rw [indicator_of_notMem (fun h => hw ((hmem w).1 h).2), indicator_of_notMem hw]
      · rw [indicator_of_notMem hy]
        rw [show (fun w : ℚ≥0 → Y =>
          (rectangle (t :: ts) A).indicator (fun v => g (v ((t :: ts).getLastD s)))
            (Function.update w t y)) = 0 from funext fun w =>
          indicator_of_notMem (fun h => hy ((hmem w).1 h).1) _]
        exact lintegral_zero_fun

theorem grid_rectangle {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    (s : ℚ≥0) (ts : List ℚ≥0) (hn : ts.Nodup) (x : Y) :
    grid p s ts x (rectangle ts A) = iterated p s A (fun _ => 1) ts x := by
  simpa using grid_lintegral_rectangle p hA (g := fun _ => 1) measurable_const s ts hn x

variable (hcomp : ∀ s t, p (s + t) = p t ∘ₖ p s)

include hcomp in
private theorem iterated_skip {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    {s t : ℚ≥0} (hst : s ≤ t) {ts : List ℚ≥0} (hts : ∀ u ∈ ts, t ≤ u)
    (ht : A t = univ) (x : Y) :
    iterated p s A (fun _ => 1) (t :: ts) x = iterated p s A (fun _ => 1) ts x := by
  cases ts with
  | nil => simp [iterated, ht]
  | cons u us =>
    have hu : t ≤ u := hts u (by simp)
    have he : p (u - s) = p (u - t) ∘ₖ p (t - s) := by
      rw [← hcomp, add_comm, tsub_add_tsub_cancel hu hst]
    simp only [iterated, ht, Measure.restrict_univ, ← lintegral_indicator (hA u)]
    rw [he, Kernel.lintegral_comp]
    exact (measurable_iterated p hA measurable_const _ _).indicator (hA u)

include hcomp in
private theorem iterated_sublist {A : ℚ≥0 → Set Y} (hA : ∀ t, MeasurableSet (A t))
    {ts us : List ℚ≥0} (hsub : ts.Sublist us) (hord : us.Pairwise (· < ·))
    (s : ℚ≥0) (hs : ∀ t ∈ us, s ≤ t) (hfree : ∀ t ∈ us, t ∉ ts → A t = univ) (x : Y) :
    iterated p s A (fun _ => 1) us x = iterated p s A (fun _ => 1) ts x := by
  induction hsub generalizing s x with
  | slnil => rfl
  | @cons ts us t hsub ih =>
    have hhead := (List.pairwise_cons.mp hord).1
    have ht : t ∉ ts := fun h => (lt_irrefl t) (hhead t (hsub.subset h))
    rw [iterated_skip p hcomp hA (hs t (by simp)) (fun u hu => (hhead u hu).le)
      (hfree t (by simp) ht)]
    exact ih (List.pairwise_cons.mp hord).2 s
      (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (fun u hu => hfree u (List.mem_cons_of_mem _ hu)) x
  | @cons_cons ts us t hsub ih =>
    simp only [iterated]
    apply lintegral_congr
    intro y
    exact ih (List.pairwise_cons.mp hord).2 t
      (fun u hu => ((List.pairwise_cons.mp hord).1 u hu).le)
      (fun u hu hn => hfree u (List.mem_cons_of_mem _ hu) (fun hh =>
        (List.mem_cons.mp hh).elim (fun he => (lt_irrefl t) (he ▸ (List.pairwise_cons.mp hord).1 u hu)) hn))
      y

/-- The finite law at the listed rational times is the projection of their
chronological sampling kernel. -/
def finiteLaw (s : ℚ≥0) (I : Finset ℚ≥0) : Kernel Y (I → Y) :=
  (grid p s I.sort).map I.restrict

instance finiteLaw_isMarkovKernel (s : ℚ≥0) (I : Finset ℚ≥0) :
    IsMarkovKernel (finiteLaw p s I) :=
  Kernel.IsMarkovKernel.map _ (Finset.measurable_restrict I)

omit [MeasurableSpace Y] in
private theorem restrict_preimage_box (I J : Finset ℚ≥0) (hJI : J ⊆ I)
    (B : J → Set Y) :
    (Finset.restrict₂ (π := fun _ => Y) hJI ∘ I.restrict) ⁻¹' Set.pi univ B =
      rectangle I.sort (fun t => if ht : t ∈ J then B ⟨t, ht⟩ else univ) := by
  ext w
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, true_implies, rectangle, Set.mem_ofPred_eq,
    Finset.mem_sort]
  constructor
  · intro hw t _
    split
    · exact hw ⟨t, ‹t ∈ J›⟩
    · trivial
  · intro hw t
    simpa using hw t.val (hJI t.property)

include hcomp in
/-- Dropping grid coordinates gives the law on the remaining coordinates.
The proof integrates out omitted chronological transitions. -/
theorem finiteLaw_projective (s : ℚ≥0) (x : Y) (hs : ∀ t : ℚ≥0, s ≤ t) :
    IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => finiteLaw p s I x) := by
  intro I J hJI
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi _ (by simp)
  rintro _ ⟨B, hB, rfl⟩
  have hm (j : J) : MeasurableSet (B j) := hB j (Set.mem_univ j)
  have hpi : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable _) (fun j _ => hm j)
  let A (t : ℚ≥0) := if ht : t ∈ J then B ⟨t, ht⟩ else univ
  have hA (t : ℚ≥0) : MeasurableSet (A t) := by
    dsimp [A]
    split
    · exact hm _
    · exact MeasurableSet.univ
  have hsub : J.sort.Sublist I.sort := List.sublist_of_subperm_of_sortedLE
    (List.subperm_of_subset (Finset.sort_nodup _ _) (by simpa only [List.subset_def, Finset.mem_sort]))
    (J.pairwise_sort _).sortedLE (I.pairwise_sort _).sortedLE
  have h1 : J.restrict ⁻¹' Set.pi univ B = rectangle J.sort A := by
    exact restrict_preimage_box J J Finset.Subset.rfl B
  change finiteLaw p s J x (Set.pi univ B) =
    ((finiteLaw p s I x).map (Finset.restrict₂ (π := fun _ => Y) hJI)) (Set.pi univ B)
  simp only [finiteLaw]
  rw [Kernel.map_apply _ (Finset.measurable_restrict J),
    Kernel.map_apply _ (Finset.measurable_restrict I), Measure.map_map
      (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
    Measure.map_apply (Finset.measurable_restrict J) hpi,
    Measure.map_apply ((Finset.measurable_restrict₂ hJI).comp (Finset.measurable_restrict I)) hpi,
    h1, restrict_preimage_box I J hJI, grid_rectangle p hA _ _ (Finset.sort_nodup _ _),
    grid_rectangle p hA _ _ (Finset.sort_nodup _ _)]
  exact (iterated_sublist p hcomp hA hsub I.sortedLT_sort.pairwise s (fun t _ => hs t)
    (fun t _ ht => by simp [A, show t ∉ J from fun hm => ht ((Finset.mem_sort _).mpr hm)]) x).symm

end Chronological

section Reindex

variable {T : Type*} [StandardBorelSpace Y]

private def relabel (e : ℕ ≃ T) : (ℕ → Y) ≃ᵐ (T → Y) :=
  MeasurableEquiv.piCongrLeft (fun _ => Y) e

private def relabelFinite (e : ℕ ≃ T) (I : Finset ℕ) : (I → Y) ≃ᵐ (I.map e.toEmbedding → Y) :=
  MeasurableEquiv.piCongrLeft (fun _ => Y) (I.equivMap e.toEmbedding)

private def numbered (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    (I : Finset ℕ) : Kernel Y (I → Y) :=
  (K (I.map e.toEmbedding)).map (relabelFinite e I).symm

private instance numbered_isMarkovKernel (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)] (I : Finset ℕ) : IsMarkovKernel (numbered e K I) :=
  Kernel.IsMarkovKernel.map _ (relabelFinite e I).symm.measurable

omit [StandardBorelSpace Y] in
private theorem numbered_projective (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) (x : Y) :
    IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => numbered e K I x) := by
  intro I J hJI
  have hh : J.map e.toEmbedding ⊆ I.map e.toEmbedding := Finset.map_subset_map.mpr hJI
  simp only [numbered, Kernel.map_apply _ (relabelFinite e _).symm.measurable]
  have h := hK x _ _ hh
  change K (J.map e.toEmbedding) x = (K (I.map e.toEmbedding) x).map
    (Finset.restrict₂ (π := fun _ => Y) hh) at h
  rw [h,
    Measure.map_map (relabelFinite e J).symm.measurable (Finset.measurable_restrict₂ hh),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => Y) hJI) (relabelFinite e I).symm.measurable]
  rfl

/-- Transport a consistent family to natural coordinates, use Ionescu–Tulcea,
and transport the resulting path law back. -/
def extendEnumerated (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) : Kernel Y (T → Y) :=
  (extendNat (numbered e K) (numbered_projective e K hK)).map (relabel e)

instance extendEnumerated_isMarkovKernel (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) :
    IsMarkovKernel (extendEnumerated e K hK) :=
  Kernel.IsMarkovKernel.map _ (relabel (Y := Y) e).measurable

theorem extendEnumerated_isProjectiveLimit (e : ℕ ≃ T) (K : ∀ I : Finset T, Kernel Y (I → Y))
    [∀ I, IsMarkovKernel (K I)]
    (hK : ∀ x, IsProjectiveMeasureFamily (α := fun _ => Y) (fun I => K I x)) (x : Y) :
    IsProjectiveLimit (α := fun _ => Y) (extendEnumerated e K hK x) (fun I => K I x) := by
  intro I
  obtain ⟨J, rfl⟩ := e.finsetCongr.surjective I
  change (extendEnumerated e K hK x).map (J.map e.toEmbedding).restrict =
    K (J.map e.toEmbedding) x
  have he : (J.map e.toEmbedding).restrict ∘ relabel (Y := Y) e =
      relabelFinite e J ∘ J.restrict := by
    funext w v
    obtain ⟨j, rfl⟩ := (J.equivMap e.toEmbedding).surjective v
    simp only [Function.comp_apply, relabel, relabelFinite]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Y) e w j
  rw [extendEnumerated, Kernel.map_apply _ (relabel (Y := Y) e).measurable,
    Measure.map_map (Finset.measurable_restrict _) (relabel (Y := Y) e).measurable, he,
    ← Measure.map_map (relabelFinite e J).measurable (Finset.measurable_restrict _),
    extendNat_isProjectiveLimit _ _ x J]
  change ((numbered e K J x).map (relabelFinite e J)) = K (J.map e.toEmbedding) x
  rw [numbered,
    Kernel.map_apply _ (relabelFinite e J).symm.measurable,
    Measure.map_map (relabelFinite e J).measurable (relabelFinite e J).symm.measurable]
  simp

private def rationalEnumeration : ℕ ≃ ℚ≥0 := by
  let _ : Countable ℚ≥0 := Subtype.val_injective.countable
  let _ : Infinite ℚ≥0 := Infinite.of_injective (fun n : ℕ => (n : ℚ≥0)) Nat.cast_injective
  exact (inferInstance : Nonempty (ℕ ≃ ℚ≥0)).some

/-- The probability kernel from an initial state to its rational-time path. -/
def pathLaw (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]
    (hcomp : ∀ s t, p (s + t) = p t ∘ₖ p s) : Kernel Y (ℚ≥0 → Y) :=
  extendEnumerated rationalEnumeration (finiteLaw p 0)
    (fun x => finiteLaw_projective p hcomp 0 x fun _ => zero_le)

instance pathLaw_isMarkovKernel (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]
    (hcomp : ∀ s t, p (s + t) = p t ∘ₖ p s) : IsMarkovKernel (pathLaw p hcomp) :=
  inferInstanceAs (IsMarkovKernel (extendEnumerated rationalEnumeration (finiteLaw p 0) _))

theorem pathLaw_finiteLaw (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]
    (hcomp : ∀ s t, p (s + t) = p t ∘ₖ p s) (x : Y) :
    IsProjectiveLimit (α := fun _ => Y) (pathLaw p hcomp x) (fun I => finiteLaw p 0 I x) :=
  extendEnumerated_isProjectiveLimit _ _ _ x

/-- The finite-dimensional laws determine the full law. In particular the
choice of enumeration does not affect the resulting probability rows. -/
theorem pathLaw_unique (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]
    (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s) (x : Y) (ν : Measure (ℚ≥0 → Y))
    (hν : IsProjectiveLimit (α := fun _ => Y) ν (fun I => finiteLaw p 0 I x)) :
    ν = pathLaw p hcomp x :=
  hν.unique (pathLaw_finiteLaw p hcomp x)

end Reindex

section Markov

variable [StandardBorelSpace Y]
variable (p : ℚ≥0 → Kernel Y Y) [∀ t, IsMarkovKernel (p t)]
variable (hcomp : ∀ s t, p (s + t) = p t ∘ₖ p s)

theorem pathLaw_lintegral_rectangle (I : Finset ℚ≥0) {A : ℚ≥0 → Set Y}
    (hA : ∀ t, MeasurableSet (A t)) {g : Y → ℝ≥0∞} (hg : Measurable g)
    (x : Y) (hlast : I.sort.getLastD 0 ∈ I) :
    ∫⁻ w in rectangle I.sort A, g (w (I.sort.getLastD 0)) ∂pathLaw p hcomp x =
      iterated p 0 A g I.sort x := by
  let B : Set (I → Y) := Set.pi univ (fun t => A t)
  have hB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun t _ => hA t
  have hpre : I.restrict ⁻¹' B = rectangle I.sort A := by
    ext w
    simp only [B, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, rectangle,
      Set.mem_ofPred_eq, Finset.mem_sort]
    exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.property⟩
  let f (w : I → Y) := g (w ⟨_, hlast⟩)
  have hf : Measurable f := hg.comp (measurable_pi_apply _)
  have he := pathLaw_finiteLaw p hcomp x I
  change (pathLaw p hcomp x).map I.restrict = finiteLaw p 0 I x at he
  have h := congrArg (fun μ : Measure (I → Y) => ∫⁻ w in B, f w ∂μ) he
  rw [finiteLaw, Kernel.map_apply _ (Finset.measurable_restrict I),
    setLIntegral_map hB hf (Finset.measurable_restrict I),
    setLIntegral_map hB hf (Finset.measurable_restrict I), hpre] at h
  exact h.trans (grid_lintegral_rectangle p hA hg _ _ (Finset.sort_nodup _ _) x)

theorem pathLaw_rectangle (I : Finset ℚ≥0) {A : ℚ≥0 → Set Y}
    (hA : ∀ t, MeasurableSet (A t)) (x : Y) :
    pathLaw p hcomp x (rectangle I.sort A) = iterated p 0 A (fun _ => 1) I.sort x := by
  by_cases hI : I = ∅
  · subst I
    simp [rectangle, iterated]
  have hn : I.sort ≠ [] := by
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    intro hn
    have hm := (Finset.mem_sort (· ≤ ·)).mpr ht
    rw [hn] at hm
    exact List.not_mem_nil hm
  have hlast : I.sort.getLastD 0 ∈ I := (Finset.mem_sort (· ≤ ·)).mp (by
    cases h : I.sort with
    | nil => exact (hn h).elim
    | cons t ts => rw [List.getLastD_cons]; exact List.getLastD_mem_cons)
  simpa using pathLaw_lintegral_rectangle p hcomp I hA (g := fun _ => 1) measurable_const x hlast

theorem pathLaw_coordinate (x : Y) (t : ℚ≥0) :
    (pathLaw p hcomp x).map (fun w => w t) = p t x := by
  ext B hB
  let A : ℚ≥0 → Set Y := fun _ => B
  rw [Measure.map_apply (measurable_pi_apply t) hB]
  have he : (fun w : ℚ≥0 → Y => w t) ⁻¹' B = rectangle [t] A := by
    ext w
    simp [rectangle, A]
  rw [he]
  rw [← Finset.sort_singleton (r := (· ≤ ·)) t,
    pathLaw_rectangle p hcomp {t} (fun _ => hB) x]
  simp [iterated]

theorem pathLaw_start (hzero : p 0 = Kernel.id) (x : Y) :
    (pathLaw p hcomp x).map (fun w => w 0) = Measure.dirac x := by
  rw [pathLaw_coordinate p hcomp, hzero, Kernel.id_apply]

/-- The complete coordinate history up to a deterministic rational time. -/
def past (s : ℚ≥0) (w : ℚ≥0 → Y) : Set.Iic s → Y := fun i => w i

omit [StandardBorelSpace Y] in
theorem measurable_past (s : ℚ≥0) : Measurable (past (Y := Y) s) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

omit [StandardBorelSpace Y] [∀ t, IsMarkovKernel (p t)] in
private theorem iterated_append (A : ℚ≥0 → Set Y) (s t : ℚ≥0) (ts : List ℚ≥0) (x : Y) :
    iterated p s A (fun _ => 1) (ts ++ [t]) x =
      iterated p s A (fun y => p (t - ts.getLastD s) y (A t)) ts x := by
  induction ts generalizing s x with
  | nil => simp [iterated]
  | cons u ts ih =>
    simp only [List.cons_append, iterated, List.getLastD_cons]
    exact lintegral_congr fun y => ih u y

omit [StandardBorelSpace Y] [∀ t, IsMarkovKernel (p t)] in
private theorem iterated_congr_sets {A B : ℚ≥0 → Set Y} (g : Y → ℝ≥0∞)
    (s : ℚ≥0) (ts : List ℚ≥0) (h : ∀ t ∈ ts, A t = B t) (x : Y) :
    iterated p s A g ts x = iterated p s B g ts x := by
  induction ts generalizing s x with
  | nil => rfl
  | cons u ts ih =>
    simp only [iterated, h u (by simp)]
    exact lintegral_congr fun y => ih u (fun t ht => h t (List.mem_cons_of_mem _ ht)) y

omit [StandardBorelSpace Y] in
private theorem sort_insert_last (I : Finset ℚ≥0) {t : ℚ≥0}
    (h : ∀ u ∈ I, u < t) : (insert t I).sort = I.sort ++ [t] := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (insert t I).sortedLT_sort.pairwise
    (List.pairwise_append.mpr ⟨I.sortedLT_sort.pairwise, by simp, ?_⟩) ?_
  · intro u hu v hv
    simp only [List.mem_singleton] at hv
    exact hv ▸ h u ((Finset.mem_sort _).mp hu)
  · intro u
    simp [or_comm]

omit [StandardBorelSpace Y] in
private theorem last_at (I : Finset ℚ≥0) {s : ℚ≥0} (hs : s ∈ I)
    (hI : ∀ u ∈ I, u ≤ s) : I.sort.getLastD 0 = s := by
  have h : I = insert s (I.erase s) := (Finset.insert_erase hs).symm
  have hl : (I.erase s).sort ++ [s] = I.sort := by
    rw [← sort_insert_last _ (fun u hu => lt_of_le_of_ne
      (hI u (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu)), ← h]
  simp [← hl]

private def historyBox {T : Type*} (I : Finset T) (A : T → Set Y) : Set (T → Y) :=
  {w | ∀ i ∈ I, w i ∈ A i}

omit [StandardBorelSpace Y] in
private theorem measurableSet_historyBox {T : Type*} (I : Finset T)
    {A : T → Set Y} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (historyBox I A) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [historyBox]
  | insert i I _ ih =>
    convert ((measurable_pi_apply i) (hA i)).inter ih using 1
    ext w
    simp [historyBox]

private def historyBoxes (T : Type*) : Set (Set (T → Y)) :=
  {S | ∃ (I : Finset T) (A : T → Set Y), (∀ i, MeasurableSet (A i)) ∧ S = historyBox I A}

omit [StandardBorelSpace Y] in
private theorem historyBoxes_univ (T : Type*) : (univ : Set (T → Y)) ∈ historyBoxes T :=
  ⟨∅, fun _ => univ, fun _ => MeasurableSet.univ, by simp [historyBox]⟩

omit [StandardBorelSpace Y] in
private theorem historyBoxes_generate (T : Type*) :
    MeasurableSpace.generateFrom (historyBoxes (Y := Y) T) = MeasurableSpace.pi := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨I, A, hA, rfl⟩
    exact measurableSet_historyBox I hA
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i, B, hB, rfl⟩
    exact ⟨{i}, fun _ => B, fun _ => hB, by ext w; simp [historyBox]⟩

omit [StandardBorelSpace Y] in
private theorem historyBoxes_pi (T : Type*) : IsPiSystem (historyBoxes (Y := Y) T) := by
  classical
  rintro _ ⟨I, A, hA, rfl⟩ _ ⟨J, B, hB, rfl⟩ _
  let C (i : T) := (if i ∈ I then A i else univ) ∩ (if i ∈ J then B i else univ)
  have hC (i : T) : MeasurableSet (C i) :=
    (by split_ifs <;> first | exact hA i | exact MeasurableSet.univ :
      MeasurableSet (if i ∈ I then A i else univ)).inter
    (by split_ifs <;> first | exact hB i | exact MeasurableSet.univ :
      MeasurableSet (if i ∈ J then B i else univ))
  refine ⟨I ∪ J, C, hC, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, historyBox, Set.mem_ofPred_eq, C, Finset.mem_union]
  constructor
  · rintro ⟨ha,hb⟩ i _
    exact ⟨by split_ifs with hi; exact ha i hi; trivial,
      by split_ifs with hi; exact hb i hi; trivial⟩
  · intro h
    exact ⟨fun i hi => by simpa [hi] using (h i (Or.inl hi)).1,
      fun i hi => by simpa [hi] using (h i (Or.inr hi)).2⟩

/-- The ordinary Markov property in measure form. Restricting to a hit of B at t
and projecting onto the past gives the past law weighted by the transition
probability from its time-s coordinate. -/
theorem pathLaw_markov (x : Y) {s t : ℚ≥0} (hst : s < t)
    {B : Set Y} (hB : MeasurableSet B) :
    ((pathLaw p hcomp x).restrict ((fun w => w t) ⁻¹' B)).map (past s) =
      ((pathLaw p hcomp x).map (past s)).withDensity
        (fun v => p (t-s) (v ⟨s, Set.mem_Iic.mpr le_rfl⟩) B) := by
  classical
  let μ := ((pathLaw p hcomp x).restrict ((fun w => w t) ⁻¹' B)).map (past s)
  let ν := ((pathLaw p hcomp x).map (past s)).withDensity
    (fun v => p (t-s) (v ⟨s, Set.mem_Iic.mpr le_rfl⟩) B)
  have hμ : IsFiniteMeasure μ :=
    ((pathLaw p hcomp x).restrict ((fun w => w t) ⁻¹' B)).isFiniteMeasure_map _
  suffices h : ∀ S ∈ historyBoxes (Y := Y) (Set.Iic s), μ S = ν S from
    ext_of_generate_finite _ (historyBoxes_generate (Set.Iic s)).symm
      (historyBoxes_pi (Set.Iic s)) h (h univ (historyBoxes_univ (Set.Iic s)))
  rintro _ ⟨J, A, hA, rfl⟩
  dsimp only [μ, ν]
  let e : Set.Iic s ↪ ℚ≥0 := ⟨Subtype.val, Subtype.val_injective⟩
  let I := insert s (J.map e)
  let C (u : ℚ≥0) := if h : u ≤ s then
    if (⟨u,h⟩ : Set.Iic s) ∈ J then A ⟨u,h⟩ else univ else univ
  have hC (u : ℚ≥0) : MeasurableSet (C u) := by
    dsimp [C]
    split_ifs <;> first | exact hA _ | exact MeasurableSet.univ
  have hs : s ∈ I := Finset.mem_insert_self _ _
  have hI (u : ℚ≥0) (hu : u ∈ I) : u ≤ s := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact le_rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      exact i.property
  have hlast := last_at I hs hI
  have hpre : past s ⁻¹' historyBox J A = rectangle I.sort C := by
    ext w
    simp only [Set.mem_preimage, historyBox, Set.mem_ofPred_eq, rectangle, Finset.mem_sort]
    constructor
    · intro hw u hu
      dsimp [C]
      rw [dite_eq_left (hI u hu)]
      split_ifs with hj
      · exact hw _ hj
      · trivial
    · intro hw i hi
      have hu : i.val ∈ I := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      have hi' : i.val ≤ s := Set.mem_Iic.mp i.property
      simpa [C, hi', hi, past] using hw i.val hu
  have ht (u : ℚ≥0) (hu : u ∈ I) : u < t := (hI u hu).trans_lt hst
  let D := Function.update C t B
  have hD (u : ℚ≥0) : MeasurableSet (D u) := by
    by_cases he : u = t
    · subst u; simpa [D] using hB
    · simpa [D, Function.update_of_ne he] using hC u
  have hHit : rectangle I.sort C ∩ ((fun w : ℚ≥0 → Y => w t) ⁻¹' B) =
      rectangle (insert t I).sort D := by
    ext w
    simp only [Set.mem_inter_iff, rectangle, Set.mem_ofPred_eq, Finset.mem_sort, Set.mem_preimage]
    constructor
    · rintro ⟨hc,hb⟩ u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simpa [D] using hb
      · simpa [D, Function.update_of_ne (ht u hu).ne] using hc u hu
    · intro h
      constructor
      · intro u hu
        have hm := h u (Finset.mem_insert_of_mem hu)
        simpa [D, Function.update_of_ne (ht u hu).ne] using hm
      · simpa [D] using h t (Finset.mem_insert_self _ _)
  have hg : Measurable (fun v : Set.Iic s → Y => p (t-s) (v ⟨s, Set.mem_Iic.mpr le_rfl⟩) B) :=
    (Kernel.measurable_coe _ hB).comp (measurable_pi_apply _)
  have hm := measurableSet_historyBox J hA
  rw [Measure.map_apply (measurable_past s) hm, Measure.restrict_apply ((measurable_past s) hm),
    withDensity_apply _ hm, setLIntegral_map hm hg (measurable_past s), hpre, hHit,
    pathLaw_rectangle p hcomp _ hD x]
  change iterated p 0 D (fun _ => 1) (insert t I).sort x =
    ∫⁻ w in rectangle I.sort C, p (t-s) (w s) B ∂pathLaw p hcomp x
  rw [show (fun w : ℚ≥0 → Y => p (t - s) (w s) B) =
      (fun w => p (t - s) (w (I.sort.getLastD 0)) B) from by rw [hlast],
    pathLaw_lintegral_rectangle p hcomp I hC (Kernel.measurable_coe _ hB) x (hlast ▸ hs),
    sort_insert_last _ ht, iterated_append, hlast]
  simp only [D, Function.update_self]
  exact iterated_congr_sets p _ _ _ (fun u hu =>
    Function.update_of_ne (ht u ((Finset.mem_sort _).mp hu)).ne _ _) x

/-- Event-integral form of the ordinary Markov property for the natural
filtration on rational paths. -/
theorem pathLaw_markov_on (x : Y) {s t : ℚ≥0} (hst : s < t)
    {B : Set Y} (hB : MeasurableSet B) {A : Set (Set.Iic s → Y)} (hA : MeasurableSet A) :
    pathLaw p hcomp x (past s ⁻¹' A ∩ ((fun w => w t) ⁻¹' B)) =
      ∫⁻ w in past s ⁻¹' A, p (t-s) (w s) B ∂pathLaw p hcomp x := by
  have h := congrArg (fun μ : Measure (Set.Iic s → Y) => μ A)
    (pathLaw_markov p hcomp x hst hB)
  have hg : Measurable (fun v : Set.Iic s → Y => p (t-s) (v ⟨s, Set.mem_Iic.mpr le_rfl⟩) B) :=
    (Kernel.measurable_coe _ hB).comp (measurable_pi_apply _)
  rw [Measure.map_apply (measurable_past s) hA, Measure.restrict_apply ((measurable_past s) hA),
    withDensity_apply _ hA, setLIntegral_map hA hg (measurable_past s)] at h
  exact h

end Markov

section Cemetery

/-- An optional state, with `none` the added absorbing point. The type synonym
keeps this measurable-space choice local to cemetery constructions. -/
def Cemetery (Y : Type*) := Option Y

private def cemeteryEquiv (Y : Type*) : Cemetery Y ≃ Y ⊕ Unit :=
  (Equiv.optionEquivSumPUnit.{0} Y).trans (Equiv.sumCongr (Equiv.refl Y) (Equiv.ofUnique PUnit Unit))

instance cemeteryMeasurableSpace : MeasurableSpace (Cemetery Y) :=
  MeasurableSpace.comap (cemeteryEquiv Y) inferInstance

private def cemeteryMeasurableEquiv : Cemetery Y ≃ᵐ Y ⊕ Unit where
  toEquiv := cemeteryEquiv Y
  measurable_toFun := Measurable.of_comap_le le_rfl
  measurable_invFun := by
    apply Measurable.of_comap_le
    change (MeasurableSpace.comap (cemeteryEquiv Y) inferInstance).comap
      (cemeteryEquiv Y).symm ≤ _
    rw [MeasurableSpace.comap_comp, Equiv.self_comp_symm, MeasurableSpace.comap_id]

def live (y : Y) : Cemetery Y := some y

def dead : Cemetery Y := none

theorem measurable_live : Measurable (live (Y := Y)) :=
  cemeteryMeasurableEquiv.symm.measurable.comp measurable_inl

omit [MeasurableSpace Y] in
private theorem live_injective : Function.Injective (live (Y := Y)) :=
  Option.some_injective Y

omit [MeasurableSpace Y] in
private theorem live_ne_dead (y : Y) : live y ≠ dead := by
  change (some y : Option Y) ≠ none
  simp

theorem measurableSet_live_image {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet (live '' B) := by
  have he : live '' B = cemeteryMeasurableEquiv.symm '' (Sum.inl '' B) := by
    rw [Set.image_image]
    rfl
  rw [he]
  exact cemeteryMeasurableEquiv.symm.measurableEmbedding.measurableSet_image.mpr hB.inl_image

private def completedRow (K : Kernel Y Y) : Cemetery Y → Measure (Cemetery Y)
  | some x => (K x).map live + (1 - K x univ) • Measure.dirac dead
  | none => Measure.dirac dead

private theorem measurable_completedRow (K : Kernel Y Y) : Measurable (completedRow K) := by
  apply cemeteryMeasurableEquiv.symm.measurable_comp_iff.mp
  apply _root_.measurable_fun_sum
  · change Measurable (fun x => (K x).map live + (1 - K x univ) • Measure.dirac dead)
    have hm : Measurable (fun x => (K x).map live) := by
      have he : (fun x => (K x).map live) = ⇑(K.map live) :=
        funext fun x => (Kernel.map_apply _ measurable_live x).symm
      rw [he]
      exact Kernel.measurable _
    exact hm.add ((measurable_const.sub (Kernel.measurable_coe _ MeasurableSet.univ)).smul_measure _)
  · exact measurable_const

/-- Adding an isolated point preserves the standard Borel property. -/
instance cemeteryStandardBorelSpace [StandardBorelSpace Y] : StandardBorelSpace (Cemetery Y) := by
  obtain ⟨τ, hb, hp⟩ := StandardBorelSpace.polish (α := Y)
  let _ : TopologicalSpace Y := τ
  let U := Y ⊕ Unit
  have hsB : BorelSpace U := by
    constructor
    apply le_antisymm
    · intro S hS
      have hparts := measurableSet_sum_iff.mp hS
      have he : S = (Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S)) := by
        ext z
        constructor
        · intro hz
          cases z with
          | inl x => exact Or.inl ⟨x, hz, rfl⟩
          | inr x => exact Or.inr ⟨x, hz, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact hx
          · exact hx
      rw [he]
      let _ : MeasurableSpace U := borel U
      let _ : BorelSpace U := ⟨rfl⟩
      have hi : MeasurableEmbedding (Sum.inl : Y → U) :=
        Topology.IsOpenEmbedding.inl.measurableEmbedding
      have hj : MeasurableEmbedding (Sum.inr : Unit → U) :=
        Topology.IsOpenEmbedding.inr.measurableEmbedding
      exact (hi.measurableSet_image.mpr hparts.1).union (hj.measurableSet_image.mpr hparts.2)
    · apply MeasurableSpace.generateFrom_le
      intro S hS
      have hparts := isOpen_sum_iff.mp hS
      exact measurableSet_sum_iff.mpr ⟨hparts.1.measurableSet, hparts.2.measurableSet⟩
  have hsP : PolishSpace U := inferInstance
  let e := cemeteryEquiv Y
  let τ' : TopologicalSpace (Cemetery Y) := TopologicalSpace.induced e inferInstance
  refine ⟨τ', ⟨?_⟩, e.polishSpace_induced⟩
  change (inferInstance : MeasurableSpace U).comap e = @borel _ τ'
  rw [hsB.measurable_eq, borel_comap]

/-- Complete a subprobability row with its missing mass at the cemetery. -/
def complete (K : Kernel Y Y) : Kernel (Cemetery Y) (Cemetery Y) :=
  ⟨completedRow K, measurable_completedRow K⟩

@[simp]
theorem complete_dead (K : Kernel Y Y) : complete K dead = Measure.dirac dead :=
  rfl

theorem complete_live_row (K : Kernel Y Y) (x : Y) :
    complete K (live x) = (K x).map live + (1 - K x univ) • Measure.dirac dead :=
  rfl

theorem complete_live_apply (K : Kernel Y Y) (x : Y) {B : Set Y} (hB : MeasurableSet B) :
    complete K (live x) (live '' B) = K x B := by
  have hm := measurableSet_live_image hB
  have hd : dead ∉ live '' B := by
    rintro ⟨y, _, he⟩
    exact live_ne_dead y he
  rw [complete_live_row, Measure.add_apply, Measure.map_apply measurable_live hm,
    Measure.smul_apply, Measure.dirac_apply' _ hm, indicator_of_notMem hd, smul_zero, add_zero,
    Set.preimage_image_eq _ live_injective]

theorem complete_isMarkovKernel (K : Kernel Y Y) (hK : ∀ x, K x univ ≤ 1) :
    IsMarkovKernel (complete K) := by
  constructor
  intro z
  cases z with
  | none => exact Measure.dirac.isProbabilityMeasure
  | some x =>
    constructor
    rw [show (some x : Cemetery Y) = live x from rfl, complete_live_row, Measure.add_apply,
      Measure.map_apply measurable_live MeasurableSet.univ, Set.preimage_univ, Measure.smul_apply,
      show Measure.dirac (dead (Y := Y)) univ = 1 from measure_univ, smul_eq_mul,
      mul_one, add_comm, tsub_add_cancel_of_le (hK x)]

private theorem eq_of_live_apply {μ ν : Measure (Cemetery Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ B : Set Y, MeasurableSet B → μ (live '' B) = ν (live '' B)) : μ = ν := by
  have aux (S : Set (Cemetery Y)) (hs : MeasurableSet S) (hd : dead ∉ S) : μ S = ν S := by
    have he : S = live '' (live ⁻¹' S) := by
      ext z
      cases z with
      | none =>
        change dead ∈ S ↔ dead ∈ live '' (live ⁻¹' S)
        simp [hd, show dead ∉ live '' (live ⁻¹' S) from by
          rintro ⟨y, _, hy⟩; exact live_ne_dead y hy]
      | some x =>
        change live x ∈ S ↔ live x ∈ live '' (live ⁻¹' S)
        constructor
        · intro hx; exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, he⟩
          exact live_injective he ▸ hy
    conv => lhs; rw [he]
    conv => rhs; rw [he]
    exact h _ (measurable_live hs)
  ext S hs
  by_cases hd : dead ∈ S
  · have he := aux Sᶜ hs.compl (by simpa using hd)
    rw [← compl_compl S, measure_compl hs.compl (measure_ne_top _ _),
      measure_compl hs.compl (measure_ne_top _ _), he, measure_univ, measure_univ]
  · exact aux S hs hd

theorem complete_id : complete (Kernel.id : Kernel Y Y) = Kernel.id := by
  ext z A hA
  cases z with
  | none => rw [show (none : Cemetery Y) = dead from rfl, complete_dead, Kernel.id_apply]
  | some x =>
    rw [show (some x : Cemetery Y) = live x from rfl, complete_live_row, Kernel.id_apply,
      Kernel.id_apply, measure_univ, tsub_self, zero_smul, add_zero,
      Measure.map_dirac' measurable_live]

theorem complete_comp (K L : Kernel Y Y)
    (hK : ∀ x, K x univ ≤ 1) (hL : ∀ x, L x univ ≤ 1) :
    complete (L ∘ₖ K) = complete L ∘ₖ complete K := by
  let _ := complete_isMarkovKernel K hK
  let _ := complete_isMarkovKernel L hL
  let _ := complete_isMarkovKernel (L ∘ₖ K) fun x => by
    rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    exact (lintegral_mono hL).trans (by simpa using hK x)
  apply Kernel.ext
  intro z
  apply eq_of_live_apply
  intro B hB
  have hm := measurableSet_live_image hB
  have hd : dead ∉ live '' B := by
    rintro ⟨y, _, he⟩
    exact live_ne_dead y he
  have hzero : complete L dead (live '' B) = 0 := by
    rw [complete_dead, Measure.dirac_apply' _ hm, indicator_of_notMem hd]
  have hf := Kernel.measurable_coe (complete L) hm
  cases z with
  | none =>
    change complete (L ∘ₖ K) dead (live '' B) = (complete L ∘ₖ complete K) dead (live '' B)
    rw [Kernel.comp_apply' _ _ _ hm,
      complete_dead (L ∘ₖ K), complete_dead K, lintegral_dirac' _ hf, hzero,
      Measure.dirac_apply' _ hm, indicator_of_notMem hd]
  | some x =>
    change complete (L ∘ₖ K) (live x) (live '' B) =
      (complete L ∘ₖ complete K) (live x) (live '' B)
    rw [complete_live_apply _ _ hB, Kernel.comp_apply' _ _ _ hm, complete_live_row,
      lintegral_add_measure, lintegral_map hf measurable_live, lintegral_smul_measure,
      lintegral_dirac' _ hf, hzero, smul_zero, add_zero, Kernel.comp_apply' _ _ _ hB]
    exact lintegral_congr fun y => (complete_live_apply L y hB).symm

theorem complete_family_comp (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1)
    (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s) (s t : ℚ≥0) :
    complete (p (s+t)) = complete (p t) ∘ₖ complete (p s) := by
  rw [hcomp, complete_comp _ _ (hle s) (hle t)]

/-- Rational path law for a family with subprobability rows, after adjoining
the absorbing cemetery. -/
def completedPathLaw [StandardBorelSpace Y] (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1)
    (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s) :
    Kernel (Cemetery Y) (ℚ≥0 → Cemetery Y) :=
  let _ : ∀ t, IsMarkovKernel (complete (p t)) := fun t => complete_isMarkovKernel _ (hle t)
  pathLaw (fun t => complete (p t)) (complete_family_comp p hle hcomp)

instance completedPathLaw_isMarkovKernel [StandardBorelSpace Y] (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1)
    (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s) :
    IsMarkovKernel (completedPathLaw p hle hcomp) := by
  unfold completedPathLaw
  infer_instance

theorem completedPathLaw_start [StandardBorelSpace Y] (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1) (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s)
    (hzero : p 0 = Kernel.id) (x : Cemetery Y) :
    (completedPathLaw p hle hcomp x).map (fun w => w 0) = Measure.dirac x := by
  let _ : ∀ t, IsMarkovKernel (complete (p t)) := fun t => complete_isMarkovKernel _ (hle t)
  exact pathLaw_start (fun t => complete (p t)) (complete_family_comp p hle hcomp)
    (by rw [hzero, complete_id]) x

theorem completedPathLaw_finiteLaw [StandardBorelSpace Y] (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1) (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s)
    (x : Cemetery Y) :
    IsProjectiveLimit (α := fun _ => Cemetery Y) (completedPathLaw p hle hcomp x)
      (fun I => finiteLaw (fun t => complete (p t)) 0 I x) := by
  let _ : ∀ t, IsMarkovKernel (complete (p t)) := fun t => complete_isMarkovKernel _ (hle t)
  exact pathLaw_finiteLaw (fun t => complete (p t)) (complete_family_comp p hle hcomp) x

theorem completedPathLaw_markov [StandardBorelSpace Y] (p : ℚ≥0 → Kernel Y Y)
    (hle : ∀ t x, p t x univ ≤ 1) (hcomp : ∀ s t, p (s+t) = p t ∘ₖ p s)
    (x : Cemetery Y) {s t : ℚ≥0} (hst : s < t)
    {B : Set (Cemetery Y)} (hB : MeasurableSet B)
    {A : Set (Set.Iic s → Cemetery Y)} (hA : MeasurableSet A) :
    completedPathLaw p hle hcomp x (past s ⁻¹' A ∩ ((fun w => w t) ⁻¹' B)) =
      ∫⁻ w in past s ⁻¹' A, complete (p (t-s)) (w s) B ∂completedPathLaw p hle hcomp x := by
  let _ : ∀ t, IsMarkovKernel (complete (p t)) := fun t => complete_isMarkovKernel _ (hle t)
  exact pathLaw_markov_on (fun t => complete (p t)) (complete_family_comp p hle hcomp) x hst hB hA

end Cemetery

end Ginibre.Dirichlet.RationalPathLaw
