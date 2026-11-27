import Ginibre.Dirichlet.ProperAssociation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Nonnegative L² transition tests and reversibility of continuous path segments. -/

noncomputable section
namespace Ginibre.Dirichlet.DiffusionReversal

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

section Rows
variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} [IsFiniteMeasure m] (G : ClosedForm (Lp ℝ 2 m) D)

/-- The actual extended row integral is finite quasi-everywhere. Its real value
is a quasi-continuous representative, even for an unbounded nonnegative L² test. -/
theorem posRows (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (t : ℝ≥0) (ht : 0 < t) (K : Kernel X X) [IsFiniteKernel K]
    (hK : G.RepresentsQC (G.semigroup t) K)
    (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (h : MemLp f 2 m) :
    let I := fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂K x
    G.cap {x | I x = ⊤} = 0 ∧ G.IsQRep (G.semigroup t (h.toLp f)) (fun x => (I x).toReal) := by
  let a (n : ℕ) (x : X) := min (f x) n
  have ha n : Measurable (a n) := hf.min measurable_const
  have hpos n x : 0 ≤ a n x := le_min (hf₀ x) n.cast_nonneg
  have hb n x : |a n x| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (hpos n x)]
    exact min_le_right _ _
  have hp n : MemLp (a n) 2 m :=
    MemLp.of_bound (ha n).aestronglyMeasurable n (.of_forall (hb n))
  have hpt x : Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨k, hk⟩ := exists_nat_ge (f x)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (min_eq_left (hk.trans (Nat.cast_le.mpr hn))).symm
  have hLp : Tendsto (fun n => (hp n).toLp (a n)) atTop (𝓝 (h.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a hp f h]
    apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (hp n).aestronglyMeasurable) h _ (.of_forall hpt)
    apply (unifIntegrable_const (ι := ℕ) (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (by norm_num) h).ae_mono (fun n => (hp n).aestronglyMeasurable)
    intro n
    exact .of_forall fun x => by
      rw [enorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hpos n x), abs_of_nonneg (hf₀ x)]
      exact min_le_left _ _
  obtain ⟨U, hU, _⟩ := G.semigroup_smoothing t ht
  rw [← hU] at hK ⊢
  have hr n := hK (a n) (ha n) ⟨n, hb n⟩ (hp n)
  obtain ⟨g, hg⟩ := G.exists_qrep hD hreg.1 (U (h.toLp f))
  obtain ⟨k, hk, hexc⟩ := G.exists_qe_tendsto_subseq hD ((U.continuous.tendsto _).comp hLp)
    (fun n => (hr n).2.1) hg.2.1 (fun n => (hr n).2.2) hg.2.2
  let I (x : X) := ∫⁻ y, ENNReal.ofReal (f y) ∂K x
  have hrow x : Tendsto (fun n => ENNReal.ofReal (ClosedForm.act K (a n) x)) atTop (𝓝 (I x)) := by
    have he n : ENNReal.ofReal (ClosedForm.act K (a n) x) =
        ∫⁻ y, ENNReal.ofReal (a n y) ∂K x :=
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (ha n).aestronglyMeasurable n (.of_forall (hb n))) (.of_forall (hpos n))
    simp_rw [he]
    exact lintegral_tendsto_of_tendsto_of_monotone (fun n => (ha n).ennreal_ofReal.aemeasurable)
      (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))
      (.of_forall fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpt y))
  let A := {x | ¬ Tendsto (fun j => ClosedForm.act K (a (k j)) x) atTop (𝓝 (g x))}
  have hid {x} (hx : x ∉ A) : I x = ENNReal.ofReal (g x) :=
    tendsto_nhds_unique ((hrow x).comp hk.tendsto_atTop)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (not_not.mp hx))
  refine ⟨le_antisymm ((G.cap_mono (show {x | I x = ⊤} ⊆ A from ?_)).trans hexc.le) bot_le,
    ClosedForm.IsQRep.congr_of_cap_eq_zero G hD hexc hg ?_ ?_⟩
  · intro x htop
    by_contra hx
    exact ENNReal.ofReal_ne_top ((hid hx).symm.trans htop)
  · exact (hf.ennreal_ofReal.lintegral_kernel).ennreal_toReal
  · intro x hx
    change g x = (I x).toReal
    have hgpos : 0 ≤ g x := ge_of_tendsto' (not_not.mp hx)
      (fun j => integral_nonneg (hpos (k j)))
    rw [hid hx, ENNReal.toReal_ofReal hgpos]

/-- Positive-time rows of the derived compact transitions, for the same
realization as the bounded-test proper-association theorem. -/
theorem realization_posRows [TopologicalSpace.MetrizableSpace X]
    {J : G.AnalyticKernels} {N : Set X} {reg : ClosedForm.KernelRegularity.Data G J N}
    {S : RationalSkeleton.Skeleton G J reg} (R : Ginibre.Dyn.GinMarkovProcess.Realization G J reg S)
    (hD : G.IsDirichlet) (hreg : G.RegularOnCompact) (t : ℝ≥0) (ht : 0 < t)
    (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (h : MemLp f 2 m) :
    let I := fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂(R.transition t x)
    G.cap {x | I x = ⊤} = 0 ∧ G.IsQRep (G.semigroup t (h.toLp f)) (fun x => (I x).toReal) :=
  posRows G hD hreg t ht (R.transition t)
    (ProperAssociation.transition_representsQC R hD hreg t ht) f hf hf₀ h
end Rows

section Paths
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev Path (X : Type*) [TopologicalSpace X] := C(ℝ≥0, X)

/-- Time translation of a continuous trajectory. -/
def shift (t : ℝ≥0) (w : Path X) : Path X :=
  ⟨fun s => w (t+s), w.continuous.comp (continuous_const.add continuous_id)⟩

/-- The forward segment on the closed time interval. -/
def seg (T : ℝ≥0) (w : Path X) : C(Icc (0:ℝ≥0) T, X) :=
  ⟨fun s => w s.val, w.continuous.comp continuous_subtype_val⟩

/-- The same segment, traversed in the opposite direction. -/
def revSeg (T : ℝ≥0) (w : Path X) : C(Icc (0:ℝ≥0) T, X) :=
  ⟨fun s => w (T-s.val), w.continuous.comp (continuous_const.sub continuous_subtype_val)⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem measurable_shift (t : ℝ≥0) : Measurable (shift (X := X) t) :=
  (ContinuousMap.continuous_precomp
    (⟨fun s => t+s, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable

omit [MeasurableSpace X] [BorelSpace X] in
theorem measurable_seg (T : ℝ≥0) : Measurable (seg (X := X) T) :=
  (ContinuousMap.continuous_precomp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (0:ℝ≥0) T, ℝ≥0))).measurable

omit [MeasurableSpace X] [BorelSpace X] in
theorem measurable_revSeg (T : ℝ≥0) : Measurable (revSeg (X := X) T) :=
  (ContinuousMap.continuous_precomp
    (⟨fun s => T-s.val, continuous_const.sub continuous_subtype_val⟩ : C(Icc (0:ℝ≥0) T, ℝ≥0))).measurable

variable (P : Kernel X (Path X)) [IsMarkovKernel P] {m : Measure X} [IsFiniteMeasure m]

/-- The row identity for the shifted whole future with no past restriction. -/
def ShiftLaw (m : Measure X) : Prop := ∀ t : ℝ≥0, ∀ C : Set (Path X), MeasurableSet C →
  ∀ᵐ x ∂m, P x (shift t ⁻¹' C) = ∫⁻ w, P (w t) C ∂P x

private abbrev row (t : ℝ≥0) := P.map (fun w : Path X => w t)

/-- Move the splitting time between two path events using detailed balance. -/
private theorem move_split (hM : ShiftLaw P m)
    (hs : ∀ t, (m ⊗ₘ row P t).map Prod.swap = m ⊗ₘ row P t)
    (t : ℝ≥0) {A B : Set (Path X)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, P x A * P x (shift t ⁻¹' B) ∂m =
      ∫⁻ x, P x (shift t ⁻¹' A) * P x B ∂m := by
  let k := row P t
  let M := m ⊗ₘ k
  have hrow {C : Set (Path X)} (hC : MeasurableSet C) :
      ∀ᵐ x ∂m, P x (shift t ⁻¹' C) = ∫⁻ y, P y C ∂k x := by
    filter_upwards [hM t C hC] with x hx
    rw [hx, show k x = (P x).map (fun w => w t) from Kernel.map_apply _ (ContinuousMap.measurable_eval t) x,
      lintegral_map (P.measurable_coe hC) (ContinuousMap.measurable_eval t)]
  let f (z : X × X) := P z.1 A * P z.2 B
  have hf : Measurable f := ((P.measurable_coe hA).comp measurable_fst).mul
    ((P.measurable_coe hB).comp measurable_snd)
  calc
    _ = ∫⁻ z, f z ∂M := by
      rw [Measure.lintegral_compProd hf]
      apply lintegral_congr_ae
      filter_upwards [hrow hB] with x hx
      simp [f, lintegral_const_mul _ (P.measurable_coe hB), hx]
    _ = ∫⁻ z, f z.swap ∂M := by
      conv_lhs => rw [← show M.map Prod.swap = M from hs t]
      exact lintegral_map hf measurable_swap
    _ = _ := by
      change (∫⁻ z, (f ∘ Prod.swap) z ∂m ⊗ₘ k) = _
      rw [Measure.lintegral_compProd (hf.comp measurable_swap)]
      apply lintegral_congr_ae
      filter_upwards [hrow hA] with x hx
      simp [f, lintegral_mul_const _ (P.measurable_coe hA), hx]

private def cyl {ι : Type*} (I : Finset ι) (time : ι → ℝ≥0) (B : ι → Set X) : Set (Path X) :=
  {w | ∀ r ∈ I, w (time r) ∈ B r}

private theorem measurable_cyl {ι : Type*} (I : Finset ι) (time : ι → ℝ≥0) {B : ι → Set X}
    (hB : ∀ r, MeasurableSet (B r)) : MeasurableSet (cyl I time B) := by
  classical
  have : cyl I time B = ⋂ r : I, (fun w : Path X => w (time r.val)) ⁻¹' B r.val := by
    ext w
    simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun r => ContinuousMap.measurable_eval _ (hB r.val)

omit [BorelSpace X] [IsMarkovKernel P] in
/-- Under a normal row the observation at zero is a deterministic factor. -/
private theorem normal_factor {x : X} (hx : ∀ᵐ w ∂P x, w 0 = x) (B : Set X)
    (A C : Set (Path X)) :
    P x A * P x ((fun w : Path X => w 0) ⁻¹' B ∩ C) =
      P x (A ∩ (fun w : Path X => w 0) ⁻¹' B) * P x C := by
  classical
  by_cases h : x ∈ B
  · have h₁ : ((fun w : Path X => w 0) ⁻¹' B ∩ C) =ᵐ[P x] C := by
      filter_upwards [hx] with w hw
      simp [hw, h]
    have h₂ : (A ∩ (fun w : Path X => w 0) ⁻¹' B) =ᵐ[P x] A := by
      filter_upwards [hx] with w hw
      simp [hw, h]
    rw [measure_congr h₁, measure_congr h₂]
  · have h₁ : ((fun w : Path X => w 0) ⁻¹' B ∩ C) =ᵐ[P x] ∅ := by
      filter_upwards [hx] with w hw
      simp [hw, h]
    have h₂ : (A ∩ (fun w : Path X => w 0) ⁻¹' B) =ᵐ[P x] ∅ := by
      filter_upwards [hx] with w hw
      simp [hw, h]
    simp [measure_congr h₁, measure_congr h₂]

/-- At the cut b the observations before b have been accumulated in A.
Consume the earliest remaining observation and move the cut there. -/
private theorem cylinder_sweep (hM : ShiftLaw P m)
    (hs : ∀ t, (m ⊗ₘ row P t).map Prod.swap = m ⊗ₘ row P t)
    (hnorm : ∀ᵐ x ∂m, ∀ᵐ w ∂P x, w 0 = x)
    (T : ℝ≥0) (I : Finset (Icc (0:ℝ≥0) T)) (B : Icc (0:ℝ≥0) T → Set X)
    (hB : ∀ r, MeasurableSet (B r)) (b : ℝ≥0) (hb : b ≤ T)
    (hbI : ∀ r ∈ I, b ≤ r.val) (A : Set (Path X)) (hA : MeasurableSet A) :
    ∫⁻ x, P x A * P x (cyl I (fun r => r.val-b) B) ∂m =
      ∫⁻ x, P x (shift (T-b) ⁻¹' A ∩ cyl I (fun r => T-r.val) B) ∂m := by
  classical
  revert b A
  refine Finset.strongInductionOn I ?_
  intro I ih b hb hbI A hA
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simpa [cyl] using move_split P hM hs (T-b) hA MeasurableSet.univ
  let r := I.min' hn
  have hr : r ∈ I := I.min'_mem hn
  have hrj (j) (hj : j ∈ I) : r.val ≤ j.val := I.min'_le j hj
  let d := r.val-b
  let C := cyl (I.erase r) (fun j => j.val-r.val) B
  let E := (fun w : Path X => w 0) ⁻¹' B r
  let A' := shift d ⁻¹' A ∩ E
  have hC : MeasurableSet C := measurable_cyl _ _ hB
  have hE : MeasurableSet E := ContinuousMap.measurable_eval _ (hB r)
  have hA' : MeasurableSet A' := (measurable_shift d hA).inter hE
  have hfront : cyl I (fun j => j.val-b) B = shift d ⁻¹' (E ∩ C) := by
    ext w
    change (∀ j ∈ I, w (j.val-b) ∈ B j) ↔
      w (d+0) ∈ B r ∧ ∀ j ∈ I.erase r, w (d+(j.val-r.val)) ∈ B j
    have ht j (hj : j ∈ I) : d+(j.val-r.val) = j.val-b := by
      rw [add_comm, tsub_add_tsub_cancel (hrj j hj) (hbI r hr)]
    simp only [add_zero]
    constructor
    · intro hw
      exact ⟨hw r hr, fun j hj => ht j (Finset.mem_of_mem_erase hj) ▸ hw j (Finset.mem_of_mem_erase hj)⟩
    · rintro ⟨hw, htail⟩ j hj
      rcases eq_or_ne j r with rfl | hne
      · exact hw
      · rw [← ht j hj]
        exact htail j (Finset.mem_erase.mpr ⟨hne,hj⟩)
  have hback : shift (T-r.val) ⁻¹' A' ∩ cyl (I.erase r) (fun j => T-j.val) B =
      shift (T-b) ⁻¹' A ∩ cyl I (fun j => T-j.val) B := by
    ext w
    change ((shift d (shift (T-r.val) w) ∈ A ∧ w ((T-r.val)+0) ∈ B r) ∧
      ∀ j ∈ I.erase r, w (T-j.val) ∈ B j) ↔
      (shift (T-b) w ∈ A ∧ ∀ j ∈ I, w (T-j.val) ∈ B j)
    have ht : shift d (shift (T-r.val) w) = shift (T-b) w := by
      ext s
      change w ((T-r.val)+(d+s)) = w ((T-b)+s)
      rw [← add_assoc, show T-r.val+d = T-b from tsub_add_tsub_cancel r.property.2 (hbI r hr)]
    simp only [ht, add_zero]
    constructor
    · rintro ⟨⟨ha,hfirst⟩,htail⟩
      refine ⟨ha,fun j hj => ?_⟩
      rcases eq_or_ne j r with rfl | hne
      · exact hfirst
      · exact htail j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    · rintro ⟨ha,hall⟩
      exact ⟨⟨ha,hall r hr⟩, fun j hj => hall j (Finset.mem_of_mem_erase hj)⟩
  rw [hfront, move_split P hM hs d hA (hE.inter hC), ← hback]
  refine Eq.trans (lintegral_congr_ae ?_) (ih (I.erase r) (Finset.erase_ssubset hr)
    r.val r.property.2 (fun j hj => hrj j (Finset.mem_of_mem_erase hj)) A' hA')
  filter_upwards [hnorm] with x hx
  exact normal_factor P hx (B r) _ C

/-- Detailed balance at each lag gives equality of the two finite-segment
path laws, including both endpoints. The only Markov identity needed is the
ordinary deterministic-time whole-future identity with unrestricted past. -/
theorem segment_reversal [SecondCountableTopology X] [RegularSpace X]
    (hnorm : ∀ᵐ x ∂m, ∀ᵐ w ∂P x, w 0 = x) (hM : ShiftLaw P m)
    (hs : ∀ t : ℝ≥0, (m ⊗ₘ P.map (fun w : Path X => w t)).map Prod.swap =
      m ⊗ₘ P.map (fun w : Path X => w t)) (T : ℝ≥0) :
    (m.bind P).map (revSeg T) = (m.bind P).map (seg T) := by
  classical
  let ι := Icc (0:ℝ≥0) T
  let val : C(ι,X) → (ι → X) := fun w => w
  let pre := fun B : Set (ι → X) => val ⁻¹' B
  let family := squareCylinders (fun _ : ι => {B : Set X | MeasurableSet B})
  have hgen : (inferInstance : MeasurableSpace C(ι,X)) =
      MeasurableSpace.generateFrom (pre '' family) := by
    have he : (inferInstance : MeasurableSpace C(ι,X)) = MeasurableSpace.comap val .pi := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    rw [he, ← generateFrom_squareCylinders (α := fun _ : ι => X), MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem family := isPiSystem_squareCylinders (fun _ _ h _ h' _ => h.inter h')
    (fun _ => MeasurableSet.univ)
  have hpre : IsPiSystem (pre '' family) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
    exact ⟨A ∩ B, hpi A hA B hB ((h.image val).mono (by rintro _ ⟨w, hw, rfl⟩; exact hw)), rfl⟩
  refine ext_of_generate_finite _ hgen hpre ?_ (by simp [Measure.map_apply, measurable_seg,
    measurable_revSeg])
  rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
  have hB' (r : ι) : MeasurableSet (B r) := hB r (mem_univ r)
  have hC : MeasurableSet (pre ((I : Set ι).pi B)) :=
    ((Measurable.of_eval fun i => ContinuousMap.measurable_eval i) :
      Measurable val) (MeasurableSet.pi I.countable_toSet (fun i _ => hB' i))
  rw [Measure.map_apply (measurable_revSeg T) hC, Measure.map_apply (measurable_seg T) hC,
    Measure.bind_apply (measurable_revSeg T hC) P.aemeasurable,
    Measure.bind_apply (measurable_seg T hC) P.aemeasurable]
  change (∫⁻ x, P x (cyl I (fun r => T-r.val) B) ∂m) =
    ∫⁻ x, P x (cyl I (fun r => r.val) B) ∂m
  simpa using (cylinder_sweep P hM hs hnorm T I B hB' 0 zero_le
    (fun _ _ => zero_le) univ MeasurableSet.univ).symm
end Paths
end Ginibre.Dirichlet.DiffusionReversal
