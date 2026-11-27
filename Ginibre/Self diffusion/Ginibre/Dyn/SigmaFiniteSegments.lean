import Ginibre.Dirichlet.DiffusionReversal

/-! Detailed balance for the full closed segment over a sigma-finite initial measure.
The cylinder argument uses extended integrals and works under s-finiteness.
A cover by finite-mass time-zero cylinders supplies measure extensionality. -/

noncomputable section

namespace Ginibre.Dyn.SigmaFiniteSegments

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open Ginibre.Dirichlet.DiffusionReversal (Path shift seg revSeg measurable_seg measurable_revSeg ShiftLaw)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem measurable_shift (t : ℝ≥0) : Measurable (shift (X := X) t) :=
  (ContinuousMap.continuous_precomp
    (⟨fun s => t+s, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable

variable (P : Kernel X (Path X)) [IsMarkovKernel P] {m : Measure X} [SFinite m]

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

omit [SFinite m] in
/-- Detailed balance at each lag gives equality of the two finite-segment
path laws, including both endpoints. The only Markov identity needed is the
ordinary deterministic-time whole-future identity with unrestricted past. -/
theorem segment_reversal [SigmaFinite m] [SecondCountableTopology X] [RegularSpace X]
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
  let t₀ : ι := ⟨0, le_rfl, zero_le⟩
  let cover (n : ℕ) : Set C(ι, X) := (fun w : C(ι, X) => w t₀) ⁻¹' spanningSets m n
  have hcover : (⋃ n, cover n) = univ := by
    rw [show (⋃ n, cover n) = (fun w : C(ι, X) => w t₀) ⁻¹' (⋃ n, spanningSets m n)
      from (preimage_iUnion).symm, iUnion_spanningSets, preimage_univ]
  have hcover_mem (n : ℕ) : cover n ∈ pre '' family := by
    refine ⟨(({t₀} : Finset ι) : Set ι).pi (fun _ => spanningSets m n), ?_, ?_⟩
    · exact ⟨{t₀}, fun _ => spanningSets m n, fun _ _ => measurableSet_spanningSets m n, rfl⟩
    · ext w
      simp [pre, val, cover]
  have hcover_fin (n : ℕ) : (m.bind P).map (seg T) (cover n) ≠ ⊤ := by
    let A := spanningSets m n
    have hA : MeasurableSet A := measurableSet_spanningSets m n
    have hcover_m : MeasurableSet (cover n) := ContinuousMap.measurable_eval t₀ hA
    rw [Measure.map_apply (measurable_seg T) hcover_m,
      Measure.bind_apply (measurable_seg T hcover_m) P.aemeasurable]
    have hrow : ∀ᵐ x ∂m, P x (seg T ⁻¹' cover n) = A.indicator (1 : X → ℝ≥0∞) x := by
      filter_upwards [hnorm] with x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        have he : seg T ⁻¹' cover n =ᵐ[P x] (univ : Set (Path X)) := by
          filter_upwards [hx] with w hw
          change x ∈ spanningSets m n at hxA
          simp [seg, t₀, cover, hw, hxA]
        rw [measure_congr he, measure_univ]
        rfl
      · rw [indicator_of_notMem hxA]
        have he : seg T ⁻¹' cover n =ᵐ[P x] (∅ : Set (Path X)) := by
          filter_upwards [hx] with w hw
          change x ∉ spanningSets m n at hxA
          simp [seg, t₀, cover, hw, hxA]
        rw [measure_congr he, measure_empty]
    rw [lintegral_congr_ae hrow, lintegral_indicator_one hA]
    exact (measure_spanningSets_lt_top m n).ne
  symm
  refine Measure.ext_of_generateFrom_of_iUnion _ cover hgen hpre hcover hcover_mem hcover_fin ?_
  rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
  have hB' (r : ι) : MeasurableSet (B r) := hB r (mem_univ r)
  have hC : MeasurableSet (pre ((I : Set ι).pi B)) :=
    ((Measurable.of_eval fun i => ContinuousMap.measurable_eval i) :
      Measurable val) (MeasurableSet.pi I.countable_toSet (fun i _ => hB' i))
  rw [Measure.map_apply (measurable_revSeg T) hC, Measure.map_apply (measurable_seg T) hC,
    Measure.bind_apply (measurable_revSeg T hC) P.aemeasurable,
    Measure.bind_apply (measurable_seg T hC) P.aemeasurable]
  change (∫⁻ x, P x (cyl I (fun r => r.val) B) ∂m) =
    ∫⁻ x, P x (cyl I (fun r => T-r.val) B) ∂m
  simpa using cylinder_sweep P hM hs hnorm T I B hB' 0 zero_le
    (fun _ _ => zero_le) univ MeasurableSet.univ
end Ginibre.Dyn.SigmaFiniteSegments
