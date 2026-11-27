import Ginibre.Dyn.GinHuntAssociated

/-! Localization of the existing compact Hunt law on the P6 image pieces.
The refined starts and one full measurable path event are constructed together. -/

noncomputable section

namespace Ginibre.Dirichlet.HuntNestLocalization

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
open ClosedForm
open CadlagExtension (Raw Paths)
open OrdinaryMarkov (eval measurable_eval)
open Ginibre.Dyn.GinMarkovProcess (Realization)
open Ginibre.Dyn.GinHuntAssociated (CompactHuntAssociated ginInf_compactHuntAssociated)

variable {Z D : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}

/-- On one Borel event the realized paths stay in the refined good set and
each finite horizon lies in one piece of the supplied nest. -/
def NestLocalization (R : Realization G J reg S) (K' : ℕ → Set Z) (C₀ : Set Z) : Prop :=
  ∃ (Y : Set Z) (A : Set (Paths Z)),
    MeasurableSet Y ∧ Y ⊆ (C₀ ∩ R.Y) ∩ (⋃ k, K' k) ∧ G.cap Yᶜ = 0 ∧
    MeasurableSet A ∧ A ⊆ R.goodPaths ∧
    (∀ x ∈ Y, ∀ᵐ w ∂(R.law x), w ∈ A) ∧
    ∀ w ∈ A, (∀ t : ℝ≥0, eval t w ∈ Y) ∧
      ∀ T : ℝ≥0, ∃ k, ∀ t : ℝ≥0, t ≤ T → eval t w ∈ K' k

/-- A capacity nest and a Borel co-polar starting restriction localize the law
of the same realization. The rational skeleton supplies the hitting argument. -/
theorem exists_nest_localization [CompactSpace Z] [BorelSpace Z] [T1Space Z]
    [IsFiniteMeasure m] (R : Realization G J reg S) (hD : G.IsDirichlet)
    (hreg : G.RegularOnCompact) {K' : ℕ → Set Z} (hK : G.IsCapNest K')
    {C₀ : Set Z} (hC₀ : MeasurableSet C₀) (hC₀cap : G.cap C₀ᶜ = 0) :
    NestLocalization R K' C₀ := by
  let := S.prob
  have hP : PolarHitting.IsRationalMarkovLaw J S.law := by
    refine ⟨fun x => ?_, S.ordinary⟩
    have hx : ∀ᵐ z ∂((S.law x).map (fun w => w 0)), z = x := by
      rw [S.start]
      exact (ae_dirac_iff (measurableSet_singleton x)).mpr rfl
    exact (ae_map_iff (f := fun w : Raw Z => w 0) (p := fun z => z = x)
      (measurable_pi_apply 0).aemeasurable (measurableSet_singleton x)).mp hx
  have hopen (k : ℕ) : IsOpen ((K' k)ᶜ) := (hK.2.1 k).isOpen_compl
  obtain ⟨C₁, hC₁, hsub, hC₁cap, _, hhit⟩ :=
    PolarHitting.exists_no_hitEnvelope J hD hreg hP R.fullCap _ hopen hK.2.2
  let C := (C₀ ∩ C₁) ∩ (⋃ k, K' k)
  have hCm : MeasurableSet C :=
    (hC₀.inter hC₁).inter (MeasurableSet.iUnion fun k => (hK.2.1 k).measurableSet)
  have hC : G.cap Cᶜ = 0 := by
    simp only [C, compl_inter]
    change G.capacityOuterMeasure hD ((C₀ᶜ ∪ C₁ᶜ) ∪ (⋃ k, K' k)ᶜ) = 0
    exact measure_union_null (measure_union_null hC₀cap hC₁cap) (G.cap_compl_iUnion_eq_zero hK)
  obtain ⟨Y, B, hY, hYsub, hYcap, hB, hnull, hstable⟩ :=
    CadlagExtension.stable_refinement hD hreg hP hCm hC
  let trace (w : Paths Z) : Raw Z := fun q => eval (q : ℝ≥0) w
  have htrace : Measurable trace := Measurable.of_eval fun q => measurable_eval (q : ℝ≥0)
  let A : Set (Paths Z) := trace ⁻¹' ((R.event ∩ Bᶜ) ∩ PolarHitting.containmentEvent K')
  have hcontain : MeasurableSet (PolarHitting.containmentEvent K') := by
    rw [PolarHitting.containmentEvent_eq]
    exact (PolarHitting.measurableSet_hitEnvelope fun k => (hopen k).measurableSet).compl
  have hA : MeasurableSet A := htrace ((R.event_borel.inter hB.compl).inter hcontain)
  have hY' : Y ⊆ (C₀ ∩ R.Y) ∩ (⋃ k, K' k) := fun _ hx =>
    ⟨⟨(hYsub hx).1.1, hsub (hYsub hx).1.2⟩, (hYsub hx).2⟩
  refine ⟨Y, A, hY, hY', hYcap, hA, fun _ hw => hw.1.1, ?_, ?_⟩
  · intro x hx
    have hxR : x ∈ R.Y := (hY' hx).1.2
    have havoid : ∀ᵐ w ∂(S.law x), w ∉ B := measure_eq_zero_iff_ae_notMem.mp (hnull x hx)
    have hstay : ∀ᵐ w ∂(S.law x), w ∈ PolarHitting.containmentEvent K' := by
      rw [PolarHitting.containmentEvent_eq]
      exact measure_eq_zero_iff_ae_notMem.mp (hhit x (hYsub hx).1.2).2
    rw [R.row x hxR]
    apply (ae_map_iff R.meas.aemeasurable hA).mpr
    filter_upwards [R.full_event x hxR, havoid, hstay] with w hw hwB hwK
    rw [show trace (R.regularize w) = w from funext (R.agree w hw)]
    exact ⟨⟨hw, hwB⟩, hwK⟩
  · intro w hw
    have hlim (t : ℝ≥0) :
        Tendsto (trace w) (RationalUpcrossings.right t) (𝓝 (eval t w)) :=
      (w.property.isRightContinuous t).tendsto.comp tendsto_comap
    have hbound {t : ℝ≥0} {n : ℕ} (ht : t < (n : ℝ≥0)) :
        ∀ᶠ q : ℚ≥0 in RationalUpcrossings.right t, (q : ℝ≥0) ≤ (n : ℝ≥0) :=
      tendsto_comap (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))
    constructor
    · intro t
      obtain ⟨n, hn⟩ := exists_nat_gt t
      let := RationalUpcrossings.right_neBot t
      exact hstable (trace w) hw.1.2 (RationalUpcrossings.right t) n (hbound hn) _ (hlim t)
    · intro T
      obtain ⟨n, hn⟩ := exists_nat_gt T
      obtain ⟨k, hk⟩ := hw.2 n
      refine ⟨k, fun t ht => ?_⟩
      let := RationalUpcrossings.right_neBot t
      exact (hK.2.1 k).mem_of_tendsto (hlim t) ((hbound (ht.trans_lt hn)).mono hk)

open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)

/-- P6-piece localization for every Borel co-polar restriction of the very
realization in the compact Ginibre Hunt and proper-association theorem. -/
theorem ginInf_hunt_nest_localization :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N, ∃ S : RationalSkeleton.Skeleton G J reg,
          ∃ R : Realization G J reg S, R.Y.Nonempty ∧ R.event.Nonempty ∧
            (∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1) ∧
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) ∧
            CompactHuntAssociated R ∧
            ∀ C₀ : Set c.Space, MeasurableSet C₀ → G.cap C₀ᶜ = 0 →
              NestLocalization R (fun k => c.embed '' K k) C₀ := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths, hHunt⟩ := ginInf_compactHuntAssociated
  have hform := hrep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hfin, hD, hreg, _, _, _, _, _, _, _, hK, _⟩ := hform
  let := hfin
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, R, hY, hevent,
    hmass, hpaths, hHunt, fun _ hC₀ hC₀cap => exists_nest_localization R hD hreg hK hC₀ hC₀cap⟩

end Ginibre.Dirichlet.HuntNestLocalization
