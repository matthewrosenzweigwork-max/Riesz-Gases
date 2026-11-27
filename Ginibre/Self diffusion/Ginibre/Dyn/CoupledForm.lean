import Ginibre.Dyn.CoupledCoreDensity
import Ginibre.Dyn.TaggedQR
import Ginibre.Dirichlet.FormTransport

/-! The ordinary closed form in the coordinates of the tagged particle.

The inference (5.5)–(5.6) in [Tagged], Lemma 5.1, uses a false pointwise bijection
of algebraic tensor cores under the shear. The defect concerns that algebraic
bijection. The closed form is identified using the two graph-closure inclusions
proved in `CoupledCoreDensity`.
-/

noncomputable section

namespace Ginibre.Dyn.CoupledForm

open Filter MeasureTheory Set Ginibre.Dirichlet
open ProbabilityTheory Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.CoupledCoordinates Ginibre.Dyn.CoupledCore
open Ginibre.Dyn.CoupledCoreDensity
open scoped ENNReal NNReal Topology RealInnerProductSpace

abbrev FormSpace := TaggedForm.FormSpace

/-- Pull the laboratory inclusion back through the value-coordinate isometry.
The domain retains its original Hilbert norm and bilinear energy. -/
def coupledForm : ClosedForm XH FormSpace where
  incl := U0.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp TaggedForm.markedForm.incl
  injective := U0.symm.injective.comp TaggedForm.markedForm.injective
  dense := U0.symm.surjective.denseRange.comp TaggedForm.markedForm.dense U0.symm.continuous
  energy := TaggedForm.markedForm.energy
  nonneg := TaggedForm.markedForm.nonneg
  graph_inner := fun u v => by
    change ⟪u,v⟫ = ⟪U0.symm (TaggedForm.markedForm.incl u),
      U0.symm (TaggedForm.markedForm.incl v)⟫ + TaggedForm.markedForm.energy u v
    rw [U0.symm.inner_map_map]
    exact TaggedForm.markedForm.graph_inner u v

/-- The onto domain isometry. Both realizations use the laboratory Hilbert carrier. -/
def domainIsometry : FormSpace ≃ₗᵢ[ℝ] TaggedForm.FormSpace :=
  LinearIsometryEquiv.refl ℝ FormSpace

@[simp] theorem U0_coupledForm_incl (u : FormSpace) :
    U0 (coupledForm.incl u) = TaggedForm.markedForm.incl (domainIsometry u) :=
  U0.apply_symm_apply _

@[simp] theorem coupledForm_energy (u v : FormSpace) :
    coupledForm.energy u v = TaggedForm.markedForm.energy (domainIsometry u) (domainIsometry v) := rfl

/-- The closed tag field stores the combined derivative; on the coupled core it is G. -/
def tagDer : FormSpace →L[ℝ] Lp ℂ 2 M :=
  Utag.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp TaggedForm.tagDer

def otherDer : FormSpace →L[ℝ] Lp ℂ 2 Ms :=
  Uother.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp TaggedForm.otherDer

def coupledTriple (u : FormSpace) : XH × XK := (coupledForm.incl u,tagDer u,otherDer u)

theorem U_coupledTriple (u : FormSpace) :
    U (coupledTriple u) = (TaggedForm.markedForm.incl (domainIsometry u),
      TaggedForm.tagDer (domainIsometry u),TaggedForm.otherDer (domainIsometry u)) := by
  exact Prod.ext (U0_coupledForm_incl u)
    (Prod.ext (Utag.apply_symm_apply _) (Uother.apply_symm_apply _))

def closed_clause (V : (XH × XK) ≃L[ℝ] (LabH × LabK)) : Prop :=
  xyGraph.topologicalClosure.map V.toLinearMap = labGraph.topologicalClosure

def canonical (V : (XH × XK) ≃L[ℝ] (LabH × LabK)) : Prop :=
  ∀ z, ((V z).1 : Lab → ℝ) =ᵐ[Γ] (fun q => z.1 (I q)) ∧
    ((V z).2.1 : Lab → ℂ) =ᵐ[Γ] (fun q => z.2.1 (I q)) ∧
    ((V z).2.2 : PointedLab → ℂ) =ᵐ[Γsharp] (fun p => z.2.2 (Is p))

private theorem pull_closed {z : XH × XK} (hz : z ∈ xyGraph.topologicalClosure) :
    U z ∈ labGraph.topologicalClosure := by
  have hsub : (xyGraph : Set (XH × XK)) ⊆ U ⁻¹' (labGraph.topologicalClosure : Set _) := by
    rintro _ ⟨F,rfl⟩
    exact pull_xyRaw_mem_labClosure F
  exact closure_minimal hsub (labGraph.isClosed_topologicalClosure.preimage U.continuous) hz

private theorem push_closed {z : LabH × LabK} (hz : z ∈ labGraph.topologicalClosure) :
    U.symm z ∈ xyGraph.topologicalClosure := by
  have hsub : (labGraph : Set (LabH × LabK)) ⊆ U.symm ⁻¹' (xyGraph.topologicalClosure : Set _) := by
    rintro _ ⟨F,rfl⟩
    exact push_labRaw_mem_xyClosure F
  exact closure_minimal hsub (xyGraph.isClosed_topologicalClosure.preimage U.symm.continuous) hz

theorem closed_clause_U : closed_clause U := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact pull_closed hz
  · intro z hz
    exact ⟨U.symm z,push_closed hz,U.apply_symm_apply z⟩

/-- The realization of the coupled form is the closure of its own raw graph. -/
theorem coupledForm_graph :
    range coupledTriple = (xyGraph.topologicalClosure : Set (XH × XK)) := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    have hz : U (coupledTriple u) ∈ (labGraph.topologicalClosure : Set (LabH × LabK)) := by
      rw [U_coupledTriple,← TaggedForm.markedForm_graph]
      exact mem_range_self (domainIsometry u)
    have hp := push_closed hz
    rw [U.symm_apply_apply] at hp
    exact hp
  · intro hz
    have hu : U z ∈ range (fun u : FormSpace =>
        (TaggedForm.markedForm.incl u,TaggedForm.tagDer u,TaggedForm.otherDer u)) := by
      rw [TaggedForm.markedForm_graph]
      exact pull_closed hz
    obtain ⟨u,hu⟩ := hu
    refine ⟨domainIsometry.symm u,U.injective ?_⟩
    simpa only [U_coupledTriple,domainIsometry.apply_symm_apply] using hu

/-- In the coupled closed graph, the value pins both gradient coordinates. -/
theorem closedGraph_value_injective {z w : XH × XK}
    (hz : z ∈ xyGraph.topologicalClosure) (hw : w ∈ xyGraph.topologicalClosure)
    (hval : z.1 = w.1) : z = w := by
  change z ∈ (xyGraph.topologicalClosure : Set (XH × XK)) at hz
  change w ∈ (xyGraph.topologicalClosure : Set (XH × XK)) at hw
  rw [← coupledForm_graph] at hz hw
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨v,rfl⟩ := hw
  rw [coupledForm.injective hval]

/-- Realize a raw coupled trial by its three ordinary graph coordinates. -/
def coreEmbed (h : xyD0) : FormSpace :=
  TaggedForm.ofGraph (U (xyGraphMap h)) (pull_xyRaw_mem_labClosure h)

theorem coreEmbed_triple (h : xyD0) : coupledTriple (coreEmbed h) = xyGraphMap h := by
  apply U.injective
  rw [U_coupledTriple]
  change (TaggedForm.i (coreEmbed h),TaggedForm.tagDer (coreEmbed h),
    TaggedForm.otherDer (coreEmbed h)) = U (xyGraphMap h)
  simp only [coreEmbed,TaggedForm.i_ofGraph,TaggedForm.tagDer_ofGraph,TaggedForm.otherDer_ofGraph]

theorem coupledForm_energy_eq (u v : FormSpace) :
    coupledForm.energy u v = (1 / 2 : ℝ) *
      (inner ℝ (tagDer u) (tagDer v) + inner ℝ (otherDer u) (otherDer v)) := by
  change TaggedForm.E u v = (1 / 2 : ℝ) *
    (inner ℝ (Utag.symm (TaggedForm.tagDer u)) (Utag.symm (TaggedForm.tagDer v)) +
     inner ℝ (Uother.symm (TaggedForm.otherDer u)) (Uother.symm (TaggedForm.otherDer v)))
  rw [TaggedForm.E_apply,Utag.symm.inner_map_map,Uother.symm.inner_map_map]

/-- The ordinary core keeps precisely the Brownian factor one half. -/
theorem coupledForm_core_energy (h k : xyD0) :
    coupledForm.energy (coreEmbed h) (coreEmbed k) = (1 / 2 : ℝ) *
      (inner ℝ (xyTag h) (xyTag k) + inner ℝ (xyOther h) (xyOther k)) := by
  have ht (f : xyD0) : tagDer (coreEmbed f) = xyTag f :=
    congrArg (fun z : XH × XK => z.2.1) (coreEmbed_triple f)
  have ho (f : xyD0) : otherDer (coreEmbed f) = xyOther f :=
    congrArg (fun z : XH × XK => z.2.2) (coreEmbed_triple f)
  rw [coupledForm_energy_eq,ht,ht,ho,ho]

theorem coupledForm_core_energy_two (h : xyD0) :
    2 * coupledForm.energy (coreEmbed h) (coreEmbed h) = ‖xyTag h‖ ^ 2 + ‖xyOther h‖ ^ 2 := by
  rw [coupledForm_core_energy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem coupledForm_solve (a : ℝ) (ha : 0 < a) (f : XH) :
    domainIsometry (coupledForm.solve a ha f) = TaggedForm.markedForm.solve a ha (U0 f) :=
  FormTransport.solve_isometry TaggedForm.markedForm coupledForm U0 U0_coupledForm_incl a ha f

theorem coupledForm_resolvent (a : ℝ) (ha : 0 < a) (f : XH) :
    U0 (coupledForm.resolvent a ha f) = TaggedForm.markedForm.resolvent a ha (U0 f) :=
  FormTransport.resolvent_isometry TaggedForm.markedForm coupledForm U0 U0_coupledForm_incl a ha f

theorem coupledForm_semigroup (t : ℝ≥0) (f : XH) :
    U0 (coupledForm.semigroup t f) = TaggedForm.markedForm.semigroup t (U0 f) :=
  FormTransport.semigroup_isometry TaggedForm.markedForm coupledForm U0 U0_coupledForm_incl t f


theorem coupledForm_core_energy_integrals (h : xyD0) :
    2 * coupledForm.energy (coreEmbed h) (coreEmbed h) =
      (∫ q, ‖G h.1 q‖ ^ 2 ∂M) + (∫ p, ‖Z h.1 p‖ ^ 2 ∂Ms) := by
  rw [coupledForm_core_energy, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp h.2.2.2.1] with q hq
    change inner ℝ (xyTag h q) (xyTag h q) = _
    change xyTag h q = G h.1 q at hq
    rw [hq,real_inner_self_eq_norm_sq]
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp h.2.2.2.2] with p hp
    change inner ℝ (xyOther h p) (xyOther h p) = _
    change xyOther h p = Z h.1 p at hp
    rw [hp,real_inner_self_eq_norm_sq]

/-- The occurrence integral is the residual count integral, with the same base
measure in both terms of the quadratic formula. -/
theorem coupledForm_core_energy_count (h : xyD0) :
    2 * coupledForm.energy (coreEmbed h) (coreEmbed h) =
      (∫ q, (‖G h.1 q‖ ^ 2 + ∫ z, ‖Z h.1 (q,z)‖ ^ 2 ∂q.2.toMeasure) ∂M) := by
  have ht : Integrable (fun q => ‖G h.1 q‖ ^ 2) M :=
    (memLp_two_iff_integrable_sq_norm h.2.2.2.1.aestronglyMeasurable).mp h.2.2.2.1
  have hs : Integrable (fun p => ‖Z h.1 p‖ ^ 2) Ms :=
    (memLp_two_iff_integrable_sq_norm h.2.2.2.2.aestronglyMeasurable).mp h.2.2.2.2
  change Integrable _ (M ⊗ₘ (confKernel.comap Prod.snd measurable_snd)) at hs
  have ho : Integrable (fun q => ∫ z, ‖Z h.1 (q,z)‖ ^ 2 ∂q.2.toMeasure) M := by
    simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply,Kernel.comap_apply,confKernel_apply]
      using hs.integral_compProd
  rw [coupledForm_core_energy_integrals,integral_add ht ho,Ms,Measure.integral_compProd hs]
  simp only [Kernel.comap_apply,confKernel_apply]

private theorem measurableEmbedding_I : MeasurableEmbedding I :=
  recentreHomeomorph.isClosedEmbedding.measurableEmbedding

private theorem ae_recentre_iff {p : Lab → Prop} :
    (∀ᵐ y ∂M, p y) ↔ ∀ᵐ x ∂Γ, p (I x) := by
  rw [← map_recentre_gamma]
  exact measurableEmbedding_I.ae_map_iff

theorem coupledForm_incl_ae (u : FormSpace) :
    (fun q => coupledForm.incl u (I q)) =ᵐ[Γ]
      TaggedForm.markedForm.incl (domainIsometry u) := by
  have h := (U_representatives (coupledTriple u)).1
  rw [U_coupledTriple] at h
  exact h.symm

/-- The unit contraction is transported through the same value pullback. -/
theorem coupledForm_isDirichlet : coupledForm.IsDirichlet := by
  intro u
  obtain ⟨v,hv,he⟩ := TaggedQR.ginInf_tagged_quasiRegular.1 (domainIsometry u)
  refine ⟨domainIsometry.symm v,ae_recentre_iff.mpr ?_,?_⟩
  · filter_upwards [coupledForm_incl_ae (domainIsometry.symm v),coupledForm_incl_ae u,hv] with q hq hg hh
    rw [hq,hg,domainIsometry.apply_symm_apply]
    exact hh
  · simpa only [coupledForm_energy,domainIsometry.apply_symm_apply] using he

theorem coupledForm_admissible (A : Set Lab) :
    coupledForm.admissible A = TaggedForm.markedForm.admissible (I ⁻¹' A) := by
  ext u
  change (∀ᵐ q ∂M, q ∈ A → 1 ≤ coupledForm.incl u q) ↔
    ∀ᵐ q ∂Γ, I q ∈ A → 1 ≤ TaggedForm.markedForm.incl (domainIsometry u) q
  rw [ae_recentre_iff]
  apply eventually_congr
  filter_upwards [coupledForm_incl_ae u] with q hq
  rw [hq]

theorem coupledForm_capOpen (A : Set Lab) :
    coupledForm.capOpen A = TaggedForm.markedForm.capOpen (I ⁻¹' A) :=
  congrArg (fun s : Set FormSpace => ⨅ u : s, ENNReal.ofReal (‖(u : FormSpace)‖ ^ 2))
    (coupledForm_admissible A)

/-- Outer one-capacity agrees on all sets under recentering. -/
theorem coupledForm_cap (A : Set Lab) :
    coupledForm.cap A = TaggedForm.markedForm.cap (I ⁻¹' A) := by
  apply le_antisymm
  · apply le_iInf
    intro O
    have hs : A ⊆ J ⁻¹' O.val := by
      intro y hy
      change J y ∈ O.val
      apply O.property.2
      simpa only [mem_preimage,I_J] using hy
    refine (coupledForm.cap_le_capOpen (O.property.1.preimage continuous_J) hs).trans_eq ?_
    rw [coupledForm_capOpen]
    have he : I ⁻¹' (J ⁻¹' O.val) = O.val := by ext q; simp only [mem_preimage,J_I]
    rw [he]
  · apply le_iInf
    intro O
    exact (TaggedForm.markedForm.cap_le_capOpen (O.property.1.preimage continuous_I)
      (preimage_mono O.property.2)).trans_eq (coupledForm_capOpen O.val).symm

theorem coupledForm_supported (A : Set Lab) :
    coupledForm.supported A = TaggedForm.markedForm.supported (I ⁻¹' A) := by
  ext u
  change (∀ᵐ q ∂M, q ∉ A → coupledForm.incl u q = 0) ↔
    ∀ᵐ q ∂Γ, I q ∉ A → TaggedForm.markedForm.incl (domainIsometry u) q = 0
  rw [ae_recentre_iff]
  apply eventually_congr
  filter_upwards [coupledForm_incl_ae u] with q hq
  rw [hq]

private theorem monotone_preimage_iff (K : ℕ → Set Lab) :
    Monotone (fun n => I ⁻¹' K n) ↔ Monotone K := by
  let h : Function.Surjective I := recentreHomeomorph.surjective
  exact ⟨fun hK _ _ hkl => h.preimage_subset_preimage_iff.mp (hK hkl),
    fun hK _ _ hkl => preimage_mono (hK hkl)⟩

theorem coupledForm_eNest_iff (K : ℕ → Set Lab) :
    coupledForm.IsENest K ↔ TaggedForm.markedForm.IsENest (fun n => I ⁻¹' K n) := by
  have hClosed : (∀ n, IsClosed (I ⁻¹' K n)) ↔ ∀ n, IsClosed (K n) :=
    forall_congr' fun _ => recentreHomeomorph.isClosed_preimage
  simp only [ClosedForm.IsENest,monotone_preimage_iff,coupledForm_supported,hClosed]

theorem coupledForm_capNest_iff (K : ℕ → Set Lab) :
    coupledForm.IsCapNest K ↔ TaggedForm.markedForm.IsCapNest (fun n => I ⁻¹' K n) := by
  have hClosed : (∀ n, IsClosed (I ⁻¹' K n)) ↔ ∀ n, IsClosed (K n) :=
    forall_congr' fun _ => recentreHomeomorph.isClosed_preimage
  simp only [ClosedForm.IsCapNest,monotone_preimage_iff,coupledForm_cap,preimage_compl,hClosed]

theorem coupledForm_formNest_iff (K : ℕ → Set Lab) :
    ConfQRAssembly.FormNest coupledForm K ↔
      ConfQRAssembly.FormNest TaggedForm.markedForm (fun n => I ⁻¹' K n) := by
  constructor
  · intro h
    have he := (GinRegular.formNest_iff_isENest coupledForm K h.2.1).mp h
    have he' := (coupledForm_eNest_iff K).mp he
    exact (GinRegular.formNest_iff_isENest TaggedForm.markedForm _ he'.2.1).mpr he'
  · intro h
    have he := (GinRegular.formNest_iff_isENest TaggedForm.markedForm _ h.2.1).mp h
    have he' := (coupledForm_eNest_iff K).mpr he
    exact (GinRegular.formNest_iff_isENest coupledForm K he'.2.1).mpr he'

theorem coupledForm_compactNest :
    ∃ K : ℕ → Set Lab, ConfQRAssembly.FormNest coupledForm K ∧ ∀ n, IsCompact (K n) := by
  obtain ⟨K,hK,hcomp⟩ := TaggedQR.ginInf_tagged_quasiRegular.2.1
  have he (n : ℕ) : I ⁻¹' (I '' K n) = K n :=
    preimage_image_eq _ recentreHomeomorph.injective
  refine ⟨fun n => I '' K n,(coupledForm_formNest_iff _).mpr ?_,fun n => (hcomp n).image continuous_I⟩
  simpa only [he] using hK

theorem coupledForm_quasiContinuous_iff (g : Lab → ℝ) :
    coupledForm.QuasiContinuous g ↔ TaggedForm.markedForm.QuasiContinuous (g ∘ I) :=
  FormTransport.quasiContinuous_iff_comp_of_closedEmbedding TaggedForm.markedForm coupledForm
    recentreHomeomorph.isClosedEmbedding coupledForm_cap g

theorem coupledForm_isQRep_iff (f : XH) {g : Lab → ℝ} (hg : Measurable g) :
    coupledForm.IsQRep f g ↔ TaggedForm.markedForm.IsQRep (U0 f) (g ∘ I) := by
  apply FormTransport.isQRep_iff_comp TaggedForm.markedForm measurableEmbedding_I coupledForm
    measurePreserving_I hg (coupledForm_quasiContinuous_iff g)
  exact Lp.coeFn_compMeasurePreserving _ measurePreserving_I

/-- The repaired analytic contract uses the actual ordinary coupled form.
The original pointed pushforward and canonical graph-transport clauses are retained. -/
def analyticTarget : Prop :=
  Measure.map I Γ = M ∧
  Measure.map Is Γsharp = Ms ∧
  (∃ V : (XH × XK) ≃L[ℝ] (LabH × LabK), canonical V ∧ closed_clause V) ∧
  coupledForm.incl = U0.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    TaggedForm.markedForm.incl ∧
  range (fun u : FormSpace => (coupledForm.incl u,tagDer u,otherDer u)) =
    (xyGraph.topologicalClosure : Set (XH × XK)) ∧
  ∀ h : xyD0, 2 * coupledForm.energy (coreEmbed h) (coreEmbed h) =
    ‖xyTag h‖ ^ 2 + ‖xyOther h‖ ^ 2

/-- The analytic half of dD1 on the pinned marked form and ordinary coupled graph. -/
theorem ginInf_coupled_analytic : analyticTarget :=
  ⟨map_recentre_gamma,map_recentre_pointed,⟨U,U_representatives,closed_clause_U⟩,rfl,
    coupledForm_graph,coupledForm_core_energy_two⟩

end Ginibre.Dyn.CoupledForm
