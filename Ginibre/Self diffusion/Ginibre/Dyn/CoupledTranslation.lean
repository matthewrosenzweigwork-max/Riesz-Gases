import Ginibre.Dyn.CoupledForm

/-! Translation symmetry of the ordinary coupled form. A translation moves the
tag coordinate and leaves the configuration and its distinguished occurrence
in the relative frame. -/

noncomputable section

namespace Ginibre.Dyn.CoupledTranslation

open MeasureTheory ProbabilityTheory Filter Set Ginibre.Dirichlet
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.CoupledCoordinates Ginibre.Dyn.CoupledCore
open Ginibre.Dyn.CoupledForm
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

def translate (a : ℂ) (q : Lab) : Lab := (q.1 + a, q.2)
def translateSharp (a : ℂ) (p : PointedLab) : PointedLab := (translate a p.1, p.2)

private theorem translate_neg (a : ℂ) (q : Lab) : translate (-a) (translate a q) = q := by
  ext <;> simp [translate]

private theorem translateSharp_neg (a : ℂ) (q : PointedLab) :
    translateSharp (-a) (translateSharp a q) = q := by
  change (translate (-a) (translate a q.1), q.2) = q
  rw [translate_neg]

private def tagHomeomorph (a : ℂ) : ℂ ≃ₜ ℂ where
  toFun x := x + a
  invFun x := x - a
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

def translateHomeomorph (a : ℂ) : Lab ≃ₜ Lab :=
  (tagHomeomorph a).prodCongr (Homeomorph.refl Conf)

theorem continuous_translate (a : ℂ) : Continuous (translate a) :=
  (translateHomeomorph a).continuous

theorem continuous_translateSharp (a : ℂ) : Continuous (translateSharp a) :=
  ((continuous_translate a).comp continuous_fst).prodMk continuous_snd

theorem measurePreserving_translate (a : ℂ) : MeasurePreserving (translate a) M M :=
  ((measurePreserving_add_right volume a).smul_measure _).prod
    (MeasurePreserving.id _)

theorem measurePreserving_translateSharp (a : ℂ) :
    MeasurePreserving (translateSharp a) Ms Ms := by
  refine ⟨(continuous_translateSharp a).measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (continuous_translateSharp a).measurable, Ms]
  have hcomp : Measurable (fun p : PointedLab => f (translateSharp a p)) :=
    hf.comp (continuous_translateSharp a).measurable
  rw [Measure.lintegral_compProd hcomp, Measure.lintegral_compProd hf]
  let H : Lab → ℝ≥0∞ := fun q => ∫⁻ z, f (q, z) ∂q.2.toMeasure
  have hH : Measurable H := Measurable.lintegral_kernel_prod_right
    (κ := confKernel.comap (Prod.snd : Lab → Conf) measurable_snd) hf
  change (∫⁻ q, H (translate a q) ∂M) = ∫⁻ q, H q ∂M
  rw [← lintegral_map hH (measurePreserving_translate a).measurable,
    (measurePreserving_translate a).map_eq]

theorem pull_mem_LabTensor (a : ℂ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    F ∘ translate a ∈ LabTensor := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, hcs, hg, rfl⟩ := hF
    have hs : ContDiff ℝ ∞ (fun x : ℂ => x + a) := contDiff_id.add contDiff_const
    exact tensor_mem_LabTensor (hφ.comp hs) (hcs.comp_homeomorph (tagHomeomorph a)) hg
  | zero => exact LabTensor.zero_mem
  | add F H _ _ hF hH => exact LabTensor.add_mem hF hH
  | smul c F _ hF => exact LabTensor.smul_mem c hF

theorem G_comp_translate (a : ℂ) (F : Lab → ℝ) :
    G (F ∘ translate a) = G F ∘ translate a := by
  funext q
  have h : (fun x : ℂ => (F ∘ translate a) (q.1 + x, q.2)) =
      (fun x : ℂ => F ((translate a q).1 + x, (translate a q).2)) := by
    funext x
    simp only [Function.comp_apply, translate, add_right_comm q.1 x a]
  change gradient _ 0 - _ = gradient _ 0 - _
  rw [h]
  rfl

theorem Z_comp_translate (a : ℂ) (F : Lab → ℝ) :
    Z (F ∘ translate a) = Z F ∘ translateSharp a := rfl

def pullCore (a : ℂ) (F : xyD0) : xyD0 :=
  ⟨F.1 ∘ translate a, pull_mem_LabTensor a F.2.1,
    F.2.2.1.comp_measurePreserving (measurePreserving_translate a),
    G_comp_translate a F.1 ▸ F.2.2.2.1.comp_measurePreserving (measurePreserving_translate a),
    Z_comp_translate a F.1 ▸ F.2.2.2.2.comp_measurePreserving (measurePreserving_translateSharp a)⟩

private def lpPull {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure A} {f g : A → A}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ := by
  refine LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℝ f hf)
    (Lp.compMeasurePreservingₗ ℝ g hg) ?_ ?_
  · ext1 v
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg v) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hg)] with x hx hy
    exact hx.trans (hy.trans (congrArg (fun y => v y) (hgf x)))
  · ext1 v
    change Lp.compMeasurePreserving g hg (Lp.compMeasurePreserving f hf v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving f hf v) hg,
      hg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hf)] with x hx hy
    exact hx.trans (hy.trans (congrArg (fun y => v y) (hfg x)))

private def pullLab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℂ) :
    Lp E 2 M ≃ₗᵢ[ℝ] Lp E 2 M :=
  lpPull (measurePreserving_translate a) (measurePreserving_translate (-a))
    (translate_neg a) (fun q => by simpa only [neg_neg] using translate_neg (-a) q)

/-- Value pullback by translation of the laboratory tag. -/
def pullValue (a : ℂ) : XH ≃ₗᵢ[ℝ] XH := pullLab a

def pullTag (a : ℂ) : Lp ℂ 2 M ≃ₗᵢ[ℝ] Lp ℂ 2 M := pullLab a

def pullOther (a : ℂ) : Lp ℂ 2 Ms ≃ₗᵢ[ℝ] Lp ℂ 2 Ms :=
  lpPull (measurePreserving_translateSharp a) (measurePreserving_translateSharp (-a))
    (translateSharp_neg a) (fun q => by simpa only [neg_neg] using translateSharp_neg (-a) q)

theorem pullValue_ae (a : ℂ) (f : XH) :
    ⇑(pullValue a f) =ᵐ[M] f ∘ translate a :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translate a)

@[simp] theorem pullValue_neg (a : ℂ) (f : XH) :
    pullValue (-a) (pullValue a f) = f :=
  (pullValue a).symm_apply_apply f

def pullTripleIso (a : ℂ) : (XH × XK) ≃ₗᵢ[ℝ] (XH × XK) where
  toLinearEquiv := (pullValue a).toLinearEquiv.prodCongr
    ((pullTag a).toLinearEquiv.prodCongr (pullOther a).toLinearEquiv)
  norm_map' := by intro q; simp [Prod.norm_def]

def pullTriple (a : ℂ) : (XH × XK) ≃L[ℝ] (XH × XK) :=
  (pullTripleIso a).toContinuousLinearEquiv

theorem pullTriple_xyGraphMap (a : ℂ) (F : xyD0) :
    pullTriple a (xyGraphMap F) = xyGraphMap (pullCore a F) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (F.2.2.2.1.comp_measurePreserving (measurePreserving_translate a)).toLp _ =
      (pullCore a F).2.2.2.1.toLp _
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (G_comp_translate a F.1).symm)
  · change (F.2.2.2.2.comp_measurePreserving (measurePreserving_translateSharp a)).toLp _ =
      (pullCore a F).2.2.2.2.toLp _
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (Z_comp_translate a F.1).symm)

private theorem pullTriple_neg (a : ℂ) (q : XH × XK) :
    pullTriple (-a) (pullTriple a q) = q :=
  (pullTriple a).symm_apply_apply q

private theorem mapsTo_xyGraph (a : ℂ) :
    MapsTo (pullTriple a) (xyGraph : Set (XH × XK)) (xyGraph : Set (XH × XK)) := by
  rintro _ ⟨F, rfl⟩
  exact ⟨pullCore a F, (pullTriple_xyGraphMap a F).symm⟩

/-- The complete raw graph, including the square-integrability filter, is invariant. -/
theorem pullTriple_xyGraph (a : ℂ) :
    pullTriple a '' (xyGraph : Set (XH × XK)) = (xyGraph : Set (XH × XK)) := by
  refine subset_antisymm (mapsTo_xyGraph a).image_subset ?_
  intro x hx
  exact ⟨pullTriple (-a) x, mapsTo_xyGraph (-a) hx, by
    simpa only [neg_neg] using pullTriple_neg (-a) x⟩

private theorem mapsTo_closed (a : ℂ) :
    MapsTo (pullTriple a) (xyGraph.topologicalClosure : Set (XH × XK))
      (xyGraph.topologicalClosure : Set (XH × XK)) :=
  closure_minimal (mapsTo_xyGraph a |>.mono Subset.rfl subset_closure)
    (xyGraph.isClosed_topologicalClosure.preimage (pullTriple a).continuous)

private theorem exists_domainPull (a : ℂ) (u : FormSpace) :
    ∃ v, coupledTriple v = pullTriple a (coupledTriple u) := by
  have hu : coupledTriple u ∈ (xyGraph.topologicalClosure : Set (XH × XK)) := by
    rw [← coupledForm_graph]
    exact mem_range_self u
  have hv := mapsTo_closed a hu
  rw [← coupledForm_graph] at hv
  exact hv

private def domainPullFun (a : ℂ) (u : FormSpace) : FormSpace :=
  (exists_domainPull a u).choose

private theorem domainPullFun_triple (a : ℂ) (u : FormSpace) :
    coupledTriple (domainPullFun a u) = pullTriple a (coupledTriple u) :=
  (exists_domainPull a u).choose_spec

private theorem domainPullFun_incl (a : ℂ) (u : FormSpace) :
    coupledForm.incl (domainPullFun a u) = pullValue a (coupledForm.incl u) :=
  congrArg Prod.fst (domainPullFun_triple a u)

private theorem domainPullFun_energy (a : ℂ) (u v : FormSpace) :
    coupledForm.energy (domainPullFun a u) (domainPullFun a v) = coupledForm.energy u v := by
  have ht (w : FormSpace) : tagDer (domainPullFun a w) = pullTag a (tagDer w) :=
    congrArg (fun z : XH × XK => z.2.1) (domainPullFun_triple a w)
  have ho (w : FormSpace) : otherDer (domainPullFun a w) = pullOther a (otherDer w) :=
    congrArg (fun z : XH × XK => z.2.2) (domainPullFun_triple a w)
  simp only [coupledForm_energy_eq, ht, ho, LinearIsometryEquiv.inner_map_map]

private def domainPullLinear (a : ℂ) : FormSpace →ₗ[ℝ] FormSpace where
  toFun := domainPullFun a
  map_add' u v := coupledForm.injective (by simp only [domainPullFun_incl, map_add])
  map_smul' c u := coupledForm.injective (by simp only [domainPullFun_incl, map_smul,
    RingHom.id_apply])

private theorem domainPullFun_neg (a : ℂ) (u : FormSpace) :
    domainPullFun (-a) (domainPullFun a u) = u :=
  coupledForm.injective (by simp only [domainPullFun_incl, pullValue_neg])

/-- The onto translation isometry of the closed form domain with its graph norm. -/
def domainPull (a : ℂ) : FormSpace ≃ₗᵢ[ℝ] FormSpace := by
  refine LinearIsometryEquiv.ofLinearIsometry ⟨domainPullLinear a, ?_⟩
    (domainPullLinear (-a)) ?_ ?_
  · intro u
    change ‖domainPullFun a u‖ = ‖u‖
    have h : ‖domainPullFun a u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [coupledForm.graph_norm_sq, coupledForm.graph_norm_sq,
        domainPullFun_incl, (pullValue a).norm_map, domainPullFun_energy]
    nlinarith [norm_nonneg (domainPullFun a u), norm_nonneg u]
  · ext1 u
    change domainPullFun a (domainPullFun (-a) u) = u
    simpa only [neg_neg] using domainPullFun_neg (-a) u
  · ext1 u
    exact domainPullFun_neg a u

theorem domainPull_triple (a : ℂ) (u : FormSpace) :
    coupledTriple (domainPull a u) = pullTriple a (coupledTriple u) :=
  domainPullFun_triple a u

theorem domainPull_incl (a : ℂ) (u : FormSpace) :
    coupledForm.incl (domainPull a u) = pullValue a (coupledForm.incl u) :=
  domainPullFun_incl a u

theorem domainPull_energy (a : ℂ) (u v : FormSpace) :
    coupledForm.energy (domainPull a u) (domainPull a v) = coupledForm.energy u v :=
  domainPullFun_energy a u v

theorem pull_resolvent (a : ℂ) (r : ℝ) (hr : 0 < r) (f : XH) :
    pullValue a (coupledForm.resolvent r hr f) = coupledForm.resolvent r hr (pullValue a f) := by
  have h : domainPull a (coupledForm.solve r hr f) =
      coupledForm.solve r hr (pullValue a f) := by
    apply coupledForm.solve_unique hr
    intro v
    obtain ⟨v, rfl⟩ := (domainPull a).surjective v
    simpa only [domainPull_incl, domainPull_energy, LinearIsometryEquiv.inner_map_map] using
      coupledForm.solve_spec r hr f v
  change _ = coupledForm.incl (coupledForm.solve r hr (pullValue a f))
  rw [← h, domainPull_incl]
  rfl

theorem pull_semigroup (a : ℂ) (t : ℝ≥0) (f : XH) :
    pullValue a (coupledForm.semigroup t f) = coupledForm.semigroup t (pullValue a f) := by
  let U := pullValue a
  let T (s : ℝ≥0) : XH →L[ℝ] XH := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coupledForm.semigroup s).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have apply_T (s : ℝ≥0) (x : XH) : T s x = U (coupledForm.semigroup s (U.symm x)) := rfl
  have hT : coupledForm.IsAssociated T := by
    constructor
    · ext x
      simp [apply_T, coupledForm.semigroup_zero]
    · intro s r
      ext x
      simp [apply_T, coupledForm.semigroup_add]
    · intro s x
      simpa only [apply_T, U.norm_map, U.symm.norm_map] using
        coupledForm.semigroup_bound s (U.symm x)
    · intro s x y
      have hh := coupledForm.semigroup_symm s (U.symm x) (U.symm y)
      rw [apply_T, apply_T, ← U.apply_symm_apply x, ← U.apply_symm_apply y]
      simp only [U.symm_apply_apply, U.inner_map_map]
      exact hh
    · intro x
      exact U.continuous.comp (coupledForm.semigroup_continuous (U.symm x))
    · intro r hr x
      calc
        _ = U (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) •
              coupledForm.semigroup t.toNNReal (U.symm x)) := by
          simpa only [apply_T, LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
            (U.toLinearIsometry.integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ)))
              (fun t : ℝ => Real.exp (-r*t) • coupledForm.semigroup t.toNNReal (U.symm x)))
        _ = _ := by
          rw [coupledForm.laplace_semigroup hr]
          exact (pull_resolvent a r hr (U.symm x)).trans (congrArg _ (U.apply_symm_apply x))
  have h := congrArg (fun A : ℝ≥0 → XH →L[ℝ] XH => A t (U f))
    (coupledForm.associated_unique hT coupledForm.isAssociated)
  simpa only [apply_T, U.symm_apply_apply] using h

private theorem translate_embedding (a : ℂ) : MeasurableEmbedding (translate a) :=
  (translateHomeomorph a).isClosedEmbedding.measurableEmbedding

theorem admissible_translate_iff (a : ℂ) (A : Set Lab) (u : FormSpace) :
    domainPull a u ∈ coupledForm.admissible (translate a ⁻¹' A) ↔
      u ∈ coupledForm.admissible A := by
  change (∀ᵐ q ∂M, translate a q ∈ A → 1 ≤ coupledForm.incl (domainPull a u) q) ↔
    (∀ᵐ q ∂M, q ∈ A → 1 ≤ coupledForm.incl u q)
  rw [domainPull_incl]
  have h := (translate_embedding a).ae_map_iff (μ := M)
    (p := fun q => q ∈ A → 1 ≤ coupledForm.incl u q)
  rw [(measurePreserving_translate a).map_eq] at h
  rw [h]
  apply eventually_congr
  filter_upwards [pullValue_ae a (coupledForm.incl u)] with q hq
  rw [hq]
  rfl

theorem capOpen_translate (a : ℂ) (A : Set Lab) :
    coupledForm.capOpen (translate a ⁻¹' A) = coupledForm.capOpen A := by
  apply le_antisymm
  · apply le_iInf
    intro u
    simpa only [(domainPull a).norm_map] using coupledForm.capOpen_le
      ((admissible_translate_iff a A u.1).mpr u.2)
  · apply le_iInf
    intro v
    obtain ⟨u, hu⟩ := (domainPull a).surjective v.1
    have had := (admissible_translate_iff a A u).mp (hu ▸ v.2)
    have hn : ‖u‖ = ‖v.1‖ := by rw [← hu, (domainPull a).norm_map]
    simpa only [hn] using coupledForm.capOpen_le had

private theorem preimage_translate_neg (a : ℂ) (A : Set Lab) :
    translate (-a) ⁻¹' (translate a ⁻¹' A) = A := by
  ext q
  change (translate a (translate (-a) q) ∈ A) ↔ q ∈ A
  rw [show translate a (translate (-a) q) = q by simpa only [neg_neg] using translate_neg (-a) q]

theorem cap_translate (a : ℂ) (A : Set Lab) :
    coupledForm.cap (translate a ⁻¹' A) = coupledForm.cap A := by
  apply le_antisymm
  · apply le_iInf
    intro O
    exact (coupledForm.cap_le_capOpen (O.2.1.preimage (continuous_translate a))
      (preimage_mono O.2.2)).trans_eq (capOpen_translate a O.1)
  · apply le_iInf
    intro O
    have h := preimage_mono (f := translate (-a)) O.2.2
    rw [preimage_translate_neg] at h
    exact (coupledForm.cap_le_capOpen (O.2.1.preimage (continuous_translate (-a))) h).trans_eq
      (capOpen_translate (-a) O.1)

theorem quasiContinuous_translate_iff (a : ℂ) (g : Lab → ℝ) :
    coupledForm.QuasiContinuous g ↔ coupledForm.QuasiContinuous (g ∘ translate a) :=
  FormTransport.quasiContinuous_iff_comp_of_closedEmbedding coupledForm coupledForm
    (translateHomeomorph a).isClosedEmbedding (fun A => (cap_translate a A).symm) g

theorem isQRep_translate_iff (a : ℂ) (f : XH) {g : Lab → ℝ} (hg : Measurable g) :
    coupledForm.IsQRep f g ↔ coupledForm.IsQRep (pullValue a f) (g ∘ translate a) :=
  FormTransport.isQRep_iff_comp coupledForm (translate_embedding a) coupledForm
    (measurePreserving_translate a) hg (quasiContinuous_translate_iff a g) (pullValue_ae a f)

end Ginibre.Dyn.CoupledTranslation
