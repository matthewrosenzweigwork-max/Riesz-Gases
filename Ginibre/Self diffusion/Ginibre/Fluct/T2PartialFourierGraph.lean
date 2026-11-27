import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2PartialFourier

/-! Closed-graph arguments for the partial Fourier transform of the coupled form. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff ENNReal Topology FourierTransform LineDeriv RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn
open Ginibre.Fluct.T2.Core

private def gradRe : Grad →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((Complex.reCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) 0))).prod
      (Complex.reCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) 1)))

private def gradIm : Grad →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((Complex.imCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) 0))).prod
      (Complex.imCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) 1)))

@[simp] private theorem gradRe_pack (a b : ℂ) : gradRe (packGrad a b) = a := by
  apply Complex.ext
  · change (packGrad a b 0).re = _
    simp [packGrad, Complex.mul_re]
  · change (packGrad a b 1).re = _
    simp [packGrad, Complex.mul_re]

@[simp] private theorem gradIm_pack (a b : ℂ) : gradIm (packGrad a b) = b := by
  apply Complex.ext
  · change (packGrad a b 0).im = _
    simp [packGrad, Complex.mul_im]
  · change (packGrad a b 1).im = _
    simp [packGrad, Complex.mul_im]

private def gradPack : ℂ × ℂ →L[ℝ] Grad :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      let P := if j = 0 then Complex.reCLM else Complex.imCLM
      (Complex.ofRealCLM.comp (P.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) +
        Complex.I • (Complex.ofRealCLM.comp (P.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))))

@[simp] private theorem gradPack_apply (a b : ℂ) : gradPack (a, b) = packGrad a b := by
  ext j
  fin_cases j <;> simp [gradPack, packGrad]

private def packLp {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    (Lp ℂ 2 μ × Lp ℂ 2 μ) →L[ℝ] Lp Grad 2 μ :=
  ((gradPack.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)).compLpL 2 μ).coprod
    ((gradPack.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).compLpL 2 μ)

private theorem packLp_ae {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (a b : Lp ℂ 2 μ) :
    ⇑(packLp μ (a,b)) =ᵐ[μ] fun x => packGrad (a x) (b x) := by
  let L := (gradPack.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)).compLpL 2 μ
  let R := (gradPack.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).compLpL 2 μ
  change ⇑(L a + R b) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (L a) (R b),
    (gradPack.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)).coeFn_compLpL a,
    (gradPack.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).coeFn_compLpL b] with x h hx hy
  rw [h, Pi.add_apply, hx, hy]
  change gradPack (a x, 0) + gradPack (0, b x) = _
  rw [← map_add]
  simp

private theorem splitPackLp {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (a b : Lp ℂ 2 μ) :
    gradRe.compLpL 2 μ (packLp μ (a,b)) = a ∧
    gradIm.compLpL 2 μ (packLp μ (a,b)) = b := by
  constructor
  · apply Lp.ext
    filter_upwards [gradRe.coeFn_compLpL (packLp μ (a,b)), packLp_ae μ a b] with x hx hp
    rw [hx, hp, gradRe_pack]
  · apply Lp.ext
    filter_upwards [gradIm.coeFn_compLpL (packLp μ (a,b)), packLp_ae μ a b] with x hx hp
    rw [hx, hp, gradIm_pack]

private theorem inclC_ae (u : CD) : ⇑(inclC u) =ᵐ[ν] valueC u := by
  filter_upwards [Lp.coeFn_add (embed ν (RF.incl u.ofLp.1))
      (Complex.I • embed ν (RF.incl u.ofLp.2)),
    Lp.coeFn_smul Complex.I (embed ν (RF.incl u.ofLp.2)),
    Complex.ofRealCLM.coeFn_compLpL (RF.incl u.ofLp.1),
    Complex.ofRealCLM.coeFn_compLpL (RF.incl u.ofLp.2)] with x hx hs h₁ h₂
  change embed ν (RF.incl u.ofLp.1) x = _ at h₁
  change embed ν (RF.incl u.ofLp.2) x = _ at h₂
  rw [inclC, hx, Pi.add_apply, hs, Pi.smul_apply, h₁, h₂]
  rfl

private theorem splitInclC (u : CD) :
    Complex.reCLM.compLpL 2 ν (inclC u) = RF.incl u.ofLp.1 ∧
    Complex.imCLM.compLpL 2 ν (inclC u) = RF.incl u.ofLp.2 := by
  constructor
  · apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (inclC u), inclC_ae u] with x hx hu
    rw [hx, hu]
    simp [valueC, Complex.mul_re]
  · apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (inclC u), inclC_ae u] with x hx hu
    rw [hx, hu]
    simp [valueC, Complex.mul_im]

private def shiftCLM (k : ℂ) : ℂ →L[ℂ] Grad :=
  ContinuousLinearMap.toSpanSingleton ℂ (freqShift k 1)

private theorem shiftCLM_apply (k f : ℂ) : shiftCLM k f = freqShift k f := by
  ext j
  fin_cases j <;> simp [shiftCLM, freqShift, mul_comm]

private def commonLp (u : CD) : Lp Grad 2 ν :=
  packLp ν (common u.ofLp.1, common u.ofLp.2)

private def occLp (u : CD) : Lp Grad 2 νs :=
  packLp νs (occ u.ofLp.1, occ u.ofLp.2)

private def tagLp (k : ℂ) (u : CD) : Lp Grad 2 ν :=
  (shiftCLM k).compLpL 2 ν (inclC u) - commonLp u

private theorem tagLp_ae (k : ℂ) (u : CD) : ⇑(tagLp k u) =ᵐ[ν] tagC k u := by
  let a := (shiftCLM k).compLpL 2 ν (inclC u)
  filter_upwards [Lp.coeFn_sub a (commonLp u), (shiftCLM k).coeFn_compLpL (inclC u),
    inclC_ae u, packLp_ae ν (common u.ofLp.1) (common u.ofLp.2)] with x hx hs hv hc
  change a x = _ at hs
  change commonLp u x = _ at hc
  change (a - commonLp u) x = _
  rw [hx, Pi.sub_apply, hs, hv, hc, shiftCLM_apply]
  rfl

private lemma continuous_inclC : Continuous inclC := by
  unfold inclC
  exact ((embed ν).continuous.comp (RF.incl.continuous.comp (WithLp.continuous_fst 2 D D))).add
    (((embed ν).continuous.comp (RF.incl.continuous.comp (WithLp.continuous_snd 2 D D))).const_smul Complex.I)

private lemma continuous_commonLp : Continuous commonLp :=
  (packLp ν).continuous.comp
    ((common.continuous.comp (WithLp.continuous_fst 2 D D)).prodMk
      (common.continuous.comp (WithLp.continuous_snd 2 D D)))

private lemma continuous_occLp : Continuous occLp :=
  (packLp νs).continuous.comp
    ((occ.continuous.comp (WithLp.continuous_fst 2 D D)).prodMk
      (occ.continuous.comp (WithLp.continuous_snd 2 D D)))

private lemma continuous_tagLp (k : ℂ) : Continuous (tagLp k) :=
  (((shiftCLM k).compLpL 2 ν).continuous.comp continuous_inclC).sub continuous_commonLp

private theorem relative_triple_limit (u : ℕ → D) (r : RelativeForm.V × RelativeForm.Der)
    (hr : Tendsto (fun n => RelativeForm.tripleCLM (u n)) atTop (𝓝 r)) :
    ∃ w : D, Tendsto u atTop (𝓝 w) := by
  have h := RelClosable.ginInf_relative_closable_pinned.2.2
  have hc : IsClosed (IBPCore.relativeSectorGraph :
      Set (RelativeForm.V × RelativeForm.Der)) := by
    have hclosed := h.2.1
    rwa [LinearPMap.IsClosed, h.1] at hclosed
  have hmem : r ∈ IBPCore.relativeSectorGraph :=
    hc.mem_of_tendsto hr (Eventually.of_forall fun n => RelativeForm.triple_mem_graph (u n))
  refine ⟨RelativeForm.ofGraph r hmem, tendsto_subtype_rng.mpr ?_⟩
  let W : RelativeForm.Weighted ≃L[ℝ] RelativeForm.V × RelativeForm.Der :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ RelativeForm.V (WithLp 2 RelativeForm.Der)).trans
      ((ContinuousLinearEquiv.refl ℝ RelativeForm.V).prodCongr
        (Units.mk0 (Real.sqrt 2) (by positivity) • WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  change Tendsto (fun n => (u n).val) atTop (𝓝 (W.symm r))
  have ht := (W.symm.continuous.tendsto r).comp hr
  simpa only [Function.comp_def, show ∀ v : D, RelativeForm.tripleCLM v = W v.val from fun _ => rfl,
    W.symm_apply_apply] using ht

private theorem fibre_triple_limit (k : ℂ) (u : ℕ → CD) (f : CV) (b : Lp Grad 2 ν)
    (z : Lp Grad 2 νs)
    (hf : Tendsto (fun n => inclC (u n)) atTop (𝓝 f))
    (hb : Tendsto (fun n => tagLp k (u n)) atTop (𝓝 b))
    (hz : Tendsto (fun n => occLp (u n)) atTop (𝓝 z)) :
    ∃ w : CD, Tendsto u atTop (𝓝 w) := by
  let c := (shiftCLM k).compLpL 2 ν f - b
  have hc : Tendsto (fun n => commonLp (u n)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, tagLp, sub_sub_cancel] using
      (((shiftCLM k).compLpL 2 ν).continuous.tendsto f |>.comp hf).sub hb
  have hfr : Tendsto (fun n => RF.incl (u n).ofLp.1) atTop (𝓝 (Complex.reCLM.compLpL 2 ν f)) := by
    simpa only [Function.comp_def, (splitInclC _).1] using
      ((Complex.reCLM.compLpL 2 ν).continuous.tendsto f).comp hf
  have hfi : Tendsto (fun n => RF.incl (u n).ofLp.2) atTop (𝓝 (Complex.imCLM.compLpL 2 ν f)) := by
    simpa only [Function.comp_def, (splitInclC _).2] using
      ((Complex.imCLM.compLpL 2 ν).continuous.tendsto f).comp hf
  have hcr : Tendsto (fun n => common (u n).ofLp.1) atTop (𝓝 (gradRe.compLpL 2 ν c)) := by
    simpa only [Function.comp_def, commonLp, (splitPackLp _ _ _).1] using
      ((gradRe.compLpL 2 ν).continuous.tendsto c).comp hc
  have hci : Tendsto (fun n => common (u n).ofLp.2) atTop (𝓝 (gradIm.compLpL 2 ν c)) := by
    simpa only [Function.comp_def, commonLp, (splitPackLp _ _ _).2] using
      ((gradIm.compLpL 2 ν).continuous.tendsto c).comp hc
  have hzr : Tendsto (fun n => occ (u n).ofLp.1) atTop (𝓝 (gradRe.compLpL 2 νs z)) := by
    simpa only [Function.comp_def, occLp, (splitPackLp _ _ _).1] using
      ((gradRe.compLpL 2 νs).continuous.tendsto z).comp hz
  have hzi : Tendsto (fun n => occ (u n).ofLp.2) atTop (𝓝 (gradIm.compLpL 2 νs z)) := by
    simpa only [Function.comp_def, occLp, (splitPackLp _ _ _).2] using
      ((gradIm.compLpL 2 νs).continuous.tendsto z).comp hz
  obtain ⟨r, hr⟩ := relative_triple_limit _ _ (hfr.prodMk_nhds (hcr.prodMk_nhds hzr))
  obtain ⟨i, hi⟩ := relative_triple_limit _ _ (hfi.prodMk_nhds (hci.prodMk_nhds hzi))
  exact ⟨WithLp.toLp 2 (r, i), (WithLp.prodContinuousLinearEquiv 2 ℝ D D).symm.continuous.continuousAt.tendsto.comp
    (hr.prodMk_nhds hi)⟩

abbrev T2FourierTriples :=
  Lp CV 2 tag × Lp (Lp Grad 2 ν) 2 tag × Lp (Lp Grad 2 νs) 2 tag

private theorem fourierRange_iff_slots (f : Lp CV 2 tag) (b : Lp (Lp Grad 2 ν) 2 tag)
    (z : Lp (Lp Grad 2 νs) 2 tag) :
    FourierRange f b z ↔
      ∃ u : ℂ → CD, AEStronglyMeasurable u tag ∧
        ∀ᵐ ξ ∂tag, f ξ = inclC (u ξ) ∧ b ξ = tagLp (angular ξ) (u ξ) ∧ z ξ = occLp (u ξ) := by
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨u, hu, he.mono ?_⟩
    rintro ξ ⟨hf, hb, hz⟩
    exact ⟨hf, Lp.ext (Filter.EventuallyEq.trans hb (tagLp_ae _ _).symm),
      Lp.ext (Filter.EventuallyEq.trans hz (packLp_ae νs _ _).symm)⟩
  · rintro ⟨u, hu, he⟩
    refine ⟨u, hu, he.mono ?_⟩
    rintro ξ ⟨hf, hb, hz⟩
    exact ⟨hf, hb.symm ▸ tagLp_ae _ _, hz.symm ▸ packLp_ae νs _ _⟩

/-- The set of measurable fibre-domain triples in the contract is closed in the
product of the three frequency-side L² spaces. -/
theorem isClosed_t2FourierRange :
    IsClosed {p : T2FourierTriples | FourierRange p.1 p.2.1 p.2.2} := by
  classical
  rw [← isSeqClosed_iff_isClosed]
  intro p x hp hx
  have hF := continuous_fst.continuousAt.tendsto.comp hx
  have hB := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hx
  have hZ := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hx
  obtain ⟨j, hj, hjae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨k, hk, hkae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hB.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨l, hl, hlae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hZ.comp hj.tendsto_atTop).comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  have he (n : ℕ) := (fourierRange_iff_slots _ _ _).mp (hp n)
  choose u hu hEq using he
  let q (n : ℕ) := j (k (l n))
  have hlim : ∀ᵐ ξ ∂tag, ∃ w : CD, Tendsto (fun n => u (q n) ξ) atTop (𝓝 w) := by
    filter_upwards [hjae, hkae, hlae, ae_all_iff.mpr hEq] with ξ hf hb hz huξ
    have hf' := (hf.comp hk.tendsto_atTop).comp hl.tendsto_atTop
    have hb' := hb.comp hl.tendsto_atTop
    apply fibre_triple_limit (angular ξ) (fun n => u (q n) ξ) (x.1 ξ) (x.2.1 ξ) (x.2.2 ξ)
    · exact hf'.congr (fun n => (huξ (q n)).1)
    · exact hb'.congr (fun n => (huξ (q n)).2.1)
    · exact hz.congr (fun n => (huξ (q n)).2.2)
  let w (ξ : ℂ) : CD :=
    if h : ∃ v : CD, Tendsto (fun n => u (q n) ξ) atTop (𝓝 v) then h.choose else 0
  have hw : ∀ᵐ ξ ∂tag, Tendsto (fun n => u (q n) ξ) atTop (𝓝 (w ξ)) :=
    hlim.mono fun ξ h => by simpa only [w, dite_eq_left h] using h.choose_spec
  apply (fourierRange_iff_slots _ _ _).mpr
  refine ⟨w, aestronglyMeasurable_of_tendsto_ae atTop (fun n => hu (q n)) hw, ?_⟩
  filter_upwards [hw, hjae, hkae, hlae, ae_all_iff.mpr hEq] with ξ hξ hf hb hz huξ
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique
      (((hf.comp hk.tendsto_atTop).comp hl.tendsto_atTop).congr (fun n => (huξ (q n)).1))
      ((continuous_inclC.tendsto _).comp hξ)
  · exact tendsto_nhds_unique
      ((hb.comp hl.tendsto_atTop).congr (fun n => (huξ (q n)).2.1))
      (((continuous_tagLp (angular ξ)).tendsto _).comp hξ)
  · exact tendsto_nhds_unique (hz.congr (fun n => (huξ (q n)).2.2))
      ((continuous_occLp.tendsto _).comp hξ)

private abbrev RealTriple := CoupledCoordinates.XH × CoupledCoordinates.XK
private abbrev SpatialTriples := Lp ℂ 2 M × Lp Grad 2 M × Lp Grad 2 (tag.prod νs)

private def packVal {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    (Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] Lp ℂ 2 μ :=
  (embed μ).coprod (Complex.I • embed μ)

private theorem packVal_ae {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (a b : Lp ℝ 2 μ) :
    ⇑(packVal μ (a,b)) =ᵐ[μ] fun x => (a x : ℂ) + Complex.I * (b x : ℂ) := by
  change ⇑(embed μ a + Complex.I • embed μ b) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (embed μ a) (Complex.I • embed μ b),
    Lp.coeFn_smul Complex.I (embed μ b), Complex.ofRealCLM.coeFn_compLpL a,
    Complex.ofRealCLM.coeFn_compLpL b] with x h hs ha hb
  change embed μ a x = _ at ha
  change embed μ b x = _ at hb
  rw [h, Pi.add_apply, hs, Pi.smul_apply, ha, hb]
  rfl

private theorem splitPackVal {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (a b : Lp ℝ 2 μ) :
    Complex.reCLM.compLpL 2 μ (packVal μ (a,b)) = a ∧
    Complex.imCLM.compLpL 2 μ (packVal μ (a,b)) = b := by
  constructor
  · apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (packVal μ (a,b)), packVal_ae μ a b] with x hx hp
    rw [hx, hp]
    simp [Complex.mul_re]
  · apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (packVal μ (a,b)), packVal_ae μ a b] with x hx hp
    rw [hx, hp]
    simp [Complex.mul_im]

private def reassoc :
    Lp ℂ 2 Ms ≃ₗᵢ[ℝ] Lp ℂ 2 (tag.prod νs) := by
  let f := measurePreserving_pointAssoc
  let e : TaggedCore.PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  let g := CoupledCoordinates.measurePreserving_pointed_assoc
  refine LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℝ pointAssoc f)
    (Lp.compMeasurePreservingₗ ℝ e g) ?_ ?_
  · ext1 v
    change Lp.compMeasurePreserving pointAssoc f (Lp.compMeasurePreserving e g v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e g v) f,
      f.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v g)] with x hx hy
    exact hx.trans hy
  · ext1 v
    change Lp.compMeasurePreserving e g (Lp.compMeasurePreserving pointAssoc f v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving pointAssoc f v) g,
      g.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v f)] with x hx hy
    exact hx.trans hy

private theorem reassoc_ae (v : Lp ℂ 2 Ms) :
    ⇑(reassoc v) =ᵐ[tag.prod νs] fun p => v (pointAssoc p) :=
  Lp.coeFn_compMeasurePreserving v measurePreserving_pointAssoc

private def spatialPack (p : RealTriple × RealTriple) : SpatialTriples :=
  (packVal M (p.1.1, p.2.1),
    packLp M (p.1.2.1, p.2.2.1),
    packLp (tag.prod νs) (reassoc p.1.2.2, reassoc p.2.2.2))

private theorem continuous_spatialPack : Continuous spatialPack := by
  unfold spatialPack
  fun_prop

private def spatialUnpack (p : SpatialTriples) : RealTriple × RealTriple :=
  ((Complex.reCLM.compLpL 2 M p.1, gradRe.compLpL 2 M p.2.1,
      reassoc.symm (gradRe.compLpL 2 (tag.prod νs) p.2.2)),
    (Complex.imCLM.compLpL 2 M p.1, gradIm.compLpL 2 M p.2.1,
      reassoc.symm (gradIm.compLpL 2 (tag.prod νs) p.2.2)))

private theorem continuous_spatialUnpack : Continuous spatialUnpack := by
  unfold spatialUnpack
  fun_prop

private theorem isClosedEmbedding_spatialPack : IsClosedEmbedding spatialPack := by
  have h : Function.LeftInverse spatialUnpack spatialPack := by
    intro p
    unfold spatialUnpack spatialPack
    rw [(splitPackVal M _ _).1, (splitPackVal M _ _).2,
      (splitPackLp M _ _).1, (splitPackLp M _ _).2,
      (splitPackLp (tag.prod νs) _ _).1, (splitPackLp (tag.prod νs) _ _).2,
      reassoc.symm_apply_apply, reassoc.symm_apply_apply]
  exact h.isClosedEmbedding continuous_spatialUnpack continuous_spatialPack

private theorem spatialPack_representatives (p : RealTriple × RealTriple) :
    (∀ᵐ a ∂M, (spatialPack p).1 a = (p.1.1 a : ℂ) + Complex.I * (p.2.1 a : ℂ)) ∧
    (∀ᵐ a ∂M, (spatialPack p).2.1 a = packGrad (p.1.2.1 a) (p.2.2.1 a)) ∧
    (∀ᵐ a ∂tag.prod νs, (spatialPack p).2.2 a =
      packGrad (p.1.2.2 (pointAssoc a)) (p.2.2.2 (pointAssoc a))) := by
  refine ⟨packVal_ae M _ _, packLp_ae M _ _, ?_⟩
  filter_upwards [packLp_ae (tag.prod νs) (reassoc p.1.2.2) (reassoc p.2.2.2),
    reassoc_ae p.1.2.2, reassoc_ae p.2.2.2] with a h h₁ h₂
  change (spatialPack p).2.2 a = _ at h
  rw [h, h₁, h₂]

private theorem spatialPack_iff (p : SpatialTriples) :
    RawJointTriple p.1 p.2.1 p.2.2 ↔
      p ∈ spatialPack '' ((CoupledCore.xyGraph.topologicalClosure : Set RealTriple) ×ˢ
        (CoupledCore.xyGraph.topologicalClosure : Set RealTriple)) := by
  rw [← CoupledForm.coupledForm_graph]
  constructor
  · rintro ⟨u, v, hf, hb, hz⟩
    let q := (CoupledForm.coupledTriple u, CoupledForm.coupledTriple v)
    have hq := spatialPack_representatives q
    refine ⟨q, ⟨mem_range_self u, mem_range_self v⟩, ?_⟩
    exact Prod.ext (Lp.ext (Filter.EventuallyEq.trans hq.1 (Filter.EventuallyEq.symm hf)))
      (Prod.ext (Lp.ext (Filter.EventuallyEq.trans hq.2.1 (Filter.EventuallyEq.symm hb))) (Lp.ext (Filter.EventuallyEq.trans hq.2.2 (Filter.EventuallyEq.symm hz))))
  · rintro ⟨q, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
    have hq : q = (CoupledForm.coupledTriple u, CoupledForm.coupledTriple v) :=
      Prod.ext hu.symm hv.symm
    rw [hq]
    exact ⟨u, v, spatialPack_representatives _⟩

/-- The closed spatial graph is the closure of pairs of actual raw core triples
after complex packing. -/
private theorem t2SpatialGraph_coreClosure (p : SpatialTriples) :
    RawJointTriple p.1 p.2.1 p.2.2 ↔
      p ∈ closure (spatialPack '' ((CoupledCore.xyGraph : Set RealTriple) ×ˢ
        (CoupledCore.xyGraph : Set RealTriple))) := by
  rw [spatialPack_iff, isClosedEmbedding_spatialPack.closure_image_eq, closure_prod_eq]
  rfl


private def fourierProduct : SpatialTriples ≃ₜ T2FourierTriples :=
  fourierData.value.toHomeomorph.prodCongr
    (fourierData.mark.toHomeomorph.prodCongr fourierData.rest.toHomeomorph)

/-- The raw coupled core in frequency space, with the real and imaginary
parts taken from pairs of actual raw dD1 triples. -/
def t2FourierCoreTriples : Set T2FourierTriples :=
  (fourierProduct ∘ spatialPack) '' ((CoupledCore.xyGraph : Set RealTriple) ×ˢ
    (CoupledCore.xyGraph : Set RealTriple))

/-- Exact characterization of the transformed spatial graph as a closed core span. -/
theorem t2FourierGraph_coreClosure (f : Lp ℂ 2 M) (b : Lp Grad 2 M)
    (z : Lp Grad 2 (tag.prod νs)) :
    RawJointTriple f b z ↔
      (fourierData.value f, fourierData.mark b, fourierData.rest z) ∈ closure t2FourierCoreTriples := by
  change RawJointTriple f b z ↔ fourierProduct (f, b, z) ∈ closure t2FourierCoreTriples
  rw [t2SpatialGraph_coreClosure (f, b, z), t2FourierCoreTriples, Set.image_comp,
    ← fourierProduct.image_closure]
  exact fourierProduct.injective.mem_set_image.symm

/-- The raw core comparison left after the closure and measurability arguments. -/
def T2FourierCoreComparisonOpen : Prop :=
  (∀ p ∈ t2FourierCoreTriples, FourierRange p.1 p.2.1 p.2.2) ∧
  (∀ p : T2FourierTriples, FourierRange p.1 p.2.1 p.2.2 → p ∈ closure t2FourierCoreTriples)

/-- The exact accepted graph obligation reduces to checking the raw coupled
core and approximating the measurable fibre fields by that core. -/
theorem t2FourierGraph_iff_coreComparison :
    F1PartialFourierGraphOpen ↔ T2FourierCoreComparisonOpen := by
  constructor
  · intro h
    have he (p : T2FourierTriples) :
        p ∈ closure t2FourierCoreTriples ↔ FourierRange p.1 p.2.1 p.2.2 := by
      obtain ⟨⟨f, b, z⟩, rfl⟩ := fourierProduct.surjective p
      exact (t2FourierGraph_coreClosure f b z).symm.trans (h f b z)
    exact ⟨fun p hp => (he p).mp (subset_closure hp), fun p hp => (he p).mpr hp⟩
  · rintro ⟨hc, ha⟩ f b z
    rw [t2FourierGraph_coreClosure]
    exact ⟨fun hp => closure_minimal hc isClosed_t2FourierRange hp, ha (fourierData.value f, fourierData.mark b, fourierData.rest z)⟩


private theorem inclC_add (u v : CD) : inclC (u + v) = inclC u + inclC v := by
  change embed ν (RF.incl (u.ofLp.1 + v.ofLp.1)) +
    Complex.I • embed ν (RF.incl (u.ofLp.2 + v.ofLp.2)) = _
  simp only [map_add, smul_add, inclC]
  abel

private theorem inclC_smul (r : ℝ) (u : CD) : inclC (r • u) = r • inclC u := by
  change embed ν (RF.incl (r • u.ofLp.1)) +
    Complex.I • embed ν (RF.incl (r • u.ofLp.2)) = _
  simp only [map_smul, smul_add, inclC]
  rw [smul_comm Complex.I r]

private theorem tagLp_add (k : ℂ) (u v : CD) :
    tagLp k (u + v) = tagLp k u + tagLp k v := by
  unfold tagLp
  rw [inclC_add, map_add]
  have h : commonLp (u + v) = commonLp u + commonLp v := by
    unfold commonLp
    change packLp ν (common (u.ofLp.1 + v.ofLp.1), common (u.ofLp.2 + v.ofLp.2)) = _
    simp only [map_add, ← Prod.mk_add_mk]
  rw [h]
  abel

private theorem tagLp_smul (k : ℂ) (r : ℝ) (u : CD) :
    tagLp k (r • u) = r • tagLp k u := by
  unfold tagLp
  rw [inclC_smul, smul_sub]
  have hs := ((shiftCLM k).compLpL 2 ν).restrictScalars ℝ |>.map_smul r (inclC u)
  change ((shiftCLM k).compLpL 2 ν) (r • inclC u) = r • ((shiftCLM k).compLpL 2 ν) (inclC u) at hs
  rw [hs]
  have h : commonLp (r • u) = r • commonLp u := by
    unfold commonLp
    change packLp ν (common (r • u.ofLp.1), common (r • u.ofLp.2)) = _
    simp only [map_smul, ← Prod.smul_mk]
  rw [h]

private theorem occLp_add (u v : CD) : occLp (u + v) = occLp u + occLp v := by
  unfold occLp
  change packLp νs (occ (u.ofLp.1 + v.ofLp.1), occ (u.ofLp.2 + v.ofLp.2)) = _
  simp only [map_add, ← Prod.mk_add_mk]

private theorem occLp_smul (r : ℝ) (u : CD) : occLp (r • u) = r • occLp u := by
  unfold occLp
  change packLp νs (occ (r • u.ofLp.1), occ (r • u.ofLp.2)) = _
  simp only [map_smul, ← Prod.smul_mk]

private def frequencyRangeSubmodule : Submodule ℝ T2FourierTriples where
  carrier := {p | FourierRange p.1 p.2.1 p.2.2}
  zero_mem' := by
    apply (fourierRange_iff_slots _ _ _).mpr
    refine ⟨fun _ => 0, aestronglyMeasurable_const, ?_⟩
    filter_upwards [Lp.coeFn_zero CV 2 tag, Lp.coeFn_zero (Lp Grad 2 ν) 2 tag,
      Lp.coeFn_zero (Lp Grad 2 νs) 2 tag] with ξ hf hb hz
    have hp {A : Type} [MeasurableSpace A] (m : Measure A) : packLp m (0,0) = 0 :=
      map_zero (packLp m)
    exact ⟨hf.trans (by simp [inclC]), hb.trans (by simp [tagLp, commonLp, inclC, hp]),
      hz.trans (by simp [occLp, hp])⟩
  add_mem' := by
    intro p q hp hq
    obtain ⟨u, hu, he⟩ := (fourierRange_iff_slots _ _ _).mp hp
    obtain ⟨v, hv, hd⟩ := (fourierRange_iff_slots _ _ _).mp hq
    apply (fourierRange_iff_slots _ _ _).mpr
    refine ⟨fun ξ => u ξ + v ξ, hu.add hv, ?_⟩
    change ∀ᵐ ξ ∂tag, (p.1 + q.1) ξ = _ ∧ (p.2.1 + q.2.1) ξ = _ ∧ (p.2.2 + q.2.2) ξ = _
    filter_upwards [he, hd, Lp.coeFn_add p.1 q.1, Lp.coeFn_add p.2.1 q.2.1,
      Lp.coeFn_add p.2.2 q.2.2] with ξ h₁ h₂ hf hb hz
    exact ⟨by simpa only [inclC_add, Pi.add_apply, h₁.1, h₂.1] using hf,
      by simpa only [tagLp_add, Pi.add_apply, h₁.2.1, h₂.2.1] using hb,
      by simpa only [occLp_add, Pi.add_apply, h₁.2.2, h₂.2.2] using hz⟩
  smul_mem' := by
    intro r p hp
    obtain ⟨u, hu, he⟩ := (fourierRange_iff_slots _ _ _).mp hp
    apply (fourierRange_iff_slots _ _ _).mpr
    refine ⟨fun ξ => r • u ξ, hu.const_smul r, ?_⟩
    change ∀ᵐ ξ ∂tag, (r • p.1) ξ = _ ∧ (r • p.2.1) ξ = _ ∧ (r • p.2.2) ξ = _
    filter_upwards [he, Lp.coeFn_smul r p.1, Lp.coeFn_smul r p.2.1,
      Lp.coeFn_smul r p.2.2] with ξ h hf hb hz
    exact ⟨by simpa only [inclC_smul, Pi.smul_apply, h.1] using hf,
      by simpa only [tagLp_smul, Pi.smul_apply, h.2.1] using hb,
      by simpa only [occLp_smul, Pi.smul_apply, h.2.2] using hz⟩

private def packedFourier : (RealTriple × RealTriple) →ₗ[ℝ] T2FourierTriples where
  toFun := fourierProduct ∘ spatialPack
  map_add' p q := by
    have hp : spatialPack (p + q) = spatialPack p + spatialPack q := by
      simp only [spatialPack, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, map_add]
    change fourierProduct (spatialPack (p + q)) =
      fourierProduct (spatialPack p) + fourierProduct (spatialPack q)
    rw [hp]
    exact Prod.ext (fourierData.value.map_add _ _) (Prod.ext
      (fourierData.mark.map_add _ _) (fourierData.rest.map_add _ _))
  map_smul' r p := by
    have hp : spatialPack (r • p) = r • spatialPack p := by
      simp only [spatialPack, Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_smul]
    change fourierProduct (spatialPack (r • p)) = r • fourierProduct (spatialPack p)
    rw [hp]
    exact Prod.ext
      ((fourierData.value.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r _)
      (Prod.ext
        ((fourierData.mark.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r _)
        ((fourierData.rest.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r _))

private theorem generator_comparison
    (h : ∀ (φ : ℂ → ℝ) (g : Conf → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0),
      let q := CoupledCore.xyGraphMap
        ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩
      packedFourier (q, 0) ∈ frequencyRangeSubmodule ∧
        packedFourier (0, q) ∈ frequencyRangeSubmodule) :
    ∀ p ∈ t2FourierCoreTriples, FourierRange p.1 p.2.1 p.2.2 := by
  rintro p ⟨⟨q, q'⟩, ⟨⟨F, hF⟩, ⟨H, hH⟩⟩, rfl⟩
  change packedFourier (q, q') ∈ frequencyRangeSubmodule
  change CoupledCore.xyGraphMap F = q at hF
  change CoupledCore.xyGraphMap H = q' at hH
  rw [← hF, ← hH, ← show (_ + _) = (CoupledCore.xyGraphMap F, CoupledCore.xyGraphMap H) from
    (show (CoupledCore.xyGraphMap F, 0) + (0, CoupledCore.xyGraphMap H) = _ by simp),
    map_add]
  have aux (T : RealTriple →ₗ[ℝ] RealTriple × RealTriple)
      (hT : ∀ (φ : ℂ → ℝ) (g : Conf → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0),
        packedFourier (T (CoupledCore.xyGraphMap
          ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩))
          ∈ frequencyRangeSubmodule) (V : CoupledCore.xyD0) :
      packedFourier (T (CoupledCore.xyGraphMap V)) ∈ frequencyRangeSubmodule := by
    let S : Submodule ℝ (TaggedCore.Lab → ℝ) :=
      Submodule.map CoupledCore.xyD0.subtype
        (frequencyRangeSubmodule.comap (packedFourier.comp (T.comp CoupledCore.xyGraphMap)))
    have hle : CoupledCore.perFactorD0 ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ, g, hφ, hc, hg, rfl⟩
      exact ⟨⟨_, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩, hT φ g hφ hc hg, rfl⟩
    rw [CoupledCore.perFactorD0_eq_xyD0] at hle
    obtain ⟨a, ha, he⟩ := hle V.property
    have hva : a = V := Subtype.ext he
    exact hva ▸ ha
  exact frequencyRangeSubmodule.add_mem
    (aux (LinearMap.inl ℝ RealTriple RealTriple) (fun φ g hφ hc hg => (h φ g hφ hc hg).1) F)
    (aux (LinearMap.inr ℝ RealTriple RealTriple) (fun φ g hφ hc hg => (h φ g hφ hc hg).2) H)


private def frequencyBall (n : ℕ) : Set ℂ := Metric.ball 0 n

private theorem measurableSet_frequencyBall (n : ℕ) : MeasurableSet (frequencyBall n) :=
  Metric.isOpen_ball.measurableSet

private def frequencyCut {H : Type*} [NormedAddCommGroup H] (n : ℕ) (f : Lp H 2 tag) :
    Lp H 2 tag :=
  ((Lp.memLp f).indicator (measurableSet_frequencyBall n)).toLp ((frequencyBall n).indicator f)

private theorem frequencyCut_ae {H : Type*} [NormedAddCommGroup H]
    (n : ℕ) (f : Lp H 2 tag) :
    ⇑(frequencyCut n f) =ᵐ[tag] (frequencyBall n).indicator f :=
  ((Lp.memLp f).indicator (measurableSet_frequencyBall n)).coeFn_toLp

private theorem frequencyCut_tendsto {H : Type*} [NormedAddCommGroup H] (f : Lp H 2 tag) :
    Tendsto (fun n => frequencyCut n f) atTop (𝓝 f) := by
  have h := Ginibre.Static.tendsto_toLp_of_dominated
    (F := fun n => (frequencyBall n).indicator f) (f := f) (h := f)
    (fun n => (Lp.memLp f).indicator (measurableSet_frequencyBall n)) (Lp.memLp f) (Lp.memLp f)
    (fun n => Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ frequencyBall n <;> simp [hξ])
    (Eventually.of_forall fun ξ => by
      obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
      have he : (fun m => (frequencyBall m).indicator f ξ) =ᶠ[atTop] fun _ : ℕ => f ξ := by
        filter_upwards [eventually_ge_atTop n] with m hm
        have hξ : ξ ∈ frequencyBall m := by
          simpa [frequencyBall, Metric.mem_ball, dist_zero_right] using
            hn.trans_le (Nat.cast_le.mpr hm)
        exact indicator_of_mem hξ _
      exact tendsto_const_nhds.congr' he.symm)
  simpa only [frequencyCut, Lp.toLp_coeFn] using h

private def cutFourierTriple (n : ℕ) (p : T2FourierTriples) : T2FourierTriples :=
  (frequencyCut n p.1, frequencyCut n p.2.1, frequencyCut n p.2.2)

/-- All three frequency-side sections vanish a.e. off one bounded disk. -/
def T2FourierBoundedSupport (p : T2FourierTriples) : Prop :=
  ∃ n : ℕ, ∀ᵐ ξ ∂tag, ξ ∉ Metric.ball (0 : ℂ) (n : ℝ) →
    p.1 ξ = 0 ∧ p.2.1 ξ = 0 ∧ p.2.2 ξ = 0

private theorem cut_supported (n : ℕ) (p : T2FourierTriples) :
    T2FourierBoundedSupport (cutFourierTriple n p) := by
  refine ⟨n, ?_⟩
  filter_upwards [frequencyCut_ae n p.1, frequencyCut_ae n p.2.1,
    frequencyCut_ae n p.2.2] with ξ hf hb hz hξ
  exact ⟨hf.trans (indicator_of_notMem hξ _),
    hb.trans (indicator_of_notMem hξ _), hz.trans (indicator_of_notMem hξ _)⟩

private theorem cut_range (n : ℕ) (p : T2FourierTriples)
    (hp : FourierRange p.1 p.2.1 p.2.2) :
    FourierRange (cutFourierTriple n p).1 (cutFourierTriple n p).2.1
      (cutFourierTriple n p).2.2 := by
  obtain ⟨u, hu, he⟩ := (fourierRange_iff_slots _ _ _).mp hp
  apply (fourierRange_iff_slots _ _ _).mpr
  refine ⟨(frequencyBall n).indicator u, hu.indicator (measurableSet_frequencyBall n), ?_⟩
  filter_upwards [he, frequencyCut_ae n p.1, frequencyCut_ae n p.2.1,
    frequencyCut_ae n p.2.2] with ξ h hf hb hz
  change (frequencyCut n p.1) ξ = _ ∧ (frequencyCut n p.2.1) ξ = _ ∧
    (frequencyCut n p.2.2) ξ = _
  rw [hf, hb, hz]
  have hzero {A : Type} [MeasurableSpace A] (m : Measure A) : packLp m (0,0) = 0 :=
    map_zero (packLp m)
  by_cases hξ : ξ ∈ frequencyBall n
  · simpa only [indicator_of_mem hξ] using h
  · simp [hξ, inclC, tagLp, commonLp, occLp, hzero]

/-- After proving closedness and frequency exhaustion, only approximation of
bounded-frequency fibre triples by transformed core triples is needed. -/
def T2FourierLocalApproximationOpen : Prop :=
  ∀ p : T2FourierTriples, FourierRange p.1 p.2.1 p.2.2 →
    T2FourierBoundedSupport p → p ∈ closure t2FourierCoreTriples

theorem t2FourierApproximation_iff_local :
    (∀ p : T2FourierTriples, FourierRange p.1 p.2.1 p.2.2 → p ∈ closure t2FourierCoreTriples) ↔
      T2FourierLocalApproximationOpen := by
  refine ⟨fun h p hp _ => h p hp, fun h p hp => ?_⟩
  have ht : Tendsto (fun n => cutFourierTriple n p) atTop (𝓝 p) :=
    (frequencyCut_tendsto p.1).prodMk_nhds
      ((frequencyCut_tendsto p.2.1).prodMk_nhds (frequencyCut_tendsto p.2.2))
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
    h (cutFourierTriple n p) (cut_range n p hp) (cut_supported n p))

private def fourierCoreTensor (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0) : RealTriple :=
  CoupledCore.xyGraphMap
    ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩

/-- Fourier image of the actual tensor triple, embedded in the real slot for
`imaginary = false` and the imaginary slot for `imaginary = true`. -/
def t2TransformedCoreTensor (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) : T2FourierTriples :=
  let q := fourierCoreTensor φ g hφ hc hg
  packedFourier (if imaginary then (0,q) else (q,0))

/-- The remaining test on individual compact smooth core tensors. -/
def T2FourierTensorRangeOpen : Prop :=
  ∀ (φ : ℂ → ℝ) (g : Conf → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0) (imaginary : Bool),
    let p := t2TransformedCoreTensor φ g hφ hc hg imaginary
    FourierRange p.1 p.2.1 p.2.2

private theorem t2TensorRange_iff_core :
    T2FourierTensorRangeOpen ↔ ∀ p ∈ t2FourierCoreTriples, FourierRange p.1 p.2.1 p.2.2 := by
  constructor
  · intro h
    apply generator_comparison
    intro φ g hφ hc hg
    exact ⟨h φ g hφ hc hg false, h φ g hφ hc hg true⟩
  · intro h φ g hφ hc hg imaginary
    apply h
    let q := fourierCoreTensor φ g hφ hc hg
    have hq : q ∈ CoupledCore.xyGraph := ⟨_, rfl⟩
    cases imaginary
    · exact ⟨(q, 0), ⟨hq, CoupledCore.xyGraph.zero_mem⟩, rfl⟩
    · exact ⟨(0, q), ⟨CoupledCore.xyGraph.zero_mem, hq⟩, rfl⟩

/-- The exact F1 graph clause reduces to single compact smooth tensors in the
forward direction and bounded-frequency fibre approximation in the reverse direction. -/
theorem t2FourierGraph_iff_tensor_local :
    F1PartialFourierGraphOpen ↔ T2FourierTensorRangeOpen ∧ T2FourierLocalApproximationOpen :=
  t2FourierGraph_iff_coreComparison.trans
    (t2TensorRange_iff_core.symm.and t2FourierApproximation_iff_local)


private theorem residualDomain_mem (g : Conf → ℝ) (hg : g ∈ CoupledCore.residualD0) :
    (GinInst.kin.trialOf g).toH3 (show Ginibre.Static.IsL2 ν νs _ from hg.2) ∈
      IBPCore.relativeSectorGraph := by
  rw [RelativeForm.relativeSectorGraph_eq_ordinary]
  exact (Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span
    (Ginibre.Static.toH3_mem_trialGraph (show GinInst.kin.trialOf g ∈
      GinInst.kin.trials Ginibre.Core.Csector from ⟨g, hg.1, rfl⟩) hg.2))

private def residualDomain (g : Conf → ℝ) (hg : g ∈ CoupledCore.residualD0) : D :=
  RelativeForm.ofGraph _ (residualDomain_mem g hg)

private theorem residualDomain_ae (g : Conf → ℝ) (hg : g ∈ CoupledCore.residualD0) :
    ⇑(RF.incl (residualDomain g hg)) =ᵐ[ν] g ∧
    ⇑(common (residualDomain g hg)) =ᵐ[ν] GinInst.kin.D g ∧
    ⇑(occ (residualDomain g hg)) =ᵐ[νs] GinInst.kin.grad g := by
  let t := GinInst.kin.trialOf g
  have ht : Ginibre.Static.IsL2 ν νs t := hg.2
  have h : RelativeForm.tripleCLM (residualDomain g hg) = t.toH3 ht :=
    RelativeForm.triple_ofGraph _ (residualDomain_mem g hg)
  change ⇑(RelativeForm.tripleCLM (residualDomain g hg)).1 =ᵐ[ν] g ∧
    ⇑(RelativeForm.tripleCLM (residualDomain g hg)).2.1 =ᵐ[ν] GinInst.kin.D g ∧
    ⇑(RelativeForm.tripleCLM (residualDomain g hg)).2.2 =ᵐ[νs] GinInst.kin.grad g
  rw [h]
  exact ⟨ht.1.coeFn_toLp, ht.2.1.coeFn_toLp, ht.2.2.coeFn_toLp⟩

private def scaleDomain (v : D) (c : ℂ) : CD :=
  WithLp.toLp 2 (c.re • v, c.im • v)

private theorem continuous_scaleDomain (v : D) : Continuous (scaleDomain v) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ D D).symm.continuous.comp
    ((Complex.continuous_re.smul continuous_const).prodMk
      (Complex.continuous_im.smul continuous_const))

private theorem valueC_scaleDomain (v : D) (c : ℂ) :
    valueC (scaleDomain v c) =ᵐ[ν] fun x => c * (RF.incl v x : ℂ) := by
  have h₁ := Lp.coeFn_smul c.re (RF.incl v)
  have h₂ := Lp.coeFn_smul c.im (RF.incl v)
  filter_upwards [h₁, h₂] with x hx hy
  change ((RF.incl (c.re • v) x : ℝ) : ℂ) +
      Complex.I * ((RF.incl (c.im • v) x : ℝ) : ℂ) = _
  rw [map_smul, map_smul, hx, hy]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  trans ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (RF.incl v x : ℂ)
  · ring
  · rw [Complex.re_add_im]

private theorem packGrad_real_smul (c : ℂ) (g : ℂ) :
    packGrad (c.re • g) (c.im • g) = c • packGrad g 0 := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packGrad, Complex.mul_re, Complex.mul_im]

private theorem common_scaleDomain (v : D) (c : ℂ) :
    (fun x => packGrad (common (scaleDomain v c).ofLp.1 x) (common (scaleDomain v c).ofLp.2 x))
      =ᵐ[ν] fun x => c • packGrad (common v x) 0 := by
  filter_upwards [Lp.coeFn_smul c.re (common v), Lp.coeFn_smul c.im (common v)] with x hx hy
  change packGrad (common (c.re • v) x) (common (c.im • v) x) = _
  rw [map_smul, map_smul, hx, hy]
  exact packGrad_real_smul c (common v x)

private theorem occ_scaleDomain (v : D) (c : ℂ) :
    occC (scaleDomain v c) =ᵐ[νs] fun p => c • packGrad (occ v p) 0 := by
  filter_upwards [Lp.coeFn_smul c.re (occ v), Lp.coeFn_smul c.im (occ v)] with p hx hy
  change packGrad (occ (c.re • v) p) (occ (c.im • v) p) = _
  rw [map_smul, map_smul, hx, hy]
  exact packGrad_real_smul c (occ v p)

private theorem rankOne_memLp {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure A) [SFinite μ] (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μ) :
    MemLp (fun p : ℂ × A => a p.1 • b p.2) 2 (tag.prod μ) := by
  let : tag.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / Real.pi))) ENNReal.ofReal_ne_top
  have ha := a.memLp 2 tag
  have hb := Lp.memLp b
  refine (memLp_two_iff_integrable_sq_norm
    ((ha.aestronglyMeasurable.comp_fst (ν := μ)).smul
      (hb.aestronglyMeasurable.comp_snd (μ := tag)))).mpr ?_
  change Integrable (fun p : ℂ × A => ‖a p.1 • b p.2‖ ^ 2) (tag.prod μ)
  simp only [norm_smul, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).mul_prod
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)

private def rankOne {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure A) [SFinite μ] (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μ) :
    Lp E 2 (tag.prod μ) :=
  (rankOne_memLp μ a b).toLp _

private theorem rankOne_ae {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure A) [SFinite μ] (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μ) :
    ⇑(rankOne μ a b) =ᵐ[tag.prod μ] fun p => a p.1 • b p.2 :=
  (rankOne_memLp μ a b).coeFn_toLp

private theorem rankOne_fourier {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure A) [SFinite μ] (U : FourierIso A E μ)
    (hU : PinnedFourier μ U) (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μ) :
    ∀ᵐ ξ ∂tag, U (rankOne μ a b) ξ = negFourier a ξ • b :=
  hU a b (rankOne_memLp μ a b)


private def tensorMode (imaginary : Bool) : ℂ :=
  if imaginary then Complex.I else 1

private def complexTagFactor (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (imaginary : Bool) : SchwartzMap ℂ ℂ :=
  tensorMode imaginary • (hc.toSchwartzMap hφ).postcompCLM Complex.ofRealCLM

private theorem complexTagFactor_apply (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (imaginary : Bool) (x : ℂ) :
    complexTagFactor φ hφ hc imaginary x = tensorMode imaginary * (φ x : ℂ) := rfl

/-- The canonical relative-domain field of one actual compact smooth core tensor. -/
def t2TensorField (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) (ξ : ℂ) : CD :=
  scaleDomain (residualDomain g hg) (negFourier (complexTagFactor φ hφ hc imaginary) ξ)

private theorem continuous_tensorField (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) : Continuous (t2TensorField φ g hφ hc hg imaginary) := by
  unfold t2TensorField
  simp_rw [negFourier_eq_fourier]
  exact (continuous_scaleDomain _).comp (𝓕 (complexTagFactor φ hφ hc imaginary)).continuous

private theorem packGrad_mode (b : Bool) (v : ℂ) :
    (if b then packGrad 0 v else packGrad v 0) = tensorMode b • packGrad v 0 := by
  cases b
  · simp [tensorMode]
  · simpa [tensorMode] using (packGrad_real_smul Complex.I v)

private theorem tensor_spatial_value_occ (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    let q := fourierCoreTensor φ g hφ hc hg
    let p := spatialPack (if imaginary then (0,q) else (q,0))
    let a := complexTagFactor φ hφ hc imaginary
    let v := residualDomain g hg
    p.1 = rankOne ν a (embed ν (RF.incl v)) ∧
    p.2.2 = (by
      let : SFinite νs := CoupledCoordinates.sFinite_palm_pointed
      exact rankOne νs a (packLp νs (occ v, 0))) := by
  let : SFinite νs := CoupledCoordinates.sFinite_palm_pointed
  let F : CoupledCore.xyD0 :=
    ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩
  let q := CoupledCore.xyGraphMap F
  let p := spatialPack (if imaginary then (0,q) else (q,0))
  let a := complexTagFactor φ hφ hc imaginary
  let v := residualDomain g hg
  let c := embed ν (RF.incl v)
  let z := packLp νs (occ v, 0)
  change p.1 = rankOne ν a c ∧ p.2.2 = rankOne νs a z
  have hq := CoupledCore.xyGraphMap_representatives F
  have hp := spatialPack_representatives (if imaginary then (0,q) else (q,0))
  have hvalue : ⇑p.1 =ᵐ[M] fun x =>
      tensorMode imaginary * (φ x.1 * g x.2 : ℝ) := by
    filter_upwards [hp.1, hq.1, Lp.coeFn_zero ℝ 2 M] with x hx hF h0
    cases imaginary
    · change p.1 x = (q.1 x : ℂ) + Complex.I * ((0 : Lp ℝ 2 M) x : ℂ) at hx
      rw [hx, hF, h0]
      simp [tensorMode, F]
    · change p.1 x = ((0 : Lp ℝ 2 M) x : ℂ) + Complex.I * (q.1 x : ℂ) at hx
      rw [hx, hF, h0]
      simp [tensorMode, F]
  have hZ (x : ℂ × (Conf × ℂ)) :
      CoupledCore.Z F.1 (pointAssoc x) = φ x.1 • GinInst.kin.grad g x.2 :=
    Ginibre.Static.gradient_smul_of_differentiableAt ((Ginibre.Core.guard_kin_Csector hg.1).2 x.2)
      (φ x.1)
  have hrest : ⇑p.2.2 =ᵐ[tag.prod νs] fun x =>
      (tensorMode imaginary * (φ x.1 : ℂ)) • packGrad (GinInst.kin.grad g x.2) 0 := by
    filter_upwards [hp.2.2, measurePreserving_pointAssoc.quasiMeasurePreserving.ae_eq_comp hq.2.2,
      measurePreserving_pointAssoc.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℂ 2 Ms)]
      with x hx hF h0
    change (0 : Lp ℂ 2 Ms) (pointAssoc x) = 0 at h0
    have he : (q.2.2 (pointAssoc x)) = φ x.1 • GinInst.kin.grad g x.2 :=
      hF.trans (hZ x)
    have hs (w : ℂ) : packGrad (φ x.1 • w) 0 = (φ x.1 : ℂ) • packGrad w 0 := by
      simpa using (packGrad_real_smul (φ x.1 : ℂ) w)
    change p.2.2 x = _
    cases imaginary
    · change p.2.2 x = packGrad (q.2.2 (pointAssoc x))
        ((0 : Lp ℂ 2 Ms) (pointAssoc x)) at hx
      rw [hx, h0, he, hs]
      simp [tensorMode]
    · change p.2.2 x = packGrad ((0 : Lp ℂ 2 Ms) (pointAssoc x))
        (q.2.2 (pointAssoc x)) at hx
      rw [hx, h0, he]
      rw [show packGrad 0 (φ x.1 • GinInst.kin.grad g x.2) =
        Complex.I • packGrad (φ x.1 • GinInst.kin.grad g x.2) 0 from packGrad_mode true _]
      rw [hs, smul_smul]
      rfl
  have hcval : ⇑c =ᵐ[ν] fun x => (g x : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLpL (RF.incl v)).trans
      ((residualDomain_ae g hg).1.mono fun x hx => congrArg Complex.ofReal hx)
  have hz : ⇑z =ᵐ[νs] fun x => packGrad (GinInst.kin.grad g x) 0 := by
    filter_upwards [packLp_ae νs (occ v) 0, (residualDomain_ae g hg).2.2,
      Lp.coeFn_zero ℂ 2 νs] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  constructor
  · apply Lp.ext
    filter_upwards [hvalue, rankOne_ae ν a c,
      (Measure.quasiMeasurePreserving_snd (μ := tag) (ν := ν)).ae_eq_comp hcval] with x hx hy hc'
    change c x.2 = (g x.2 : ℂ) at hc'
    refine hx.trans (?_ : _ = (rankOne ν a c) x)
    rw [hy, complexTagFactor_apply, hc', smul_eq_mul, Complex.ofReal_mul]
    ring
  · apply Lp.ext
    filter_upwards [hrest, rankOne_ae νs a z,
      (Measure.quasiMeasurePreserving_snd (μ := tag) (ν := νs)).ae_eq_comp hz] with x hx hy hz'
    change z x.2 = packGrad (GinInst.kin.grad g x.2) 0 at hz'
    rw [hx, hy, complexTagFactor_apply, hz']

/-- The value and occurrence slots of one transformed core tensor agree with
its canonical complexified relative-domain field. -/
theorem t2Tensor_value_occ (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    let p := t2TransformedCoreTensor φ g hφ hc hg imaginary
    let u := t2TensorField φ g hφ hc hg imaginary
    AEStronglyMeasurable u tag ∧
      ∀ᵐ ξ ∂tag, p.1 ξ = inclC (u ξ) ∧ (∀ᵐ x ∂νs, p.2.2 ξ x = occC (u ξ) x) := by
  let : SFinite νs := CoupledCoordinates.sFinite_palm_pointed
  let a := complexTagFactor φ hφ hc imaginary
  let v := residualDomain g hg
  have hp := tensor_spatial_value_occ φ g hφ hc hg imaginary
  let q := fourierCoreTensor φ g hφ hc hg
  let s := spatialPack (if imaginary then (0,q) else (q,0))
  let u := t2TensorField φ g hφ hc hg imaginary
  let : SecondCountableTopologyEither ℂ CD := secondCountableTopologyEither_of_left ℂ CD
  refine ⟨(continuous_tensorField φ g hφ hc hg imaginary).aestronglyMeasurable, ?_⟩
  change ∀ᵐ ξ ∂tag, fourierData.value s.1 ξ = inclC (u ξ) ∧
    (∀ᵐ x ∂νs, fourierData.rest s.2.2 ξ x = occC (u ξ) x)
  change s.1 = rankOne ν a (embed ν (RF.incl v)) ∧
    s.2.2 = rankOne νs a (packLp νs (occ v, 0)) at hp
  rw [hp.1, hp.2]
  filter_upwards [rankOne_fourier ν fourierData.value fourierData_pinned.2.1 a (embed ν (RF.incl v)),
    rankOne_fourier νs fourierData.rest fourierData_pinned.2.2.2 a (packLp νs (occ v,0))]
    with ξ hf hz
  refine ⟨hf.trans (Lp.ext ?_), ?_⟩
  · filter_upwards [Lp.coeFn_smul (negFourier a ξ) (embed ν (RF.incl v)),
      Complex.ofRealCLM.coeFn_compLpL (RF.incl v), valueC_scaleDomain v (negFourier a ξ),
      inclC_ae (u ξ)] with x h₁ h₂ h₃ h₄
    change (embed ν (RF.incl v)) x = _ at h₂
    change valueC (u ξ) x = _ at h₃
    rw [h₁, Pi.smul_apply, h₂, h₄, h₃]
    rfl
  · rw [hz]
    filter_upwards [Lp.coeFn_smul (negFourier a ξ) (packLp νs (occ v, 0)),
      packLp_ae νs (occ v) 0, Lp.coeFn_zero ℂ 2 νs,
      occ_scaleDomain v (negFourier a ξ)] with x h₁ h₂ h₃ h₄
    change occC (u ξ) x = _ at h₄
    change (0 : Lp ℂ 2 νs) x = (0 : ℂ) at h₃
    rw [h₁, Pi.smul_apply, h₂, h₃, h₄]


open private tensor_tagGrad lineDeriv_complex_of_real from Ginibre.Fluct.T2PartialFourier

private theorem negFourier_lineDeriv (a : SchwartzMap ℂ ℂ) (ξ v : ℂ) :
    negFourier (∂_{v} a) ξ =
      Complex.I * (inner ℝ (angular ξ) v : ℂ) * negFourier a ξ := by
  simp only [negFourier_eq_fourier, SchwartzMap.fourier_lineDerivOp_eq]
  have hv : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have hang : inner ℝ (angular ξ) v = (2 * Real.pi) * inner ℝ ξ v :=
    real_inner_smul_left _ _ _
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv, hang, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private theorem complexTagFactor_deriv (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (imaginary : Bool) (v x : ℂ) :
    (∂_{v} (complexTagFactor φ hφ hc imaginary)) x =
      tensorMode imaginary * (inner ℝ (gradient φ x) v : ℂ) := by
  unfold complexTagFactor
  rw [LineDeriv.lineDerivOp_smul, smul_apply, lineDeriv_complex_of_real, inner_gradient_left]
  rfl

private def dirCLM (v : ℂ) : ℂ →L[ℂ] Grad :=
  ContinuousLinearMap.toSpanSingleton ℂ (packGrad v 0)

private theorem tag_spatial_formula (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    let q := fourierCoreTensor φ g hφ hc hg
    let p := spatialPack (if imaginary then (0,q) else (q,0))
    let a := complexTagFactor φ hφ hc imaginary
    let v := residualDomain g hg
    let c := embed ν (RF.incl v)
    p.2.1 =
      rankOne ν (∂_{(1 : ℂ)} a) ((dirCLM 1).compLpL 2 ν c) +
        rankOne ν (∂_{Complex.I} a) ((dirCLM Complex.I).compLpL 2 ν c) -
        rankOne ν a (packLp ν (common v, 0)) := by
  let F : CoupledCore.xyD0 :=
    ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩
  let q := CoupledCore.xyGraphMap F
  let s := spatialPack (if imaginary then (0,q) else (q,0))
  let a := complexTagFactor φ hφ hc imaginary
  let v := residualDomain g hg
  let c := embed ν (RF.incl v)
  let d := packLp ν (common v, 0)
  let L := (dirCLM 1).compLpL 2 ν c
  let R := (dirCLM Complex.I).compLpL 2 ν c
  let b₁ := rankOne ν (∂_{(1 : ℂ)} a) L
  let b₂ := rankOne ν (∂_{Complex.I} a) R
  let b₃ := rankOne ν a d
  change (s.2.1 : Lp Grad 2 (tag.prod ν)) = b₁ + b₂ - b₃
  have hp := (spatialPack_representatives (if imaginary then (0,q) else (q,0))).2.1
  have hr := (CoupledCore.xyGraphMap_representatives F).2.1
  have hgerm (x : ℂ × Conf) :
      CoupledCore.G F.1 x = g x.2 • gradient φ x.1 - φ x.1 • GinInst.kin.D g x.2 := by
    have hh := tensor_tagGrad (hc.toSchwartzMap hφ) g x.1 x.2
    change TaggedCore.tagGrad F.1 x = g x.2 • gradient φ x.1 at hh
    have hd : CoupledCore.D F.1 x = φ x.1 • GinInst.kin.D g x.2 :=
      Ginibre.Static.gradient_smul_of_differentiableAt
        ((Ginibre.Core.guard_kin_Csector hg.1).1 x.2) (φ x.1)
    rw [CoupledCore.G, hh, hd]
  have hleft : ⇑s.2.1 =ᵐ[M] fun x => tensorMode imaginary • packGrad (CoupledCore.G F.1 x) 0 := by
    filter_upwards [hp, hr, Lp.coeFn_zero ℂ 2 M] with x hx hG h0
    cases imaginary
    · change s.2.1 x = packGrad (q.2.1 x) ((0 : Lp ℂ 2 M) x) at hx
      rw [hx, hG, h0]
      simp [tensorMode]
    · change s.2.1 x = packGrad ((0 : Lp ℂ 2 M) x) (q.2.1 x) at hx
      rw [hx, hG, h0]
      exact packGrad_mode true _
  have hcval : ⇑c =ᵐ[ν] fun x => (g x : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLpL (RF.incl v)).trans
      ((residualDomain_ae g hg).1.mono fun x hx => congrArg Complex.ofReal hx)
  have hd : ⇑d =ᵐ[ν] fun x => packGrad (GinInst.kin.D g x) 0 := by
    filter_upwards [packLp_ae ν (common v) 0, (residualDomain_ae g hg).2.1,
      Lp.coeFn_zero ℂ 2 ν] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  have hl : ⇑L =ᵐ[ν] fun x => (g x : ℂ) • packGrad 1 0 := by
    filter_upwards [(dirCLM 1).coeFn_compLpL c, hcval] with x h₁ h₂
    change L x = _ at h₁
    rw [h₁, h₂]
    rfl
  have hi : ⇑R =ᵐ[ν] fun x => (g x : ℂ) • packGrad Complex.I 0 := by
    filter_upwards [(dirCLM Complex.I).coeFn_compLpL c, hcval] with x h₁ h₂
    change R x = _ at h₁
    rw [h₁, h₂]
    rfl
  let hs := Measure.quasiMeasurePreserving_snd (μ := tag) (ν := ν)
  apply Lp.ext
  filter_upwards [hleft, Lp.coeFn_sub (b₁ + b₂) b₃, Lp.coeFn_add b₁ b₂,
    rankOne_ae ν (∂_{(1 : ℂ)} a) L, rankOne_ae ν (∂_{Complex.I} a) R, rankOne_ae ν a d,
    hs.ae_eq_comp hl, hs.ae_eq_comp hi, hs.ae_eq_comp hd] with x hx hsub hadd h₁ h₂ h₃ hL hR hD
  change L x.2 = (g x.2 : ℂ) • packGrad 1 0 at hL
  change R x.2 = (g x.2 : ℂ) • packGrad Complex.I 0 at hR
  change d x.2 = packGrad (GinInst.kin.D g x.2) 0 at hD
  refine hx.trans (?_ : _ = (b₁ + b₂ - b₃) x)
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h₁, h₂, h₃, hL, hR, hD, hgerm,
    complexTagFactor_deriv, complexTagFactor_deriv, complexTagFactor_apply]
  have hvr (w : ℂ) : inner ℝ w (1 : ℂ) = w.re := by simp [Complex.inner]
  have hvi (w : ℂ) : inner ℝ w Complex.I = w.im := by simp [Complex.inner, Complex.mul_re]
  rw [hvr, hvi]
  ext j
  fin_cases j <;>
    simp [packGrad, Complex.sub_re, Complex.sub_im, Complex.ofReal_mul, mul_sub] <;> ring

private theorem t2Tensor_tag (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    let p := t2TransformedCoreTensor φ g hφ hc hg imaginary
    let u := t2TensorField φ g hφ hc hg imaginary
    ∀ᵐ ξ ∂tag, ∀ᵐ x ∂ν, p.2.1 ξ x = tagC (angular ξ) (u ξ) x := by
  let a := complexTagFactor φ hφ hc imaginary
  let v := residualDomain g hg
  let w := t2TensorField φ g hφ hc hg imaginary
  let c := embed ν (RF.incl v)
  let d := packLp ν (common v, 0)
  let L := (dirCLM 1).compLpL 2 ν c
  let R := (dirCLM Complex.I).compLpL 2 ν c
  let b₁ := rankOne ν (∂_{(1 : ℂ)} a) L
  let b₂ := rankOne ν (∂_{Complex.I} a) R
  let b₃ := rankOne ν a d
  let U := fourierData.mark
  have hU := fourierData_pinned.2.2.1
  have he := tag_spatial_formula φ g hφ hc hg imaginary
  change ∀ᵐ ξ ∂tag, ∀ᵐ x ∂ν,
    U (spatialPack (if imaginary then (0, fourierCoreTensor φ g hφ hc hg)
      else (fourierCoreTensor φ g hφ hc hg,0))).2.1 ξ x = tagC (angular ξ) (w ξ) x
  rw [he, U.map_sub, U.map_add]
  filter_upwards [rankOne_fourier ν U hU (∂_{(1 : ℂ)} a) L,
    rankOne_fourier ν U hU (∂_{Complex.I} a) R, rankOne_fourier ν U hU a d,
    Lp.coeFn_sub (U b₁ + U b₂) (U b₃), Lp.coeFn_add (U b₁) (U b₂)]
    with ξ h₁ h₂ h₃ hsub hadd
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h₁, h₂, h₃]
  let C := negFourier a ξ
  let C₁ := negFourier (∂_{(1 : ℂ)} a) ξ
  let C₂ := negFourier (∂_{Complex.I} a) ξ
  filter_upwards [Lp.coeFn_sub (C₁ • L + C₂ • R) (C • d), Lp.coeFn_add (C₁ • L) (C₂ • R),
    Lp.coeFn_smul C₁ L, Lp.coeFn_smul C₂ R, Lp.coeFn_smul C d,
    (dirCLM 1).coeFn_compLpL c, (dirCLM Complex.I).coeFn_compLpL c,
    Complex.ofRealCLM.coeFn_compLpL (RF.incl v), packLp_ae ν (common v) 0, Lp.coeFn_zero ℂ 2 ν,
    valueC_scaleDomain v C, common_scaleDomain v C] with
      x hs ha hL hR hD hLa hRa hc' hd h0 hw hcw
  change L x = _ at hLa
  change R x = _ at hRa
  change c x = _ at hc'
  change d x = _ at hd
  change valueC (w ξ) x = _ at hw
  change packGrad (common (w ξ).ofLp.1 x) (common (w ξ).ofLp.2 x) = _ at hcw
  rw [hs, Pi.sub_apply, ha, Pi.add_apply, hL, hR, hD, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, hLa, hRa, hc', hd, h0, tagC, hw, hcw]
  dsimp only [C₁, C₂]
  rw [negFourier_lineDeriv, negFourier_lineDeriv]
  have hvr (q : ℂ) : inner ℝ q (1 : ℂ) = q.re := by simp [Complex.inner]
  have hvi (q : ℂ) : inner ℝ q Complex.I = q.im := by simp [Complex.inner, Complex.mul_re]
  rw [hvr, hvi]
  ext j
  fin_cases j <;> simp [dirCLM, packGrad, freqShift] <;> ring

/-- Every transformed raw tensor belongs to the fibre range. -/
theorem t2FourierTensorRange : T2FourierTensorRangeOpen := by
  intro φ g hφ hc hg imaginary
  obtain ⟨hu, he⟩ := t2Tensor_value_occ φ g hφ hc hg imaginary
  refine ⟨t2TensorField φ g hφ hc hg imaginary, hu, ?_⟩
  filter_upwards [he, t2Tensor_tag φ g hφ hc hg imaginary] with ξ hv ht
  exact ⟨hv.1, ht, hv.2⟩

/-- The closed coupled graph transforms into the measurable fibre-domain range. -/
theorem t2FourierGraph_forward (f : Lp ℂ 2 M) (b : Lp Grad 2 M)
    (z : Lp Grad 2 (tag.prod νs)) (h : RawJointTriple f b z) :
    FourierRange (fourierData.value f) (fourierData.mark b) (fourierData.rest z) :=
  closure_minimal (t2TensorRange_iff_core.mp t2FourierTensorRange) isClosed_t2FourierRange
    ((t2FourierGraph_coreClosure f b z).mp h)

/-- The sole remaining graph clause is approximation of bounded-frequency
fibre triples by the transformed coupled core. -/
theorem t2FourierGraph_iff_local :
    F1PartialFourierGraphOpen ↔ T2FourierLocalApproximationOpen :=
  t2FourierGraph_iff_tensor_local.trans ⟨And.right, fun h => ⟨t2FourierTensorRange, h⟩⟩


/-- The full contract at the concrete Fourier maps is equivalent to the named
bounded-frequency approximation obligation. -/
theorem t2FourierClosure_iff_local :
    F1PartialFourierClosure fourierData ↔ T2FourierLocalApproximationOpen := by
  constructor
  · exact fun h => t2FourierGraph_iff_local.mp h.2.2.2.2
  · exact fun h => ⟨fourierData_pinned.1, fourierData_pinned.2.1,
      fourierData_pinned.2.2.1, fourierData_pinned.2.2.2, t2FourierGraph_iff_local.mpr h⟩

end Ginibre.Fluct.T2
