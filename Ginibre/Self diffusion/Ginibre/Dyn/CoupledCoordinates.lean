import Ginibre.Dyn.TaggedFormCalculus

/-! The recentering of one-Campbell and pointed counting measures. -/

noncomputable section

namespace Ginibre.Dyn.CoupledCoordinates

open MeasureTheory ProbabilityTheory Set Filter
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibrePalm
open Ginibre.Dyn.TaggedCore
open scoped ENNReal NNReal Topology CompactlySupported

def tagMeasure : Measure ℂ := ENNReal.ofReal (1 / Real.pi) • volume
def M : Measure Lab := tagMeasure.prod palmLaw
def Ms : Measure PointedLab := M ⊗ₘ (confKernel.comap Prod.snd measurable_snd)

instance : SFinite tagMeasure := by unfold tagMeasure; infer_instance
instance : SFinite M := by unfold M; infer_instance

theorem sFinite_palm_pointed : SFinite GinInst.νs := by
  unfold GinInst.νs
  infer_instance

abbrev XH := Lp ℝ 2 M
abbrev XK := Lp ℂ 2 M × Lp ℂ 2 Ms

abbrev I : Lab → Lab := recentre

def J (q : Lab) : Lab := (q.1, shift q.1 q.2)

def Is (q : PointedLab) : PointedLab := (I q.1, q.2 - q.1.1)

def Js (q : PointedLab) : PointedLab := (J q.1, q.2 + q.1.1)

theorem measurable_I : Measurable I := measurable_recentre

theorem measurable_J : Measurable J := measurable_fst.prodMk measurable_shiftPair

theorem measurable_Is : Measurable Is :=
  (measurable_I.comp measurable_fst).prodMk (measurable_snd.sub measurable_fst.fst)

theorem measurable_Js : Measurable Js :=
  (measurable_J.comp measurable_fst).prodMk (measurable_snd.add measurable_fst.fst)

@[simp] theorem J_I (q : Lab) : J (I q) = q := by
  rcases q with ⟨x, ζ⟩
  simp [J, recentre, shift_shift, shift_zero]

@[simp] theorem I_J (q : Lab) : I (J q) = q := by
  rcases q with ⟨x, η⟩
  simp [J, recentre, shift_shift, shift_zero]

@[simp] theorem Js_Is (p : PointedLab) : Js (Is p) = p := by
  exact Prod.ext (J_I p.1) (sub_add_cancel _ _)

@[simp] theorem Is_Js (p : PointedLab) : Is (Js p) = p := by
  exact Prod.ext (I_J p.1) (add_sub_cancel_right _ _)

theorem map_recentre_gamma : Measure.map I Γ = M := GinInst.ginProductFormula

/-- Translation preserves the full singleton mass, including multiplicity. -/
theorem shift_singleton (a : ℂ) (ξ : Conf) (z : ℂ) :
    (shift a ξ).toMeasure {z + a} = ξ.toMeasure {z} := by
  rw [shift_apply _ _ (measurableSet_singleton _)]
  congr 1
  ext w
  simp

theorem recentre_counted_singleton (p : PointedLab) :
    (Is p).1.2.toMeasure {(Is p).2} = p.1.2.toMeasure {p.2} :=
  shift_singleton (-p.1.1) p.1.2 p.2

theorem unrecentre_counted_singleton (p : PointedLab) :
    (Js p).1.2.toMeasure {(Js p).2} = p.1.2.toMeasure {p.2} :=
  shift_singleton p.1.1 p.1.2 p.2

/-- Counted configurations and the selected residual occurrence are
translated by the same displacement. -/
theorem map_recentre_pointed : Measure.map Is Γsharp = Ms := by
  let : SFinite Γ := Ginibre.Dyn.TaggedFormCalculus.instSFiniteGamma
  have hΓs : Γsharp = Γ ⊗ₘ confKernel.comap Prod.snd measurable_snd := by
    rw [Γsharp, gammaSharp, gamma_mu]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_Is, hΓs]
  have hcomp : Measurable (fun p : PointedLab => f (Is p)) := hf.comp measurable_Is
  rw [Measure.lintegral_compProd hcomp]
  let H : Lab → ℝ≥0∞ := fun p => ∫⁻ z, f (p,z) ∂p.2.toMeasure
  have hH : Measurable H := Measurable.lintegral_kernel_prod_right
    (κ := confKernel.comap (Prod.snd : Lab → Conf) measurable_snd) hf
  calc
    _ = ∫⁻ q, H (I q) ∂Γ := by
      apply lintegral_congr
      intro q
      change (∫⁻ w, f (I q, w - q.1) ∂q.2.toMeasure) =
        (∫⁻ z, f (I q,z) ∂(shift (-q.1) q.2).toMeasure)
      rw [shift_toMeasure]
      have hh : Measurable (fun z : ℂ => f (I q,z)) :=
        hf.comp (measurable_prodMk_left (x := I q))
      exact (lintegral_map hh (measurable_add_const (-q.1))).symm
    _ = ∫⁻ q, H q ∂M := by rw [← map_recentre_gamma, lintegral_map hH measurable_I]
    _ = ∫⁻ p, f p ∂Ms :=
      (Measure.lintegral_compProd (μ := M)
        (κ := confKernel.comap (Prod.snd : Lab → Conf) measurable_snd) hf).symm

theorem map_unrecentre : Measure.map J M = Γ := by
  rw [← map_recentre_gamma, Measure.map_map measurable_J measurable_I]
  rw [show J ∘ I = id from funext J_I, Measure.map_id]

theorem map_unrecentre_pointed : Measure.map Js Ms = Γsharp := by
  rw [← map_recentre_pointed, Measure.map_map measurable_Js measurable_Is]
  rw [show Js ∘ Is = id from funext Js_Is, Measure.map_id]

/-- The pointed product disintegrates over the tag as the same Palm
occurrence measure at each tag position. -/
theorem map_pointed_assoc :
    Measure.map (MeasurableEquiv.prodAssoc : PointedLab ≃ᵐ ℂ × (Conf × ℂ)) Ms =
      tagMeasure.prod GinInst.νs := by
  let e : PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  let : SFinite GinInst.νs := sFinite_palm_pointed
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hh : Measurable (fun p : PointedLab => f (e p)) := hf.comp e.measurable
  have hinner : Measurable (fun p : Lab => ∫⁻ z, f (p.1,(p.2,z)) ∂p.2.toMeasure) :=
    Measurable.lintegral_kernel_prod_right
      (κ := confKernel.comap (Prod.snd : Lab → Conf) measurable_snd) hh
  rw [lintegral_map hf e.measurable, Ms, Measure.lintegral_compProd hh]
  change (∫⁻ x : Lab, (∫⁻ z, f (x.1,(x.2,z)) ∂x.2.toMeasure) ∂tagMeasure.prod palmLaw) = _
  rw [lintegral_prod _ hinner.aemeasurable, lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro x
  exact (Measure.lintegral_compProd (μ := palmLaw) (κ := confKernel)
    (hf.comp (measurable_prodMk_left (x := x)))).symm

theorem measurePreserving_pointed_assoc :
    MeasurePreserving (MeasurableEquiv.prodAssoc : PointedLab ≃ᵐ ℂ × (Conf × ℂ))
      Ms (tagMeasure.prod GinInst.νs) :=
  ⟨MeasurableEquiv.prodAssoc.measurable,map_pointed_assoc⟩

theorem measurePreserving_pointed_unassoc :
    MeasurePreserving (MeasurableEquiv.prodAssoc : PointedLab ≃ᵐ ℂ × (Conf × ℂ)).symm
      (tagMeasure.prod GinInst.νs) Ms :=
  measurePreserving_pointed_assoc.symm MeasurableEquiv.prodAssoc

/-- The test-integral formula for a fixed translate. -/
theorem stat_shift (a : ℂ) (ξ : Conf) (f : C_c(ℂ, ℝ)) :
    (shift a ξ).stat f = ∫ z, f (z + a) ∂ξ.toMeasure := by
  rw [Conf.stat, shift_toMeasure]
  exact integral_map (measurable_add_const a).aemeasurable
    (show AEStronglyMeasurable (fun z : ℂ => f z) _ from f.continuous.aestronglyMeasurable)

private def translatedTest (f : C_c(ℂ, ℝ)) (a : ℂ) : C_c(ℂ, ℝ) :=
  ⟨⟨fun z => f (z + a), f.continuous.comp (continuous_add_const a)⟩,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)⟩

/-- Translation acts jointly continuously for the vague topology.
The sequential criterion applies by the first-countability of Conf. -/
theorem continuous_shift_pair : Continuous (fun p : ℂ × Conf => shift p.1 p.2) := by
  apply continuous_iff_stat.mpr
  intro f
  rw [continuous_iff_seqContinuous]
  intro u p hu
  have ha : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hu
  have hξ : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hu
  let g := translatedTest f p.1
  have hfixed : Tendsto (fun n => (u n).2.stat g) atTop (𝓝 (p.2.stat g)) :=
    (continuous_stat g).continuousAt.tendsto.comp hξ
  have hfixed' : Tendsto (fun n => (u n).2.stat g) atTop (𝓝 ((shift p.1 p.2).stat f)) :=
    (stat_shift p.1 p.2 f).symm ▸ hfixed
  suffices hdiff : Tendsto (fun n => (shift (u n).1 (u n).2).stat f - (u n).2.stat g)
      atTop (𝓝 0) by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add hfixed'
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
    f.hasCompactSupport.isCompact.isBounded
  let K := Metric.closedBall (0 : ℂ) (R + (‖p.1‖ + 1))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨b,hb,_,hbI⟩ := exists_cc_between hK Metric.isOpen_ball
    (Metric.closedBall_subset_ball (lt_add_one (R + (‖p.1‖ + 1))))
  let C : ℝ := max ((p.2).stat b + 1) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ᶠ n in atTop, ((u n).2.toMeasure K).toReal ≤ C := by
    have hlim := (continuous_stat b).continuousAt.tendsto.comp hξ
    filter_upwards [hlim (Iio_mem_nhds (lt_add_one (p.2.stat b)))] with n hn
    exact (measure_le_stat (u n).2 hK hbI hb).trans
      ((le_of_lt hn).trans (le_max_left _ _))
  have hanorm : ∀ᶠ n in atTop, ‖(u n).1‖ ≤ ‖p.1‖ + 1 := by
    have ht : Tendsto (fun n => ‖(u n).1‖) atTop (𝓝 ‖p.1‖) :=
      continuous_norm.continuousAt.tendsto.comp ha
    filter_upwards [ht.eventually_lt_const (lt_add_one ‖p.1‖)] with n hn
    exact hn.le
  have hzero (a z : ℂ) (ha' : ‖a‖ ≤ ‖p.1‖ + 1) (hz : z ∉ K) : f (z+a) = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport f hne)
    have hnorm : ‖z + a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
    apply hz
    have h := norm_sub_le (z+a) a
    rw [add_sub_cancel_right] at h
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using h.trans (add_le_add hnorm ha')
  have huc := Metric.uniformContinuous_iff.mp
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := huc (ε / (2*C)) (by positivity)
  filter_upwards [ha (Metric.ball_mem_nhds _ hδ), hbound, hanorm] with n hn hbnd hnorm
  have hdiff (z : ℂ) : ‖f (z+(u n).1) - f (z+p.1)‖ ≤ ε / (2*C) := by
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hclose
    simpa [dist_add_left] using hn
  rw [dist_zero_right, stat_shift]
  change ‖(∫ z, f (z+(u n).1) ∂(u n).2.toMeasure) -
      ∫ z, g z ∂(u n).2.toMeasure‖ < ε
  have hA : Integrable (fun z => f (z+(u n).1)) (u n).2.toMeasure :=
    (u n).2.integrable (translatedTest f (u n).1)
  rw [← integral_sub hA ((u n).2.integrable g),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz => by
      change f (z+(u n).1) - f (z+p.1) = 0
      rw [hzero _ _ hnorm hz, hzero _ _ (le_add_of_nonneg_right zero_le_one) hz, sub_zero])]
  let : IsFiniteMeasure ((u n).2.toMeasure.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hdiff)).trans_lt ?_
  rw [measureReal_def, Measure.restrict_apply_univ]
  calc
    _ ≤ (ε / (2*C)) * C := mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem continuous_I : Continuous I := continuous_fst.prodMk
  (continuous_shift_pair.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd))

theorem continuous_J : Continuous J := continuous_fst.prodMk continuous_shift_pair

def recentreHomeomorph : Lab ≃ₜ Lab where
  toFun := I
  invFun := J
  left_inv := J_I
  right_inv := I_J
  continuous_toFun := continuous_I
  continuous_invFun := continuous_J

theorem continuous_Is : Continuous Is :=
  (continuous_I.comp continuous_fst).prodMk (continuous_snd.sub (continuous_fst.fst))

theorem continuous_Js : Continuous Js :=
  (continuous_J.comp continuous_fst).prodMk (continuous_snd.add (continuous_fst.fst))

def recentrePointedHomeomorph : PointedLab ≃ₜ PointedLab where
  toFun := Is
  invFun := Js
  left_inv := Js_Is
  right_inv := Is_Js
  continuous_toFun := continuous_Is
  continuous_invFun := continuous_Js

theorem measurePreserving_I : MeasurePreserving I Γ M := ⟨measurable_I,map_recentre_gamma⟩
theorem measurePreserving_J : MeasurePreserving J M Γ := ⟨measurable_J,map_unrecentre⟩
theorem measurePreserving_Is : MeasurePreserving Is Γsharp Ms := ⟨measurable_Is,map_recentre_pointed⟩
theorem measurePreserving_Js : MeasurePreserving Js Ms Γsharp := ⟨measurable_Js,map_unrecentre_pointed⟩

private def lpPull {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure A} {ν : Measure B} {f : A → B} {g : B → A}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    Lp E 2 ν ≃ₗᵢ[ℝ] Lp E 2 μ := by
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

def U0 : XH ≃ₗᵢ[ℝ] LabH := lpPull measurePreserving_I measurePreserving_J J_I I_J

def Utag : Lp ℂ 2 M ≃ₗᵢ[ℝ] Lp ℂ 2 Γ :=
  lpPull measurePreserving_I measurePreserving_J J_I I_J

def Uother : Lp ℂ 2 Ms ≃ₗᵢ[ℝ] Lp ℂ 2 Γsharp :=
  lpPull measurePreserving_Is measurePreserving_Js Js_Is Is_Js

def Uiso : (XH × XK) ≃ₗᵢ[ℝ] (LabH × LabK) where
  toLinearEquiv := U0.toLinearEquiv.prodCongr (Utag.toLinearEquiv.prodCongr Uother.toLinearEquiv)
  norm_map' := by
    intro v
    simp [Prod.norm_def]

def U : (XH × XK) ≃L[ℝ] (LabH × LabK) := Uiso.toContinuousLinearEquiv

theorem U_representatives (v : XH × XK) :
    ((U v).1 : Lab → ℝ) =ᵐ[Γ] (fun q => v.1 (I q)) ∧
    ((U v).2.1 : Lab → ℂ) =ᵐ[Γ] (fun q => v.2.1 (I q)) ∧
    ((U v).2.2 : PointedLab → ℂ) =ᵐ[Γsharp] (fun q => v.2.2 (Is q)) :=
  ⟨Lp.coeFn_compMeasurePreserving _ measurePreserving_I,
   Lp.coeFn_compMeasurePreserving _ measurePreserving_I,
   Lp.coeFn_compMeasurePreserving _ measurePreserving_Is⟩

theorem U_symm_representatives (v : LabH × LabK) :
    ((U.symm v).1 : Lab → ℝ) =ᵐ[M] (fun q => v.1 (J q)) ∧
    ((U.symm v).2.1 : Lab → ℂ) =ᵐ[M] (fun q => v.2.1 (J q)) ∧
    ((U.symm v).2.2 : PointedLab → ℂ) =ᵐ[Ms] (fun q => v.2.2 (Js q)) :=
  ⟨Lp.coeFn_compMeasurePreserving _ measurePreserving_J,
   Lp.coeFn_compMeasurePreserving _ measurePreserving_J,
   Lp.coeFn_compMeasurePreserving _ measurePreserving_Js⟩

end Ginibre.Dyn.CoupledCoordinates
