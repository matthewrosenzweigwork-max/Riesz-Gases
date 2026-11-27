import Ginibre.Limit.EdgeInfAdapters
import Ginibre.Limit.EdgeSliceInf
import Ginibre.Limit.B7Count
import Ginibre.Limit.RestrictedTransport
import Ginibre.Static.T1a

/-! # Infinite-volume exchange estimate for the Ginibre core

The selected representatives contribute one term to the ordered third Campbell integral.
On its source restriction the slice certificate controls the endpoint difference. Restricted
transport at each angle and recount at the target give the first Campbell integral. -/

namespace Ginibre.Limit.EdgeInf

open MeasureTheory Set Filter Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Finite Ginibre.Graph Ginibre.Rotation Ginibre.Static Ginibre.Core
open Ginibre.Core.SliceEnergy Ginibre.Limit.EdgeSliceInf Ginibre.Limit.EdgeInfAdapters
open Ginibre.Limit.RecountInf Ginibre.Limit.RepSel Ginibre.Limit.BadEvents Ginibre.Limit.BadInf
open GinibreLimit GinibreLimit.BoundedMark GinibreLimit.HStat GinibreLimit.GoodBridge
open GinibreLimit.RTrans GinibrePalm
open scoped ENNReal

noncomputable section

/-- Representative in disk zero, east, or north of the base site. -/
def repT (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) (ξ : Conf) : ℂ :=
  rep ξ (BadFin.diskC L i t) (L / 5)

/-- Squared difference between the two tagged views at the endpoints of the exchange. -/
def edgeSqC (e : ℂ) (g : Conf → ℝ) (y : MarkedThree) : ℝ :=
  (labC e g (y.1 1, addTwo y.2 (y.1 2) (y.1 0)) - labC e g (markViewC y)) ^ 2

private theorem measurable_edgeSqC {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) :
    Measurable (edgeSqC e g) := by
  have hm (j : Fin 3) : Measurable fun y : MarkedThree => y.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have hrest := measurable_addDirac.comp (measurable_snd.prodMk (hm 2))
  have hnext := measurable_addDirac.comp (hrest.prodMk (hm 0))
  exact (((measurable_labC hg e).comp ((hm 1).prodMk hnext)).sub
    ((measurable_labC hg e).comp measurable_markViewC)).pow_const 2

private theorem disk_subset_two {L : ℝ} (hL : 0 < L) (i : ℤ × ℤ) (t : Fin 3) :
    BadFin.disk L i t ⊆ Metric.ball (BadFin.siteC L i) (2 * L) := by
  have hc : dist (BadFin.diskC L i t) (BadFin.siteC L i) ≤ L := by
    fin_cases t <;> simp [BadFin.diskC, Complex.norm_real, abs_of_pos hL, hL.le]
  intro z hz
  have hd := dist_triangle z (BadFin.diskC L i t) (BadFin.siteC L i)
  have hz' := Metric.mem_ball.1 hz
  apply Metric.mem_ball.2
  linarith

private theorem reps_injective {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : δ < 1)
    (i : ℤ × ℤ) (ξ : Conf) (hm : ∀ j, repT L i j ξ ∈ BadFin.disk L i j) :
    Function.Injective (fun j => repT L i j ξ) := by
  let site : Fin 3 → ℤ × ℤ := ![i, i + (1, 0), i + (0, 1)]
  have hsite : Function.Injective site := by
    intro j k he
    fin_cases j <;> fin_cases k <;> simp_all [site, Prod.ext_iff]
  have hdisk (j : Fin 3) : BadFin.disk L i j = BadFin.disk L (site j) 0 := by
    fin_cases j
    · rfl
    · exact SmallFix.disk_east L i
    · exact SmallFix.disk_north L i
  intro j k he
  by_contra hj
  have hd := (B7Count.site_facts hL hM hδ (site j)).disk_disjoint (site k) (hsite.ne hj)
  rw [← hdisk j, ← hdisk k] at hd
  change repT L i j ξ = repT L i k ξ at he
  exact Set.disjoint_left.mp hd (hm j) (he.symm ▸ hm k)

open Classical in
/-- Pointwise domination by ordered occurrence triples in the source and the mark window. -/
theorem selection_dominated_inf {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : δ < 1)
    (i : ℤ × ℤ) (t : Fin 3) (ht : t ≠ 0) (g : Conf → ℝ) (e : ℂ) (ξ : Conf) :
    (if ξ ∉ bad L M δ i then ENNReal.ofReal
      ((labC e g (repT L i t ξ, eraseAt ξ (repT L i t ξ)) -
        labC e g (repT L i 0 ξ, eraseAt ξ (repT L i 0 ξ))) ^ 2) else 0) ≤
    ∑' ι : Fin 3 ↪ Occ ξ, (srcSet L (BadFin.siteC L i) M δ ∩
      marksIn 3 (Metric.ball (BadFin.siteC L i) (2 * L))).indicator
        (fun y => ENNReal.ofReal (edgeSqC e g y)) (tuple ξ ι, erase ξ ι) := by
  by_cases hgood : ξ ∉ bad L M δ i
  · rw [ite_eq_left hgood]
    have hocc (j : Fin 3) : ξ.toMeasure (BadFin.disk L i j) ≠ 0 :=
      fun hz => hgood (Or.inl (Or.inl ⟨j, hz⟩))
    have hm (j : Fin 3) := rep_mem_ball (hocc j)
    have hpos (j : Fin 3) : 0 < mult ξ (repT L i j ξ) := by
      have hz : 0 < ξ.toMeasure {repT L i j ξ} := rep_atom (hocc j)
      rw [← mult_cast] at hz
      exact_mod_cast hz
    let u : Fin 3 ↪ Occ ξ :=
      ⟨fun j => ⟨repT L i j ξ, ⟨0, hpos j⟩⟩,
        fun _ _ h => reps_injective hL hM hδ i ξ hm (congrArg Sigma.fst h)⟩
    let ι := (Equiv.swap (1 : Fin 3) t).toEmbedding.trans u
    have hzero : (ι 0).1 = repT L i 0 ξ := by
      change repT L i ((Equiv.swap 1 t) 0) ξ = _
      simp [Equiv.swap_apply_def, ht.symm]
    have hone : (ι 1).1 = repT L i t ξ := by
      change repT L i ((Equiv.swap 1 t) 1) ξ = _
      rw [Equiv.swap_apply_left]
    have hw : (tuple ξ ι, erase ξ ι) ∈ marksIn 3 (Metric.ball (BadFin.siteC L i) (2 * L)) :=
      fun j => disk_subset_two (lt_of_lt_of_le one_pos hL) i _ (hm ((Equiv.swap 1 t) j))
    have hs := (tuple_erase_mem_srcSet_iff ι hδ).2 hgood
    apply le_trans _ (ENNReal.le_tsum ι)
    rw [Set.indicator_of_mem (show _ ∈ _ ∩ _ from ⟨hs, hw⟩)]
    simp only [edgeSqC, markViewC, tuple]
    rw [addTwo_erase_cyc, addTwo_erase, hzero, hone]
  · simp [hgood]

/-- Per-triple fundamental-theorem-of-calculus bound along the compact exchange orbit. -/
theorem edgeSq_le_certC {L : ℝ} {a e : ℂ} {g : Conf → ℝ} {y : MarkedThree}
    (hp : ∀ j, y.1 j ∈ Metric.ball a (2 * L)) (hE : EdgeSliceCertC e g y) :
    ENNReal.ofReal (edgeSqC e g y) ≤ ENNReal.ofReal (12 * alpha * L ^ 2) *
      ∫⁻ s in Icc (0 : ℝ) alpha, GC e g (markViewC (phi s y)) := by
  obtain ⟨Φ, hΦ, h0, hα, hdom⟩ := hE
  have hpos (j : Fin 3) : ‖y.1 j - a‖ ≤ 2 * L := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp (hp j)).le
  have hc := continuous_gradSq_path Φ hΦ y.1
  have hI : ENNReal.ofReal (∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s y.1)) ≤
      ∫⁻ s in Icc (0 : ℝ) alpha, GC e g (markViewC (phi s y)) := by
    rw [intervalIntegral.integral_of_le alpha_pos.le, ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s => gradSq_nonneg Φ _)]
    exact (lintegral_mono_set Ioc_subset_Icc_self).trans (setLIntegral_mono' measurableSet_Icc hdom)
  change ENNReal.ofReal ((labC _ _ _ - labC _ _ _) ^ 2) ≤ _
  change Φ y.1 = labC e g (markViewC y) at h0
  rw [← hα, ← h0]
  refine (ENNReal.ofReal_le_ofReal (chain_rule_bound_twelve Φ hΦ L a y.1 hpos)).trans ?_
  have hαpos := alpha_pos
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 12 * alpha * L ^ 2)]
  exact mul_le_mul_right hI _

/-- Integrated slice estimate on the restricted third Campbell law, recounted at one mark. -/
theorem edge_sigma_le {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hδ1 : δ < 1) (a e : ℂ) {g : Conf → ℝ} (hg : g ∈ Cdist) :
    ∫⁻ y, ENNReal.ofReal (edgeSqC e g y) ∂(sigma none L a M δ : Measure MarkedThree) ≤
      ENNReal.ofReal (Cedge L δ M) *
        ∫⁻ y, T1c L a (GC e g) y ∂Gamma (ginInf : Measure Conf) 1 := by
  let σ := (sigma none L a M δ : Measure MarkedThree)
  let F := GC e g ∘ markViewC
  have hF : Measurable F := (measurable_GC hg e).comp measurable_markViewC
  have hwindow : ∀ᵐ y ∂σ, ∀ j, y.1 j ∈ Metric.ball a (2 * L) := by
    rw [show σ = (beta none a (2 * L) : Measure MarkedThree).restrict (srcSet L a M δ) from rfl]
    apply ae_restrict_of_ae
    rw [beta_coe]
    exact ae_restrict_mem (measurableSet_marksIn 3 measurableSet_ball)
  have hj : Measurable fun z : MarkedThree × ℝ => phi z.2 z.1 := by
    have hc : Continuous fun z : MarkedThree × ℝ => rot z.2 z.1.1 :=
      continuous_pi fun j => Continuous.rot_apply' continuous_snd (continuous_fst.comp continuous_fst) j
    exact hc.measurable.prodMk (measurable_snd.comp measurable_fst)
  let J := ∫⁻ y, T1c L a (GC e g) y ∂Gamma (ginInf : Measure Conf) 1
  have htarget : ∫⁻ y, F y ∂(tau none L a (K0 M + 3) : Measure MarkedThree) ≤
      ((K0 M + 3) ^ 2 : ℕ) * J :=
    (tau_le_T3c L M a (measurable_GC hg e)).trans (recount_ginInf L M a (measurable_GC hg e))
  have hangle (s : ℝ) : ∫⁻ y, F (phi s y) ∂σ ≤
      ENNReal.ofReal (R0 L δ M) * (((K0 M + 3) ^ 2 : ℕ) * J) :=
    (restricted_transport_lintegral hL hM hδ hδ1 a s hF).trans (mul_le_mul_right htarget _)
  have hα := alpha_pos
  calc
    ∫⁻ y, ENNReal.ofReal (edgeSqC e g y) ∂σ ≤ ENNReal.ofReal (12 * alpha * L ^ 2) *
        ∫⁻ y, (∫⁻ s in Icc (0 : ℝ) alpha, F (phi s y)) ∂σ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hwindow, edgeSliceAEInfC (M := M) hL hδ a e hg] with y hp hcert
      exact edgeSq_le_certC hp hcert
    _ = ENNReal.ofReal (12 * alpha * L ^ 2) *
        ∫⁻ s in Icc (0 : ℝ) alpha, ∫⁻ y, F (phi s y) ∂σ := by
      rw [lintegral_lintegral_swap (f := fun y s => F (phi s y)) (hF.comp hj).aemeasurable]
    _ ≤ ENNReal.ofReal (12 * alpha * L ^ 2) *
        ∫⁻ _s in Icc (0 : ℝ) alpha, ENNReal.ofReal (R0 L δ M) * (((K0 M + 3) ^ 2 : ℕ) * J) :=
      mul_le_mul_right (lintegral_mono hangle) _
    _ = ENNReal.ofReal (Cedge L δ M) * J := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      have hm : (((K0 M + 3) ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((K0 M + 3 : ℕ) : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [hm]
      have hR : 0 ≤ R0 L δ M := by unfold R0; positivity
      rw [Cedge, show 12 * alpha ^ 2 * L ^ 2 * R0 L δ M * ((K0 M + 3 : ℕ) : ℝ) ^ 2 =
        ((12 * alpha * L ^ 2) * alpha * R0 L δ M) * ((K0 M + 3 : ℕ) : ℝ) ^ 2 by ring]
      simp only [ENNReal.ofReal_mul (show 0 ≤ 12 * alpha * L ^ 2 * alpha * R0 L δ M by positivity),
        ENNReal.ofReal_mul (show 0 ≤ 12 * alpha * L ^ 2 * alpha by positivity),
        ENNReal.ofReal_mul (show 0 ≤ 12 * alpha * L ^ 2 by positivity)]
      ac_rfl

open Classical in
/-- Local edge estimate at either physical neighbour, with the base-good indicator. -/
theorem edge_inf {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ < 1)
    (i : ℤ × ℤ) (t : Fin 3) (ht : t ≠ 0) {g : Conf → ℝ} (hg : g ∈ Cdist) (e : ℂ) :
    ∫⁻ ξ, (if ξ ∉ bad L M δ i then ENNReal.ofReal
      ((labC e g (repT L i t ξ, eraseAt ξ (repT L i t ξ)) -
        labC e g (repT L i 0 ξ, eraseAt ξ (repT L i 0 ξ))) ^ 2) else 0) ∂(ginInf : Measure Conf) ≤
    ENNReal.ofReal (Cedge L δ M) *
      ∫⁻ q in Metric.ball (BadFin.siteC L i) (4 * L) ×ˢ (univ : Set Conf), GC e g q ∂GinInst.ginGamma := by
  let a := BadFin.siteC L i
  let S := srcSet L a M δ ∩ marksIn 3 (Metric.ball a (2 * L))
  have hs : MeasurableSet S := (measurableSet_srcSet hL a M δ).inter
    (measurableSet_marksIn 3 measurableSet_ball)
  let f := fun y => ENNReal.ofReal (edgeSqC e g y)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_edgeSqC hg e)
  refine (lintegral_mono (selection_dominated_inf hL hM hδ1 i t ht g e)).trans ?_
  rw [← lintegral_Gamma (ginInf : Measure Conf) 3 (S.indicator f) (hf.indicator hs),
    lintegral_indicator hs]
  have hσ : (sigma none L a M δ : Measure MarkedThree) = (Gamma (ginInf : Measure Conf) 3).restrict S := by
    rw [sigma_coe, beta_coe, Measure.restrict_restrict (measurableSet_srcSet hL a M δ)]
    rfl
  rw [← hσ, ← T1c_eq_ginGamma L a (measurable_GC hg e)]
  exact edge_sigma_le hL hM hδ hδ1 a e hg

/-- Correction at the centered-square representative. -/
abbrev Gg := T1a.correction

open Classical in
/-- The per-edge Campbell input to the crossing argument, for every square and fixed centre. -/
theorem hcamp_q0_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) (a : ℂ) :
    ∀ n, ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GBq0 n ω ed then (Fq0 (Gg g) n ω ed.2 - Fq0 (Gg g) n ω ed.1) ^ 2 else 0) ∂(ginInf : Measure Conf) ≤
      ENNReal.ofReal (Cedge (Place.parL q0) (Place.parD q0) (Place.parM q0)) *
        ∫⁻ q in Metric.ball a (4 * Place.parL q0) ×ˢ (univ : Set Conf),
          labGradEnergy kinD GinInst.psum (labF kinD 1 g) q.1 q.2 ∂GinInst.ginGamma := by
  intro n ed hed
  let i := Place.ιc n ed.1
  let L := Place.parL q0
  have hp := Place.par_spec q0_pos q0_lt_one
  have hm := parM_nonneg q0_pos q0_lt_one
  obtain ⟨t, ht, hrep⟩ : ∃ t : Fin 3, t ≠ 0 ∧ ∀ ξ, repQ0 n ξ ed.2 = repT L i t ξ := by
    rcases ιc_EN hed with he | hn
    · exact ⟨1, by decide, fun ξ => by simp only [repQ0, siteRep, he, diskC_east, repT, i, L]⟩
    · exact ⟨2, by decide, fun ξ => by simp only [repQ0, siteRep, hn, diskC_north, repT, i, L]⟩
  have h := edge_inf hp.1 hm hp.2.1 hp.2.2.1 i t ht hg 1
  unfold GC at h
  rw [ginNormalisation_Cdist hg 1 _ _ parL_q0_pos.le] at h
  rw [ginNormalisation_Cdist hg 1 _ _ parL_q0_pos.le]
  refine le_trans (lintegral_mono fun ξ => ?_) h
  by_cases hb : GBq0 n ξ ed
  · have hb' : ξ ∉ bad L (Place.parM q0) (Place.parD q0) i :=
      (mem_goodAt_iff _ ξ ed.1).1 hb.1
    rw [ite_eq_left hb, ite_eq_left hb']
    simp only [Gg, T1a.Fq0_correction_eq_labF, hrep, labC]
    rfl
  · simp [hb]

open Classical in
/-- Closed form of the Campbell bound, before specializing the centre and imposing an endpoint threshold. -/
def HcampQ0Cdist : Prop :=
  ∀ {g : Conf → ℝ} (_hg : g ∈ Cdist) (a : ℂ),
    ∀ n, ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GBq0 n ω ed then (Fq0 (Gg g) n ω ed.2 - Fq0 (Gg g) n ω ed.1) ^ 2 else 0) ∂(ginInf : Measure Conf) ≤
      ENNReal.ofReal (Cedge (Place.parL q0) (Place.parD q0) (Place.parM q0)) *
        ∫⁻ q in Metric.ball a (4 * Place.parL q0) ×ˢ (univ : Set Conf),
          labGradEnergy kinD GinInst.psum (labF kinD 1 g) q.1 q.2 ∂GinInst.ginGamma

theorem edgeCampbell_of_hcamp (h : HcampQ0Cdist) : T1a.EdgeCampbell :=
  fun _ hg _ _ _ n _ ed hed => h hg 0 n ed hed

/-- The static positive-action bound on the three trial graphs with the common explicit witness. -/
theorem t1a_ginibre :
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (kinD.trials Cdist)) T1a.witness ∧
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Cdist)) T1a.witness ∧
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)) T1a.witness ∧
    StaticPositiveDiffusionGuarded palmLaw GinInst.νs kinD Cdist ∧
    StaticPositiveDiffusionGuarded palmLaw GinInst.νs GinInst.kin Csector :=
  T1a.t1a_of_edgeCampbell (edgeCampbell_of_hcamp hcamp_q0_Cdist)

/-- There is no two-direction vanishing-action sequence on the physical sector graph. -/
theorem not_z1_ginibre :
    ¬ Z1 palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)) :=
  T1a.p1_not_z1 t1a_ginibre.2.2.2.2.2

end

end Ginibre.Limit.EdgeInf
