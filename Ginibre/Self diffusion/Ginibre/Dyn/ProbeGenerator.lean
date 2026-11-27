import Ginibre.Dyn.VarA4
import Ginibre.Dyn.GinForm
import Ginibre.Dyn.ConfQuasiRegular
import Ginibre.Dyn.MarkedCharts
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Tag-dependent Campbell integration by parts and the unmarked probe generator. -/

noncomputable section

namespace Ginibre.Dyn.ProbeGenerator

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open Ginibre.Dyn.UnmarkedCore
open GinibrePalm (palmLaw shift shift_shift shift_zero)
open Ginibre.Dyn.VarA4 (Γ Γwindow d_b tagDeriv)

abbrev Lab := ℂ × Conf

/-- Differentiate in the laboratory tag coordinate with the remainder fixed. -/
def tagPartial (e : ℂ) (H : Lab → ℝ) (p : Lab) : ℝ :=
  fderiv ℝ (fun x => H (x,p.2)) p.1 e

/-- Derivatives of measurable tests with differentiable tag sections are jointly
measurable, by difference quotients along the one fixed real direction. -/
theorem measurable_tagPartial (e : ℂ) {H : Lab → ℝ} (hH : Measurable H)
    (hD : ∀ ζ, Differentiable ℝ (fun x : ℂ => H (x,ζ))) :
    Measurable (tagPartial e H) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : Lab) => (t n)⁻¹ • (H (p.1 + t n • e,p.2) - H p))
    ?_ ?_
  · intro n
    exact ((hH.comp ((measurable_fst.add_const (t n • e)).prodMk measurable_snd)).sub hH).const_smul ((t n)⁻¹)
  apply tendsto_pi_nhds.2
  intro p
  simpa only [tagPartial, Function.comp_def] using
    (((hD p.2 p.1).hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right.comp ht)

private theorem tagPartial_zero_off (e : ℂ) {K : Set ℂ} (hK : IsClosed K)
    {H : Lab → ℝ} (hs : ∀ p : Lab, p.1 ∉ K → H p = 0) {p : Lab} (hp : p.1 ∉ K) :
    tagPartial e H p = 0 := by
  have hn : ∀ᶠ x in 𝓝 p.1, x ∉ K := hK.isOpen_compl.mem_nhds hp
  have he : (fun x : ℂ => H (x,p.2)) =ᶠ[𝓝 p.1] (fun _ => (0 : ℝ)) :=
    hn.mono fun x hx => hs (x,p.2) hx
  rw [tagPartial, he.fderiv_eq, fderiv_fun_const]
  rfl

private theorem supported_integral {K : Set ℂ} (_hK : MeasurableSet K)
    (H : Lab → ℝ) (hs : ∀ p : Lab, p.1 ∉ K → H p = 0) :
    (∫ p, H p ∂Γwindow K) = ∫ p, H p ∂Γ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hs p (by simpa using hp))

private theorem integrable_dot_d_b (e : ℂ) {K : Set ℂ}
    (hK : MeasurableSet K) (hb : Bornology.IsBounded K) :
    Integrable (fun p => inner ℝ e (d_b p)) (Γwindow K) := by
  exact ((innerSL ℝ e).integrable_comp (VarA4.integrable_d_b_window hK hb))

private theorem measurable_first_near {A X : Type*} [MeasurableSpace A]
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {F : A → X} (hF : Measurable F) (s : ℕ → X) (ε : ℝ)
    (h : ∀ a, ∃ n : ℕ, dist (F a) (s n) < ε) :
    Measurable (fun a => Nat.find (h a)) := by
  classical
  apply measurable_to_countable' fun n => ?_
  have hs (j : ℕ) : MeasurableSet {a | dist (F a) (s j) < ε} :=
    measurableSet_lt (hF.dist measurable_const) measurable_const
  have he : (fun a => Nat.find (h a)) ⁻¹' {n} =
      {a | dist (F a) (s n) < ε} ∩ ⋂ j : Fin n, {a | ¬ dist (F a) (s j) < ε} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun j => hb j j.isLt⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun j hj => hb ⟨j,hj⟩⟩
  rw [he]
  exact (hs n).inter (MeasurableSet.iInter fun j => (hs j).compl)

private theorem exists_section_approx (e : ℂ) {K : Set ℂ} (hK : IsCompact K)
    {H : Lab → ℝ} (hH : Measurable H)
    (hs : ∀ ζ, ContDiff ℝ ∞ (fun x : ℂ => H (x,ζ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (z : ℕ → Conf) (sel : Conf → ℕ), Measurable sel ∧
      ∀ p : Lab, p.1 ∈ K →
        ‖H (p.1,z (sel p.2)) - H p‖ ≤ ε ∧
          ‖tagPartial e H (p.1,z (sel p.2)) - tagPartial e H p‖ ≤ ε := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let pack (ζ : Conf) : C(K,ℝ) × C(K,ℝ) :=
    (⟨fun x => H (x,ζ), (hs ζ).continuous.comp continuous_subtype_val⟩,
      ⟨fun x => tagPartial e H (x,ζ),
        ((hs ζ).continuous_fderiv (by simp)).clm_apply continuous_const |>.comp continuous_subtype_val⟩)
  have hm₁ : Measurable (fun ζ => (pack ζ).1) :=
    ContinuousMap.measurable_iff_eval.2 fun x =>
      hH.comp (measurable_prodMk_left (x := (x : ℂ)))
  have hm₂ : Measurable (fun ζ => (pack ζ).2) :=
    ContinuousMap.measurable_iff_eval.2 fun x =>
      (measurable_tagPartial e hH (fun ζ => (hs ζ).differentiable (by simp))).comp
        (measurable_prodMk_left (x := (x : ℂ)))
  have hm : Measurable pack := hm₁.prodMk hm₂
  let : Nonempty (range pack) := ⟨⟨pack (ofTuple (@Fin.elim0 ℂ)), mem_range_self _⟩⟩
  obtain ⟨s,hds⟩ := exists_dense_seq (range pack)
  choose z hz using fun n => (s n).property
  have hc (ζ : Conf) : ∃ n : ℕ, dist (pack ζ) (pack (z n)) < ε := by
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hds ⟨pack ζ,mem_range_self ζ⟩ ε hε
    change dist (pack ζ) (s n).val < ε at hn
    rw [← hz n] at hn
    exact ⟨n,hn⟩
  let sel (ζ : Conf) := Nat.find (hc ζ)
  refine ⟨z,sel,measurable_first_near hm (pack ∘ z) ε hc,?_⟩
  intro p hp
  have h := (Nat.find_spec (hc p.2)).le
  rw [dist_comm, Prod.dist_eq] at h
  have ha := (ContinuousMap.dist_apply_le_dist (f := (pack (z (sel p.2))).1)
    (g := (pack p.2).1) ⟨p.1,hp⟩).trans ((le_max_left _ _).trans h)
  have hb := (ContinuousMap.dist_apply_le_dist (f := (pack (z (sel p.2))).2)
    (g := (pack p.2).2) ⟨p.1,hp⟩).trans ((le_max_right _ _).trans h)
  simp only [dist_eq_norm] at ha hb
  exact ⟨ha,hb⟩

private theorem measurable_selected {H : Lab → ℝ} (hH : Measurable H) (z : ℕ → Conf)
    {sel : Conf → ℕ} (hsel : Measurable sel) :
    Measurable (fun p : Lab => H (p.1,z (sel p.2))) :=
  hH.comp (measurable_fst.prodMk ((measurable_of_countable z).comp (hsel.comp measurable_snd)))

private theorem integral_selected_ibp (e : ℂ) {K : Set ℂ} (hK : IsCompact K)
    {H : Lab → ℝ} (hs : ∀ ζ, ContDiff ℝ ∞ (fun x : ℂ => H (x,ζ)))
    (hOff : ∀ p : Lab, p.1 ∉ K → H p = 0)
    (z : ℕ → Conf) {sel : Conf → ℕ} (hsel : Measurable sel)
    (h₁ : Integrable (fun p : Lab => H (p.1,z (sel p.2)) * inner ℝ e (d_b p)) (Γwindow K))
    (h₂ : Integrable (fun p : Lab => tagPartial e H (p.1,z (sel p.2))) (Γwindow K)) :
    (∫ p : Lab, H (p.1,z (sel p.2)) * inner ℝ e (d_b p) ∂Γwindow K) =
      -∫ p : Lab, tagPartial e H (p.1,z (sel p.2)) ∂Γwindow K := by
  let A (n : ℕ) : Set Lab := {p | sel p.2 = n}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_eq_fun (hsel.comp measurable_snd) measurable_const
  have hdis : Pairwise (Disjoint on A) := fun i j hij =>
    disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have hcover : ⋃ n, A n = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨sel p.2,rfl⟩
  have hsplit {f : Lab → ℝ} (hf : Integrable f (Γwindow K)) :
      (∫ p, f p ∂Γwindow K) = ∑' n, ∫ p in A n, f p ∂Γwindow K := by
    rw [← integral_iUnion hA hdis hf.integrableOn, hcover, Measure.restrict_univ]
  have hterm (n : ℕ) :
      (∫ p : Lab in A n, H (p.1,z (sel p.2)) * inner ℝ e (d_b p) ∂Γwindow K) =
        -∫ p : Lab in A n, tagPartial e H (p.1,z (sel p.2)) ∂Γwindow K := by
    let χ : ℂ → ℝ := fun x => H (x,z n)
    let B := {ζ : Conf | sel ζ = n}
    let b : Conf → ℝ := B.indicator 1
    have hB : MeasurableSet B := measurableSet_eq_fun hsel measurable_const
    have hc : HasCompactSupport χ := hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by_contra fun hn => hx (hOff (x,z n) hn)) hK.isClosed)
    have ht := VarA4.integral_logDerivative e (hs (z n)) hc (F := b) (measurable_const.indicator hB)
      1 (fun ζ => by by_cases hζ : ζ ∈ B <;> simp [b,hζ])
    have hI (f : Lab → ℝ) : (∫ p, f p * b p.2 ∂Γ) = ∫ p in A n, f p ∂Γ := by
      rw [← integral_indicator (hA n)]
      congr 1
      funext p
      change f p * B.indicator 1 p.2 = (A n).indicator f p
      by_cases hp : sel p.2 = n
      · rw [indicator_of_mem (show p.2 ∈ B from hp), indicator_of_mem (show p ∈ A n from hp)]
        exact mul_one _
      · rw [indicator_of_notMem (show p.2 ∉ B from hp), indicator_of_notMem (show p ∉ A n from hp),mul_zero]
    change (∫ p : Lab, χ p.1 * b p.2 * inner ℝ e (d_b p) ∂Γ) =
      -∫ p : Lab, tagDeriv e χ p.1 * b p.2 ∂Γ at ht
    have hswap : (fun p : Lab => χ p.1 * b p.2 * inner ℝ e (d_b p)) =
        (fun p : Lab => (χ p.1 * inner ℝ e (d_b p)) * b p.2) :=
      funext fun p => mul_right_comm _ _ _
    rw [hswap, hI (fun p => χ p.1 * inner ℝ e (d_b p)), hI (fun p => tagDeriv e χ p.1)] at ht
    have hR (f : Lab → ℝ) (hf : ∀ p : Lab, p.1 ∉ K → f p = 0) :
        (∫ p in A n, f p ∂Γwindow K) = ∫ p in A n, f p ∂Γ := by
      simp only [← integral_indicator (hA n)]
      apply supported_integral hK.measurableSet
      intro p hp
      simp [indicator_apply,hf p hp]
    have hX : (∫ p : Lab in A n, H (p.1,z (sel p.2)) * inner ℝ e (d_b p) ∂Γwindow K) =
        ∫ p : Lab in A n, χ p.1 * inner ℝ e (d_b p) ∂Γwindow K :=
      setIntegral_congr_fun (hA n) fun p hp => by rw [show sel p.2 = n from hp]
    have hY : (∫ p : Lab in A n, tagPartial e H (p.1,z (sel p.2)) ∂Γwindow K) =
        ∫ p : Lab in A n, tagDeriv e χ p.1 ∂Γwindow K :=
      setIntegral_congr_fun (hA n) fun p hp => by rw [show sel p.2 = n from hp]; rfl
    rw [hX,hY,hR _ (fun p hp => by rw [show χ p.1 = 0 from hOff (p.1,z n) hp,zero_mul]),
      hR (fun p => tagDeriv e χ p.1)
        (fun p hp => tagPartial_zero_off e hK.isClosed hOff (p := (p.1,z n)) hp)]
    exact ht
  rw [hsplit h₁, hsplit h₂, ← tsum_neg]
  exact tsum_congr hterm

open private finite_Γwindow from Ginibre.Dyn.VarA4

/-- The laboratory Campbell identity for jointly Borel tests with smooth tag
sections and a common compact tag support. The weighted value and tag
derivative need only be integrable. -/
theorem integral_logDerivative_tagDependent (e : ℂ) {K : Set ℂ} (hK : IsCompact K)
    {H : Lab → ℝ} (hH : Measurable H)
    (hs : ∀ ζ, ContDiff ℝ ∞ (fun x : ℂ => H (x,ζ)))
    (hOff : ∀ p : Lab, p.1 ∉ K → H p = 0)
    (h₁ : Integrable (fun p : Lab => H p * inner ℝ e (d_b p)) Γ)
    (h₂ : Integrable (tagPartial e H) Γ) :
    (∫ p : Lab, H p * inner ℝ e (d_b p) ∂Γ) = -∫ p, tagPartial e H p ∂Γ := by
  let μ := Γwindow K
  let w : Lab → ℝ := fun p => inner ℝ e (d_b p)
  let f : Lab → ℝ := fun p => H p * w p
  let g := tagPartial e H
  have hw : Integrable w μ := integrable_dot_d_b e hK.measurableSet hK.isBounded
  have hm : Measurable w := (continuous_const.inner continuous_id).measurable.comp VarA4.measurable_d_b
  have hg : Measurable g := measurable_tagPartial e hH (fun ζ => (hs ζ).differentiable (by simp))
  let : IsFiniteMeasure μ := finite_Γwindow hK.measurableSet hK.isBounded
  have hfI : Integrable f μ := h₁.integrableOn
  have hgI : Integrable g μ := h₂.integrableOn
  have hzero : (∫ p, f p ∂μ) + (∫ p, g p ∂μ) = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro δ hδ
    let C := (∫ p, ‖w p‖ ∂μ) + μ.real univ
    have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => norm_nonneg _) measureReal_nonneg
    let ε := δ / (C+1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨z,sel,hsel,hclose⟩ := exists_section_approx e hK hH hs ε hε
    let F : Lab → ℝ := fun p => H (p.1,z (sel p.2)) * w p
    let G : Lab → ℝ := fun p => g (p.1,z (sel p.2))
    have hFm : Measurable F := (measurable_selected hH z hsel).mul hm
    have hGm : Measurable G := measurable_selected hg z hsel
    have hKae : ∀ᵐ p : Lab ∂μ, p.1 ∈ K := ae_restrict_mem (hK.measurableSet.prod MeasurableSet.univ)
      |>.mono fun _ hp => hp.1
    have hFclose : ∀ᵐ p ∂μ, ‖(f-F) p‖ ≤ ε * ‖w p‖ := by
      filter_upwards [hKae] with p hp
      change ‖H p * w p - H (p.1,z (sel p.2)) * w p‖ ≤ _
      rw [← sub_mul, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hclose p hp).1 (norm_nonneg _)
    have hGclose : ∀ᵐ p ∂μ, ‖(g-G) p‖ ≤ ε := by
      filter_upwards [hKae] with p hp
      change ‖g p - g (p.1,z (sel p.2))‖ ≤ _
      rw [norm_sub_rev]
      exact (hclose p hp).2
    have hWε := hw.norm.const_mul ε
    have hFdiff : Integrable (f-F) μ :=
      hWε.mono' ((hH.mul hm).sub hFm).aestronglyMeasurable hFclose
    have hGdiff : Integrable (g-G) μ :=
      (integrable_const ε).mono' (hg.sub hGm).aestronglyMeasurable hGclose
    have hFI : Integrable F μ := by simpa only [sub_sub_cancel] using hfI.sub hFdiff
    have hGI : Integrable G μ := by simpa only [sub_sub_cancel] using hgI.sub hGdiff
    have hi := integral_selected_ibp e hK hs hOff z hsel hFI hGI
    change (∫ p, F p ∂μ) = -(∫ p, G p ∂μ) at hi
    have hf' := norm_integral_le_of_norm_le hWε hFclose
    have hg' := norm_integral_le_of_norm_le (integrable_const ε) hGclose
    simp only [Pi.sub_apply, integral_sub hfI hFI, integral_const_mul, Real.norm_eq_abs] at hf'
    simp only [Pi.sub_apply, integral_sub hgI hGI, integral_const, smul_eq_mul, Real.norm_eq_abs] at hg'
    have heq : (∫ p, f p ∂μ) + (∫ p, g p ∂μ) =
        ((∫ p, f p ∂μ) - (∫ p, F p ∂μ)) + ((∫ p, g p ∂μ) - (∫ p, G p ∂μ)) := by
      linarith
    rw [heq, zero_add]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε * C := by dsimp [C]; linarith
      _ ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
  have hfR : (∫ p, f p ∂μ) = ∫ p, f p ∂Γ :=
    supported_integral hK.measurableSet f fun p hp => by simp [f,hOff p hp]
  have hgR : (∫ p, g p ∂μ) = ∫ p, g p ∂Γ :=
    supported_integral hK.measurableSet g (fun p hp => tagPartial_zero_off e hK.isClosed hOff hp)
  rw [hfR,hgR] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

section Spatial

open Ginibre.Dyn.MarkedCharts (kappa atomLab measurable_atomLab measurable_kappa
  kappa_atomLab gamma_eq_map_particle atomLab_kappa)
open private atom_ae from Ginibre.Dyn.MarkedCharts

private theorem ae_atom_row (ξ : Conf) : ∀ᵐ x ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {x} :=
  atom_ae ξ

open private hasGradientAt_move from Ginibre.Dyn.UnmarkedCore

private theorem aeparticle {P : Conf × ℂ → Prop}
    (h : ∀ ξ, ∀ᵐ x ∂ξ.toMeasure, P (ξ,x)) (hm : MeasurableSet {p | P p}) :
    ∀ᵐ p ∂particleMeasure mu, P p :=
  (Measure.ae_compProd_iff hm).2 (Eventually.of_forall h)

private theorem ae_atom : ∀ᵐ p ∂particleMeasure mu, 1 ≤ p.1.toMeasure {p.2} := by
  apply aeparticle (fun ξ => atom_ae ξ)
  simpa only [Nat.cast_one] using
    (AtomBranches.isClosed_singleton_ge 1).measurableSet

private theorem gamma_map :
    Γ = (particleMeasure mu).map (fun p => atomLab p.1 p.2) :=
  gamma_eq_map_particle

private theorem tagSlice_eq_tuple {f : Conf → ℝ} {R : ℝ} (hl : IsLocal R f)
    (ζ : Conf) : ∃ (n : ℕ) (w : Fin n → ℂ), ∀ x,
      f (kappa (x,ζ)) = f (ofTuple (Fin.cons x w)) := by
  obtain ⟨n,w,hw⟩ := exists_tuple_restrict ζ 0 R
  refine ⟨n,w,fun x => hl _ _ ?_⟩
  have hcons : ofTuple (Fin.cons x w) = kappa (x,ofTuple w) := by
    apply Conf.ext
    change (ofTuple (Fin.cons x w)).toMeasure = (ofTuple w).toMeasure + Measure.dirac x
    simp [ofTuple_toMeasure,Ginibre.Finite.conf,Fin.sum_univ_succ,add_comm]
  rw [hcons]
  change (ζ.toMeasure + Measure.dirac x).restrict (Metric.ball 0 R) =
    ((ofTuple w).toMeasure + Measure.dirac x).restrict (Metric.ball 0 R)
  rw [Measure.restrict_add, Measure.restrict_add, ofTuple_toMeasure, ← hw,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet,inter_self]

/-- Reinsertion of a tag gives a smooth laboratory section for every sector
function, including sections through configurations with repeated points. -/
theorem contDiff_reinsert {f : Conf → ℝ} (hf : f ∈ Csector) (ζ : Conf) :
    ContDiff ℝ ∞ (fun x : ℂ => f (kappa (x,ζ))) := by
  obtain ⟨R,hR⟩ := hf.2.1
  obtain ⟨n,w,hw⟩ := tagSlice_eq_tuple hR ζ
  simp_rw [hw]
  refine (hf.2.2 (n+1)).comp (contDiff_pi.mpr fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact (contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ))
  · simp only [Fin.cons_succ]
    exact contDiff_const

/-- Inserting an absolute tag in an unmarked observable. -/
def reinsert (f : Conf → ℝ) (p : Lab) : ℝ := f (kappa p)

theorem measurable_reinsert {f : Conf → ℝ} (hf : Measurable f) :
    Measurable (reinsert f) :=
  hf.comp measurable_kappa

theorem contDiff_tagPartial (e : ℂ) {H : Lab → ℝ}
    (hs : ∀ ζ, ContDiff ℝ ∞ (fun x : ℂ => H (x,ζ))) (ζ : Conf) :
    ContDiff ℝ ∞ (fun x : ℂ => tagPartial e H (x,ζ)) :=
  ((hs ζ).fderiv_right (by simp)).clm_apply contDiff_const

theorem tagPartial_reinsert_eq (e : ℂ) {f : Conf → ℝ} (hf : f ∈ Csector)
    (p : Lab) : tagPartial e (reinsert f) p =
      inner ℝ (particleGrad f (kappa p,p.1)) e := by
  have h := hasGradientAt_move hf (kappa p,p.1)
  have he : (fun h : ℂ => f (GinInst.kin.move (kappa p,p.1) h)) =
      (fun h => reinsert f (p.1+h,p.2)) := by
    funext h
    change f (kappa (p.1+h,eraseAt (kappa p) p.1)) = f (kappa (p.1+h,p.2))
    have hh : eraseAt (kappa p) p.1 = p.2 := congrArg Prod.snd (atomLab_kappa p)
    rw [hh]
  rw [he,hasGradientAt_iff_hasFDerivAt] at h
  have ht := ((contDiff_reinsert hf p.2).differentiable (by simp) p.1).hasFDerivAt
  have hbase : HasFDerivAt (fun h : ℂ => p.1 + h) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).const_add p.1
  have ht' : HasFDerivAt (fun x : ℂ => reinsert f (x,p.2))
      (fderiv ℝ (fun x : ℂ => reinsert f (x,p.2)) p.1) (p.1+0) := by
    simpa only [add_zero,reinsert] using ht
  have hh' : HasFDerivAt (fun h : ℂ => reinsert f (p.1+h,p.2))
      (fderiv ℝ (fun x : ℂ => reinsert f (x,p.2)) p.1) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using ht'.comp 0 hbase
  rw [tagPartial, ← hh'.fderiv, h.fderiv, InnerProductSpace.toDual_apply_apply]

/-- The physical force at an absolute tag and its laboratory remainder. -/
def bLab (q : Lab) : ℂ := Force2.b (GinibrePalm.recentre q).2

theorem d_b_eq_two_bLab (q : Lab) : d_b q = (2 : ℝ) • bLab q := rfl

/-- Trace of the second tag derivative in the orthonormal real axes of ℂ. -/
def tagLaplacian (f : Conf → ℝ) (q : Lab) : ℝ :=
  tagPartial 1 (tagPartial 1 (reinsert f)) q +
    tagPartial Complex.I (tagPartial Complex.I (reinsert f)) q

/-- One term of the occurrence generator. -/
def tagGenerator (f : Conf → ℝ) (q : Lab) : ℝ :=
  (1 / 2 : ℝ) * tagLaplacian f q +
    inner ℝ (bLab q) (particleGrad f (kappa q,q.1))

/-- Lab-frame generator, integrated against each configuration's counting measure. -/
def occurrenceGenerator (f : Conf → ℝ) (ξ : Conf) : ℝ :=
  ∫ x, tagGenerator f (atomLab ξ x) ∂ξ.toMeasure

private theorem real_inner_axes (u v : ℂ) :
    inner ℝ u v = inner ℝ u (1 : ℂ) * inner ℝ v (1 : ℂ) +
      inner ℝ u Complex.I * inner ℝ v Complex.I := by
  simp [Complex.inner,Complex.mul_re,mul_comm]

theorem tagGenerator_eq_components {f : Conf → ℝ} (hf : f ∈ Csector) (q : Lab) :
    tagGenerator f q = (1/2 : ℝ) *
      ((tagPartial 1 (tagPartial 1 (reinsert f)) q +
          tagPartial 1 (reinsert f) q * inner ℝ (1 : ℂ) (d_b q)) +
        (tagPartial Complex.I (tagPartial Complex.I (reinsert f)) q +
          tagPartial Complex.I (reinsert f) q * inner ℝ Complex.I (d_b q))) := by
  rw [tagGenerator,tagLaplacian,tagPartial_reinsert_eq 1 hf,tagPartial_reinsert_eq Complex.I hf,
    d_b_eq_two_bLab,real_inner_smul_right,real_inner_smul_right,
    real_inner_axes (bLab q) (particleGrad f (kappa q,q.1)),
    real_inner_comm (bLab q) (1 : ℂ),real_inner_comm (bLab q) Complex.I]
  ring

theorem measurable_tagGenerator {f : Conf → ℝ} (hf : f ∈ Csector) :
    Measurable (tagGenerator f) := by
  have hall := contDiff_reinsert hf
  have hd (e : ℂ) := measurable_tagPartial e (measurable_reinsert hf.1) (fun ζ => (hall ζ).differentiable (by simp))
  have hs (e : ℂ) := measurable_tagPartial e (hd e)
    (fun ζ => (contDiff_tagPartial e hall ζ).differentiable (by simp))
  have hdb (e : ℂ) : Measurable (fun q => inner ℝ e (d_b q)) :=
    (continuous_const.inner continuous_id).measurable.comp VarA4.measurable_d_b
  change Measurable (fun q => tagGenerator f q)
  simp_rw [tagGenerator_eq_components hf]
  exact (((hs 1).add ((hd 1).mul (hdb 1))).add
    ((hs Complex.I).add ((hd Complex.I).mul (hdb Complex.I)))).const_mul _

theorem measurable_occurrenceGenerator {f : Conf → ℝ} (hf : f ∈ Csector) :
    Measurable (occurrenceGenerator f) := by
  have h := ((measurable_tagGenerator hf).comp measurable_atomLab).stronglyMeasurable
  change Measurable (fun ξ => ∫ x, tagGenerator f (atomLab ξ x) ∂ξ.toMeasure)
  simpa only [confKernel_apply, Function.comp_apply] using
    (h.integral_kernel_prod_right' (κ := confKernel)).measurable

/-- Uniform bounds and a common compact window for the first two diagonal
tag derivatives. The finite-probe argument below produces these bounds. -/
structure TagBounds (f : Conf → ℝ) (K : Set ℂ) where
  compact : IsCompact K
  C₁ : ℝ
  C₂ : ℝ
  first : ∀ e : ℂ, ‖e‖ = 1 → ∀ q : Lab, ‖tagPartial e (reinsert f) q‖ ≤ C₁
  second : ∀ e : ℂ, ‖e‖ = 1 → ∀ q : Lab, ‖tagPartial e (tagPartial e (reinsert f)) q‖ ≤ C₂
  first_off : ∀ e : ℂ, ‖e‖ = 1 → ∀ q : Lab, q.1 ∉ K → tagPartial e (reinsert f) q = 0

private theorem integrable_of_window {K : Set ℂ} (hK : MeasurableSet K) {F : Lab → ℝ}
    (hf : Integrable F (Γwindow K)) (hOff : ∀ p : Lab, p.1 ∉ K → F p = 0) : Integrable F Γ := by
  apply ((integrable_indicator_iff (hK.prod MeasurableSet.univ)).2 hf).congr
  exact Eventually.of_forall fun p => by
    by_cases hx : p.1 ∈ K
    · exact indicator_of_mem (show p ∈ K ×ˢ (univ : Set Conf) from ⟨hx,mem_univ _⟩) _
    · rw [indicator_of_notMem (fun hp => hx hp.1), hOff p hx]

private theorem tagPartial_memLp (e : ℂ) (f : D0Subtype mu) :
    MemLp (tagPartial e (reinsert f.val)) 2 Γ := by
  have hm : Measurable (tagPartial e (reinsert f.val)) :=
    measurable_tagPartial e (measurable_reinsert f.2.1.1)
      (fun ζ => (contDiff_reinsert f.2.1 ζ).differentiable (by simp))
  rw [gamma_map]
  apply (memLp_map_measure_iff hm.aestronglyMeasurable measurable_atomLab.aemeasurable).2
  have hg : MemLp (fun p => inner ℝ (particleGrad f.val p) e) 2 (particleMeasure mu) := by
    have := (innerSL ℝ e).comp_memLp' f.2.2.2
    simpa only [Function.comp_def,innerSL_apply_apply, real_inner_comm e] using this
  refine hg.ae_eq (ae_atom.mono fun p hp => ?_)
  change inner ℝ (particleGrad f.val p) e = tagPartial e (reinsert f.val) (atomLab p.1 p.2)
  rw [tagPartial_reinsert_eq e f.2.1, kappa_atomLab hp]
  rfl

private theorem integrate_direction (e : ℂ) (he : ‖e‖ = 1)
    (f g : D0Subtype mu) {K : Set ℂ} (hb : TagBounds f.val K)
    (C : ℝ) (hC : ∀ ξ, ‖g.val ξ‖ ≤ C) :
    Integrable (fun q : Lab => (tagPartial e (tagPartial e (reinsert f.val)) q +
        tagPartial e (reinsert f.val) q * inner ℝ e (d_b q)) * reinsert g.val q) Γ ∧
      (∫ q : Lab, (tagPartial e (tagPartial e (reinsert f.val)) q +
        tagPartial e (reinsert f.val) q * inner ℝ e (d_b q)) * reinsert g.val q ∂Γ) =
      -(∫ q : Lab, tagPartial e (reinsert f.val) q * tagPartial e (reinsert g.val) q ∂Γ) := by
  let F := reinsert f.val
  let G := reinsert g.val
  let A := tagPartial e F
  let B := tagPartial e A
  let W : Lab → ℝ := fun q => inner ℝ e (d_b q)
  let H := A * G
  have hF (ζ : Conf) : ContDiff ℝ ∞ (fun x => F (x,ζ)) := contDiff_reinsert f.2.1 ζ
  have hG (ζ : Conf) : ContDiff ℝ ∞ (fun x => G (x,ζ)) := contDiff_reinsert g.2.1 ζ
  have hmG : Measurable G := measurable_reinsert g.2.1.1
  have hmA : Measurable A := measurable_tagPartial e (measurable_reinsert f.2.1.1)
    (fun ζ => (hF ζ).differentiable (by simp))
  have hA := contDiff_tagPartial e (H := F) hF
  have hB : Measurable B := measurable_tagPartial e hmA
    (fun ζ => (hA ζ).differentiable (by simp))
  have hW : Measurable W := (continuous_const.inner continuous_id).measurable.comp VarA4.measurable_d_b
  have hH (ζ : Conf) : ContDiff ℝ ∞ (fun x : ℂ => H (x,ζ)) := (hA ζ).mul (hG ζ)
  have ho (q : Lab) (hq : q.1 ∉ K) : H q = 0 := by
    change tagPartial e (reinsert f.val) q * G q = 0
    rw [hb.first_off e he q hq,zero_mul]
  let : IsFiniteMeasure (Γwindow K) := finite_Γwindow hb.compact.measurableSet hb.compact.isBounded
  have h₁ : Integrable (H * W) Γ := by
    apply integrable_of_window hb.compact.measurableSet _ (fun q hq => by rw [Pi.mul_apply,ho q hq,zero_mul])
    exact ((integrable_dot_d_b e hb.compact.measurableSet hb.compact.isBounded).norm.const_mul
      (hb.C₁ * C)).mono' ((hmA.mul hmG).mul hW).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        change ‖(A q * G q) * W q‖ ≤ (hb.C₁ * C) * ‖W q‖
        simp_rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hb.first e he q) (hC (kappa q)) (norm_nonneg _) ((norm_nonneg _).trans (hb.first e he q)))
          (norm_nonneg _))
  have h₂ : Integrable (B * G) Γ := by
    refine integrable_of_window hb.compact.measurableSet ?_ ?_
    · exact (integrable_const (hb.C₂ * C)).mono' (hB.mul hmG).aestronglyMeasurable
        (Eventually.of_forall fun q => by
          change ‖B q * G q‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul (hb.second e he q) (hC (kappa q)) (norm_nonneg _)
            ((norm_nonneg _).trans (hb.second e he q)))
    · intro q hq
      change B q * G q = 0
      rw [show B q = 0 from tagPartial_zero_off e hb.compact.isClosed (hb.first_off e he) hq,zero_mul]
  have h₃ : Integrable (A * tagPartial e G) Γ :=
    (tagPartial_memLp e f).integrable_mul (tagPartial_memLp e g)
  have hprod : tagPartial e H = B * G + A * tagPartial e G := by
    funext q
    change fderiv ℝ (fun x : ℂ => A (x,q.2) * G (x,q.2)) q.1 e = _
    have hDA : DifferentiableAt ℝ (fun x => A (x,q.2)) q.1 := (hA q.2).differentiable (by simp) _
    have hDG : DifferentiableAt ℝ (fun x => G (x,q.2)) q.1 := (hG q.2).differentiable (by simp) _
    change fderiv ℝ ((fun x => A (x,q.2)) * (fun x => G (x,q.2))) q.1 e = _
    rw [fderiv_mul hDA hDG]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
    change A q * tagPartial e G q + G q * B q = B q * G q + A q * tagPartial e G q
    ring
  have hI := integral_logDerivative_tagDependent e hb.compact (hmA.mul hmG) hH ho h₁
    (hprod.symm ▸ h₂.add h₃)
  rw [hprod] at hI
  change (∫ q, (H * W) q ∂Γ) = -∫ q, ((B * G) + A * tagPartial e G) q ∂Γ at hI
  simp only [Pi.add_apply,integral_add h₂ h₃] at hI
  have heq : (fun q => (B q + A q * W q) * G q) = B * G + H * W := by
    funext q
    change (B q + A q * W q) * G q = B q * G q + (A q * G q) * W q
    ring
  change Integrable (fun q => (B q + A q * W q) * G q) Γ ∧
    (∫ q, (B q + A q * W q) * G q ∂Γ) = -∫ q, (A * tagPartial e G) q ∂Γ
  rw [heq]
  refine ⟨h₂.add h₁,?_⟩
  change (∫ q, (B * G) q + (H * W) q ∂Γ) = _
  rw [integral_add h₂ h₁]
  linarith

private theorem integral_to_particle {F : Lab → ℝ} (hF : Integrable F Γ) :
    Integrable (fun p : Conf × ℂ => F (atomLab p.1 p.2)) (particleMeasure mu) ∧
      (∫ q, F q ∂Γ) = ∫ p : Conf × ℂ, F (atomLab p.1 p.2) ∂particleMeasure mu := by
  rw [gamma_map] at hF ⊢
  exact ⟨hF.comp_aemeasurable measurable_atomLab.aemeasurable,
    integral_map measurable_atomLab.aemeasurable hF.aestronglyMeasurable⟩

theorem occurrenceGenerator_form_pairing_core (f g : D0Subtype mu)
    {K : Set ℂ} (hb : TagBounds f.val K) (C : ℝ) (hC : ∀ ξ, ‖g.val ξ‖ ≤ C) :
    E0 mu f.val g.val = -(∫ ξ, occurrenceGenerator f.val ξ * g.val ξ ∂mu) := by
  let F := reinsert f.val
  let G := reinsert g.val
  let A (e : ℂ) := tagPartial e F
  let B (e : ℂ) := tagPartial e (A e)
  let W (e : ℂ) (q : Lab) := inner ℝ e (d_b q)
  let L (e : ℂ) : Lab → ℝ := fun q => (B e q + A e q * W e q) * G q
  let R (e : ℂ) := A e * tagPartial e G
  have hl (e : ℂ) (he : ‖e‖ = 1) : Integrable (L e) Γ ∧
      (∫ q, L e q ∂Γ) = - ∫ q, R e q ∂Γ :=
    integrate_direction e he f g hb C hC
  obtain ⟨hi1,he1⟩ := hl 1 (by simp)
  obtain ⟨hiI,heI⟩ := hl Complex.I (by simp)
  have hr (e : ℂ) : Integrable (R e) Γ :=
    (tagPartial_memLp e f).integrable_mul (tagPartial_memLp e g)
  have htag : (fun q => tagGenerator f.val q * G q) = (1/2 : ℝ) • (L 1 + L Complex.I) := by
    funext q
    rw [tagGenerator_eq_components f.2.1]
    change (1/2 : ℝ) * ((B 1 q + A 1 q * W 1 q) + (B Complex.I q + A Complex.I q * W Complex.I q)) *
      G q = (1/2 : ℝ) * (L 1 q + L Complex.I q)
    dsimp only [L]
    ring
  have he : (fun q : Lab => inner ℝ (particleGrad f.val (kappa q,q.1))
      (particleGrad g.val (kappa q,q.1))) = R 1 + R Complex.I := by
    funext q
    change _ = (tagPartial 1 F q * tagPartial 1 G q) +
      (tagPartial Complex.I F q * tagPartial Complex.I G q)
    simp only [F,G,tagPartial_reinsert_eq _ f.2.1,tagPartial_reinsert_eq _ g.2.1]
    exact real_inner_axes _ _
  have ht : Integrable (fun q => tagGenerator f.val q * G q) Γ := htag ▸ (hi1.add hiI).smul (1/2 : ℝ)
  have hR := integral_to_particle ((hr 1).add (hr Complex.I))
  have hT := integral_to_particle ht
  have hqeq : ∀ᵐ p : Conf × ℂ ∂particleMeasure mu,
      tagGenerator f.val (atomLab p.1 p.2) * G (atomLab p.1 p.2) =
        tagGenerator f.val (atomLab p.1 p.2) * g.val p.1 :=
    ae_atom.mono fun p hp => by change _ * g.val (kappa (atomLab p.1 p.2)) = _; rw [kappa_atomLab hp]
  have ha : ∀ᵐ p : Conf × ℂ ∂particleMeasure mu,
      (R 1 + R Complex.I) (atomLab p.1 p.2) =
        inner ℝ (particleGrad f.val p) (particleGrad g.val p) := by
    filter_upwards [ae_atom] with p hp
    rw [← he]
    change inner ℝ (particleGrad f.val (kappa (atomLab p.1 p.2),p.2))
      (particleGrad g.val (kappa (atomLab p.1 p.2),p.2)) = _
    rw [kappa_atomLab hp]
  have hQ := (hT.2.trans (integral_congr_ae hqeq)).trans
    (Measure.integral_compProd (κ := confKernel) (hT.1.congr hqeq))
  have hQ' : (∫ q, tagGenerator f.val q * G q ∂Γ) =
      ∫ ξ, occurrenceGenerator f.val ξ * g.val ξ ∂mu := by
    convert hQ using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => (integral_mul_const _ _).symm
  have hsum : (∫ q, tagGenerator f.val q * G q ∂Γ) =
      -(1/2 : ℝ) * ((∫ q, R 1 q ∂Γ) + ∫ q, R Complex.I q ∂Γ) := by
    rw [htag]
    change (∫ q, (1/2 : ℝ) • (L 1 q + L Complex.I q) ∂Γ) = _
    rw [integral_smul,integral_add hi1 hiI,he1,heI]
    change (1/2 : ℝ) * (- (∫ q, R 1 q ∂Γ) + - (∫ q, R Complex.I q ∂Γ)) = _
    ring
  rw [E0, ← integral_congr_ae ha, ← hR.2]
  change (1/2 : ℝ) * (∫ q, R 1 q + R Complex.I q ∂Γ) = _
  rw [integral_add (hr 1) (hr Complex.I)]
  linarith

/-- The generator pairing for every vector of the pinned ordinary closed form.
The remaining hypotheses here are the spatial bounds and L² source needed to
pass from a smooth core test to this closed-domain statement. -/
theorem occurrenceGenerator_form_pairing (f : D0Subtype mu) {K : Set ℂ}
    (hb : TagBounds f.val K) (hL : MemLp (occurrenceGenerator f.val) 2 mu)
    (v : UnmarkedForm.FormSpace) :
    GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) v =
      -inner ℝ (hL.toLp _) (GinForm.ginForm.incl v) := by
  have hclosed : IsClosed {v : UnmarkedForm.FormSpace |
      GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) v =
        -inner ℝ (hL.toLp _) (GinForm.ginForm.incl v)} := by
    apply isClosed_eq _ ((continuous_const.inner GinForm.ginForm.incl.continuous).neg)
    have h := fun v => GinForm.ginForm.graph_inner (UnmarkedForm.coreEmbed f) v
    have he : (fun v => GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) v) =
        fun v => inner ℝ (UnmarkedForm.coreEmbed f) v -
          inner ℝ (GinForm.ginForm.incl (UnmarkedForm.coreEmbed f)) (GinForm.ginForm.incl v) :=
      funext fun v => by linarith [h v]
    change Continuous (fun v => GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) v)
    rw [he]
    exact (continuous_const.inner continuous_id).sub (continuous_const.inner GinForm.ginForm.incl.continuous)
  apply ConfQuasiRegular.denseRange_boundedEmbed.induction_on (p := fun v =>
    GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) v =
      -inner ℝ (hL.toLp _) (GinForm.ginForm.incl v)) v hclosed
  intro g
  obtain ⟨C,hC⟩ := g.property.2
  let bg : D0Subtype mu := ⟨g.val,g.property.1⟩
  change UnmarkedForm.E (UnmarkedForm.coreEmbed f) (UnmarkedForm.coreEmbed bg) =
    -inner ℝ (hL.toLp _) (UnmarkedForm.i (UnmarkedForm.coreEmbed bg))
  rw [UnmarkedForm.E_coreEmbed, occurrenceGenerator_form_pairing_core f bg hb C hC,
    UnmarkedForm.i_coreEmbed,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hL.coeFn_toLp,bg.property.2.1.coeFn_toLp] with ξ hξ hg
  change occurrenceGenerator f.val ξ * bg.val ξ = inner ℝ ((hL.toLp _) ξ) (value bg ξ)
  rw [hξ,show value bg ξ = bg.val ξ from hg]
  simp [RCLike.inner_apply,mul_comm]

/-- The variational pairing puts the test in the generator domain of the actual
unmarked form, with value `occurrenceGenerator f` and the Markov sign. -/
theorem occurrenceGenerator_resolvent (f : D0Subtype mu) {K : Set ℂ}
    (hb : TagBounds f.val K) (hL : MemLp (occurrenceGenerator f.val) 2 mu)
    (a : ℝ) (ha : 0 < a) :
    GinForm.ginForm.resolvent a ha
      (a • GinForm.ginForm.incl (UnmarkedForm.coreEmbed f) - hL.toLp _) =
        GinForm.ginForm.incl (UnmarkedForm.coreEmbed f) := by
  have h := GinForm.ginForm.solve_unique ha
    (u := UnmarkedForm.coreEmbed f)
    (f := a • GinForm.ginForm.incl (UnmarkedForm.coreEmbed f) - hL.toLp _)
    (fun v => by rw [occurrenceGenerator_form_pairing f hb hL,inner_sub_left,real_inner_smul_left]; ring)
  exact congrArg (fun u => GinForm.ginForm.incl u) h.symm

end Spatial

section Probes

open Ginibre.Dyn.MarkedCharts (kappa atomLab kappa_atomLab)
open scoped CompactlySupported

/-- The functions in E3.3: smooth compositions of finitely many exponential
additive probes with nonnegative compactly supported smooth coefficients. -/
structure ProbeFamily (m : ℕ) where
  φ : Fin m → C_c(ℂ, ℝ)
  smooth : ∀ j, ContDiff ℝ ∞ (φ j : ℂ → ℝ)
  nonneg : ∀ j x, 0 ≤ φ j x
  outer : (Fin m → ℝ) → ℝ
  outer_smooth : ContDiff ℝ ∞ outer

namespace ProbeFamily

variable {m : ℕ} (p : ProbeFamily m)

def probeVec (ξ : Conf) (j : Fin m) : ℝ := Real.exp (-ξ.stat (p.φ j))

def eval (ξ : Conf) : ℝ := p.outer (p.probeVec ξ)

def window : Set ℂ := ⋃ j, tsupport (p.φ j : ℂ → ℝ)

theorem isCompact_window : IsCompact p.window :=
  isCompact_iUnion fun j => (p.φ j).hasCompactSupport

theorem probeVec_mem_cube (ξ : Conf) : p.probeVec ξ ∈ Icc 0 1 := by
  constructor
  · intro j
    exact (Real.exp_pos _).le
  · intro j
    change Real.exp (-ξ.stat (p.φ j)) ≤ 1
    exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (integral_nonneg (p.nonneg j)))

theorem eval_mem_Csector : p.eval ∈ Csector := by
  have hc (j : Fin m) : (fun ξ => p.probeVec ξ j) ∈ Csector :=
    VarA4.laplace_mem_Csector (p.smooth j) (p.φ j).hasCompactSupport
  choose R hR using fun j => (hc j).2.1
  let r := Finset.sup' (Finset.univ : Finset (Fin (m+1))) Finset.univ_nonempty (Fin.lastCases (0 : ℝ) R)
  have hle (j : Fin m) : R j ≤ r := by
    have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (m+1))))
      (f := Fin.lastCases (0 : ℝ) R) (Finset.mem_univ j.castSucc)
    simpa only [r,Fin.lastCases_castSucc] using h
  exact ⟨p.outer_smooth.continuous.measurable.comp
      (measurable_pi_iff.2 fun j => (hc j).1),
    ⟨r,fun ξ ζ he => congrArg p.outer (funext fun j => ((hR j).mono (hle j)) ξ ζ he)⟩,
    fun n => p.outer_smooth.comp (contDiff_pi.2 fun j => (hc j).2.2 n)⟩

theorem eval_memLp : MemLp p.eval 2 mu := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin m → ℝ) 1)).exists_bound_of_continuousOn
    p.outer_smooth.continuous.continuousOn
  exact (memLp_const M).of_le p.eval_mem_Csector.1.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (hM _ (p.probeVec_mem_cube ξ)).trans (le_abs_self _))

private theorem stat_reinsert (g : C_c(ℂ, ℝ)) (q : Lab) :
    (kappa q).stat g = q.2.stat g + g q.1 := by
  change (∫ z, g z ∂(q.2.toMeasure + Measure.dirac q.1)) = _
  rw [integral_add_measure, integral_dirac]
  · rfl
  · exact g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  · exact integrable_dirac (by simp)

private def param (s : ℂ × (Fin m → ℝ)) : Fin m → ℝ :=
  fun j => s.2 j * Real.exp (-p.φ j s.1)

private theorem param_smooth : ContDiff ℝ ∞ p.param :=
  contDiff_pi.2 fun j => ((contDiff_apply ℝ ℝ j).comp contDiff_snd).mul
    (Real.contDiff_exp.comp (((p.smooth j).comp contDiff_fst).neg))

private theorem probeVec_reinsert (q : Lab) :
    p.probeVec (kappa q) = p.param (q.1,p.probeVec q.2) := by
  funext j
  change Real.exp (-(kappa q).stat (p.φ j)) = Real.exp (-q.2.stat (p.φ j)) * _
  rw [stat_reinsert, neg_add, Real.exp_add]

private theorem fderiv_reinsert_vec (q : Lab) (e : ℂ) (j : Fin m) :
    fderiv ℝ (fun x => p.probeVec (kappa (x,q.2))) q.1 e j =
      -(p.probeVec (kappa q) j) * fderiv ℝ (p.φ j : ℂ → ℝ) q.1 e := by
  have hfun : (fun x => p.probeVec (kappa (x,q.2))) = fun x => p.param (x,p.probeVec q.2) :=
    funext fun x => p.probeVec_reinsert (x,q.2)
  have hd : DifferentiableAt ℝ (fun x => p.probeVec (kappa (x,q.2))) q.1 := by
    rw [hfun]
    exact (p.param_smooth.differentiable (by simp) _).comp _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have hc := ((hasFDerivAt_apply (𝕜 := ℝ) j (p.probeVec (kappa q))).comp q.1 hd.hasFDerivAt).fderiv
  have hs := (((p.smooth j).differentiable (by simp) q.1).hasFDerivAt.const_add (q.2.stat (p.φ j))).neg.exp
  have ht : HasFDerivAt (fun x => p.probeVec (kappa (x,q.2)) j)
      (Real.exp (-(q.2.stat (p.φ j) + p.φ j q.1)) • -(fderiv ℝ (p.φ j : ℂ → ℝ) q.1)) q.1 := by
    convert hs using 1
    funext x
    exact congrArg (fun t : ℝ => Real.exp (-t)) (stat_reinsert (p.φ j) (x,q.2))
  have he := congrArg (fun D : ℂ →L[ℝ] ℝ => D e) (hc.symm.trans ht.fderiv)
  change fderiv ℝ (fun x => p.probeVec (kappa (x,q.2))) q.1 e j = _ at he
  simpa only [smul_apply,neg_apply,smul_eq_mul,
    ← stat_reinsert (p.φ j) q,mul_neg,neg_mul,probeVec] using he

/-- The exact first derivative of the outer probe composition. -/
theorem tagPartial_eval (e : ℂ) (q : Lab) :
    tagPartial e (reinsert p.eval) q =
      fderiv ℝ p.outer (p.probeVec (kappa q))
        (fun j => -(p.probeVec (kappa q) j) * fderiv ℝ (p.φ j : ℂ → ℝ) q.1 e) := by
  let F := fun x => p.probeVec (kappa (x,q.2))
  have hd : DifferentiableAt ℝ F q.1 := by
    have hfun : F = fun x => p.param (x,p.probeVec q.2) :=
      funext fun x => p.probeVec_reinsert (x,q.2)
    rw [hfun]
    exact (p.param_smooth.differentiable (by simp) _).comp _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have h := ((p.outer_smooth.differentiable (by simp) _).hasFDerivAt.comp q.1 hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => p.outer (F x)) q.1 = _ at h
  change fderiv ℝ (fun x => p.outer (F x)) q.1 e = _
  rw [h, ContinuousLinearMap.comp_apply]
  congr 1
  exact funext (p.fderiv_reinsert_vec q e)

private theorem tagPartial_eval_zero (e : ℂ) (q : Lab) (hq : q.1 ∉ p.window) :
    tagPartial e (reinsert p.eval) q = 0 := by
  rw [p.tagPartial_eval]
  have hf : (fun j => -(p.probeVec (kappa q) j) * fderiv ℝ (p.φ j : ℂ → ℝ) q.1 e) = 0 := by
    funext j
    have h : q.1 ∉ tsupport (p.φ j : ℂ → ℝ) := fun hj => hq (mem_iUnion.2 ⟨j,hj⟩)
    have hz : q.1 ∉ tsupport (fderiv ℝ (p.φ j : ℂ → ℝ)) :=
      fun hh => h (tsupport_fderiv_subset ℝ hh)
    rw [image_eq_zero_of_notMem_tsupport hz, zero_apply,mul_zero]
    rfl
  rw [hf,map_zero]

private theorem second_eval_zero (e : ℂ) (q : Lab) (hq : q.1 ∉ p.window) :
    tagPartial e (tagPartial e (reinsert p.eval)) q = 0 :=
  tagPartial_zero_off e p.isCompact_window.isClosed (p.tagPartial_eval_zero e) hq

private def U (s : ℂ × (Fin m → ℝ)) : ℝ := p.outer (p.param s)

private theorem U_smooth : ContDiff ℝ ∞ p.U := p.outer_smooth.comp p.param_smooth

private theorem first_param (e : ℂ) (q : Lab) :
    tagPartial e (reinsert p.eval) q = fderiv ℝ p.U (q.1,p.probeVec q.2) (e,0) := by
  have hfun : (fun x => reinsert p.eval (x,q.2)) = fun x => p.U (x,p.probeVec q.2) :=
    funext fun x => congrArg p.outer (p.probeVec_reinsert (x,q.2))
  rw [tagPartial,hfun]
  have h := ((p.U_smooth.differentiable (by simp) _).hasFDerivAt.comp q.1
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (p.probeVec q.2) q.1))).fderiv
  change fderiv ℝ (fun x => p.U (x,p.probeVec q.2)) q.1 = _ at h
  rw [h]
  rfl

private theorem second_param (e : ℂ) (q : Lab) :
    tagPartial e (tagPartial e (reinsert p.eval)) q =
      fderiv ℝ (fderiv ℝ p.U) (q.1,p.probeVec q.2) (e,0) (e,0) := by
  let A : (ℂ × (Fin m → ℝ)) → ℂ × (Fin m → ℝ) →L[ℝ] ℝ := fderiv ℝ p.U
  have hA : Differentiable ℝ A := (p.U_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hfun : (fun x => tagPartial e (reinsert p.eval) (x,q.2)) =
      fun x => A (x,p.probeVec q.2) (e,0) := funext fun x => p.first_param e (x,q.2)
  rw [tagPartial,hfun]
  have hS : HasFDerivAt (fun x : ℂ => (x,p.probeVec q.2))
      ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] (Fin m → ℝ))) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (p.probeVec q.2) q.1)
  have hh := (((hA (q.1,p.probeVec q.2)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (e,(0 : Fin m → ℝ)) (q.1,p.probeVec q.2))).comp q.1 hS).fderiv
  change fderiv ℝ (fun x => A (x,p.probeVec q.2) (e,0)) q.1 = _ at hh
  rw [hh]
  simp [A]

theorem exists_tagBounds : Nonempty (TagBounds p.eval p.window) := by
  have hP := p.isCompact_window.prod (isCompact_Icc : IsCompact (Icc (0 : Fin m → ℝ) 1))
  have hc₁ : Continuous (fderiv ℝ p.U) := p.U_smooth.continuous_fderiv (by simp)
  have hc₂ : Continuous (fderiv ℝ (fderiv ℝ p.U)) :=
    (p.U_smooth.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  obtain ⟨M₁,hM₁⟩ := hP.exists_bound_of_continuousOn hc₁.continuousOn
  obtain ⟨M₂,hM₂⟩ := IsCompact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ p.U)) hP hc₂.continuousOn
  refine ⟨⟨p.isCompact_window,max 0 M₁,max 0 M₂,?_,?_,fun e _ q h => p.tagPartial_eval_zero e q h⟩⟩
  · intro e he q
    by_cases hq : q.1 ∈ p.window
    · rw [p.first_param]
      have hnorm : ‖(e, (0 : Fin m → ℝ))‖ = 1 := by simp [Prod.norm_def,he]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [hnorm,mul_one]; exact hM₁ _ ⟨hq,p.probeVec_mem_cube _⟩)).trans (le_max_right _ _)
    · rw [p.tagPartial_eval_zero e q hq, norm_zero]
      exact le_max_left _ _
  · intro e he q
    by_cases hq : q.1 ∈ p.window
    · rw [p.second_param]
      have hnorm : ‖(e, (0 : Fin m → ℝ))‖ = 1 := by simp [Prod.norm_def,he]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_right _ _)
      rw [hnorm,mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hnorm,mul_one]; exact hM₂ _ ⟨hq,p.probeVec_mem_cube _⟩)
    · rw [p.second_eval_zero e q hq,norm_zero]
      exact le_max_left _ _

end ProbeFamily

end Probes

section DerivativeEstimate

private theorem deriv_sq_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, |iteratedDeriv 2 f x| ≤ M) (x : ℝ) :
    deriv f x ^ 2 ≤ 2 * M * f x := by
  by_cases h0 : deriv f x = 0
  · simpa [h0] using mul_nonneg (show 0 ≤ 2*M by positivity) (hn x)
  let y := x - deriv f x / M
  have hy : x ≠ y := by
    dsimp [y]
    intro h
    have hzero : deriv f x / M = 0 := by linarith
    exact h0 ((div_eq_zero_iff.mp hzero).resolve_right hM.ne')
  have h2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hy h2.contDiffOn
  have hbase : derivWithin f (uIcc x y) x = deriv f x :=
    ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hy x left_mem_uIcc))
  have hpoly : taylorWithinEval f 1 (uIcc x y) x y = f x + (y-x) * deriv f x := by
    have hbase' : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hy)
        (hf.of_le (by simp) |>.contDiffAt) left_mem_uIcc,iteratedDeriv_one]
    rw [taylorWithinEval_succ,taylor_within_zero_eval,hbase']
    norm_num [smul_eq_mul]
  rw [hpoly] at hz
  have hz' : f y - (f x + (y-x)*deriv f x) ≤ M*(y-x)^2/2 := by
    rw [hz]
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb z)) (sq_nonneg _)) (by norm_num)
  have hcalc : (y-x)*deriv f x + M*(y-x)^2/2 = -(deriv f x ^ 2 / (2*M)) := by
    have h : y-x = -(deriv f x / M) := by dsimp [y]; ring
    rw [h]
    field_simp
    ring
  have h : deriv f x ^ 2 / (2*M) ≤ f x := by linarith [hn y]
  rw [div_le_iff₀ (by positivity : 0 < 2*M)] at h
  linarith

private def line (x e : ℂ) (t : ℝ) : ℂ := x + t • e

private theorem line_derivative (x e : ℂ) (t : ℝ) :
    HasDerivAt (line x e) e t := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have h : HasFDerivAt (line x e) L t := L.hasFDerivAt.const_add x
  have he : L 1 = e := one_smul ℝ e
  exact he ▸ h.hasDerivAt

private theorem deriv_comp_line (f : ℂ → ℝ) (hf : Differentiable ℝ f)
    (x e : ℂ) (t : ℝ) : deriv (f ∘ line x e) t = fderiv ℝ f (line x e t) e :=
  ((hf (line x e t)).hasFDerivAt.comp_hasDerivAt t (line_derivative x e t)).deriv

private theorem iteratedDeriv_comp_line (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (x e : ℂ) (t : ℝ) :
    iteratedDeriv 2 (f ∘ line x e) t =
      fderiv ℝ (fderiv ℝ f) (line x e t) e e := by
  let A := fderiv ℝ f
  let T : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hA : Differentiable ℝ A := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hAT : Differentiable ℝ (T ∘ A) := T.differentiable.comp hA
  rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_comp_line f (hf.differentiable (by simp)) x e)]
  change deriv ((T ∘ A) ∘ line x e) t = _
  rw [deriv_comp_line _ hAT]
  have h := (T.hasFDerivAt.comp (line x e t) (hA _).hasFDerivAt).fderiv
  change fderiv ℝ (T ∘ A) (line x e t) = T.comp (fderiv ℝ A (line x e t)) at h
  rw [h]
  rfl

private theorem smooth_line (x e : ℂ) : ContDiff ℝ ∞ (line x e) := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  exact contDiff_const.add L.contDiff

private theorem hessian_direction_le (f : ℂ → ℝ) (x e : ℂ) (he : ‖e‖ = 1) :
    ‖fderiv ℝ (fderiv ℝ f) x e e‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) x
  change ‖L e e‖ ≤ ‖L‖
  calc
    _ ≤ ‖L e‖ * ‖e‖ := (L e).le_opNorm e
    _ = ‖L e‖ := by rw [he,mul_one]
    _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
    _ = _ := by rw [he,mul_one]

private theorem fderiv_sq_le_of_bound (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x e : ℂ) (he : ‖e‖ = 1) :
    (fderiv ℝ f x e)^2 ≤ 2*M*f x := by
  let g := f ∘ line x e
  have hG : ContDiff ℝ ∞ g := hf.comp (smooth_line x e)
  have hb' (t : ℝ) : |iteratedDeriv 2 g t| ≤ M := by
    change |iteratedDeriv 2 (f ∘ line x e) t| ≤ M
    rw [← Real.norm_eq_abs,iteratedDeriv_comp_line f hf x e t]
    exact (hessian_direction_le f _ e he).trans (hb _)
  have h := deriv_sq_le g hG (fun t => hn (line x e t)) hM hb' 0
  have h0 : line x e 0 = x := by simp [line]
  have hd0 : deriv g 0 = fderiv ℝ f x e := by
    have hD := deriv_comp_line f (hf.differentiable (by simp)) x e 0
    rw [h0] at hD
    exact hD
  have hg0 : g 0 = f x := congrArg f h0
  rwa [hd0,hg0] at h

/-- Pointwise derivative-square control for any nonnegative smooth compact bump. -/
theorem exists_fderiv_sq_le (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x e : ℂ, ‖e‖ = 1 → (fderiv ℝ f x e)^2 ≤ C * f x := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hCont : Continuous (fderiv ℝ (fderiv ℝ f)) := hs.continuous_fderiv (by simp)
  have hSupp : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := (hc.fderiv ℝ).fderiv ℝ
  let S := tsupport (fderiv ℝ (fderiv ℝ f))
  let a (x : ℂ) : ℝ := ‖fderiv ℝ (fderiv ℝ f) x‖
  have ha : Continuous a := by
    change Continuous (fun x : ℂ => ‖fderiv ℝ (fderiv ℝ f) x‖)
    exact Continuous.norm (f := fderiv ℝ (fderiv ℝ f)) hCont
  have hK : IsCompact (a '' S) := hSupp.isCompact.image ha
  obtain ⟨B,hB⟩ := hK.bddAbove
  have hM : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hb (x : ℂ) : a x ≤ max B 1 := by
    by_cases hx : x ∈ S
    · exact (hB (mem_image_of_mem a hx)).trans (le_max_left _ _)
    · have hz : fderiv ℝ (fderiv ℝ f) x = 0 := image_eq_zero_of_notMem_tsupport hx
      change ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max B 1
      rw [hz,ContinuousLinearMap.opNorm_zero]
      exact hM.le
  exact ⟨2 * max B 1, mul_nonneg (by norm_num) hM.le, fderiv_sq_le_of_bound f hf hn hM hb⟩

end DerivativeEstimate

section ProbeEnergy

open Ginibre.Dyn.MarkedCharts (kappa atomLab measurable_atomLab kappa_atomLab)
open private integrable_conf_of_bounded_support integral_ofTuple from Ginibre.Dyn.TagLift

private theorem sq_norm_pi_le {m : ℕ} (a : Fin m → ℝ) :
    ‖a‖ ^ 2 ≤ ∑ j, a j ^ 2 := by
  have h₀ : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := (pi_norm_le_iff_of_nonneg (x := a) (Real.sqrt_nonneg (∑ j, a j ^ 2))).mpr
    (fun j => by
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt h₀,Real.norm_eq_abs,sq_abs]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (a i)) (Finset.mem_univ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt h₀)

private theorem exp_sq_times_le_one {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ^ 2 * s ≤ 1 := by
  have he : s ≤ Real.exp s := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)
  calc
    _ ≤ Real.exp (-s)^2 * Real.exp s := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = Real.exp (-s) := by rw [pow_two,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)

private theorem integrable_on_bounded_conf {A : Set ℂ} (hA : Bornology.IsBounded A)
    (f : ℂ → ℝ) (ξ : Conf) : IntegrableOn f A ξ.toMeasure := by
  obtain ⟨r,hr⟩ := hA.subset_ball (0 : ℂ)
  obtain ⟨n,w,hw⟩ := exists_tuple_restrict ξ 0 r
  apply IntegrableOn.mono_set _ hr
  change Integrable f (ξ.toMeasure.restrict (Metric.ball 0 r))
  rw [hw,Ginibre.Finite.conf,integrable_finsetSum_measure]
  intro i _
  exact integrable_dirac enorm_lt_top

namespace ProbeFamily

variable {m : ℕ} (p : ProbeFamily m)

/-- The quadratic sum of each unit directional derivative over all
occurrences is uniformly bounded over configurations. -/
theorem exists_dir_energy_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ξ : Conf) (e : ℂ), ‖e‖ = 1 →
      (∫ x, (tagPartial e (reinsert p.eval) (atomLab ξ x))^2 ∂ξ.toMeasure) ≤ C := by
  choose c hc₀ hc using fun j : Fin m =>
    exists_fderiv_sq_le (p.φ j) (p.smooth j) (p.φ j).hasCompactSupport (p.nonneg j)
  have hcont : Continuous (fderiv ℝ p.outer) := p.outer_smooth.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin m → ℝ) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let P := max M 0
  refine ⟨P^2 * ∑ j, c j, mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => hc₀ j),?_⟩
  intro ξ e he
  let v (x : ℂ) (j : Fin m) := -(p.probeVec ξ j) * fderiv ℝ (p.φ j : ℂ → ℝ) x e
  let Q : ℂ → ℝ := fun x => P^2 * ∑ j, (p.probeVec ξ j)^2 * c j * p.φ j x
  have hQI : Integrable Q ξ.toMeasure :=
    (integrable_finsetSum _ (fun j _ =>
      ((p.φ j).continuous.integrable_of_hasCompactSupport (p.φ j).hasCompactSupport).const_mul
        ((p.probeVec ξ j)^2 * c j))).const_mul _
  have hpoint : ∀ᵐ x ∂ξ.toMeasure, (tagPartial e (reinsert p.eval) (atomLab ξ x))^2 ≤ Q x := by
    filter_upwards [ae_atom_row ξ] with x hx
    rw [p.tagPartial_eval, kappa_atomLab hx]
    change (fderiv ℝ p.outer (p.probeVec ξ) (v x))^2 ≤ Q x
    have hD : ‖fderiv ℝ p.outer (p.probeVec ξ) (v x)‖ ≤ P * ‖v x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
        ((hM _ (p.probeVec_mem_cube ξ)).trans (le_max_left _ _)) (norm_nonneg _)
    calc
      _ = ‖fderiv ℝ p.outer (p.probeVec ξ) (v x)‖^2 := (by rw [Real.norm_eq_abs,sq_abs])
      _ ≤ (P * ‖v x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
      _ ≤ Q x := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (sq_norm_pi_le (v x)).trans (Finset.sum_le_sum fun j _ => ?_)
        simp only [v, mul_pow, even_two.neg_pow]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hc j x e he) (sq_nonneg _)
  have hi : Integrable (fun x => (tagPartial e (reinsert p.eval) (atomLab ξ x))^2) ξ.toMeasure := by
    obtain ⟨r,hr⟩ := p.isCompact_window.isBounded.subset_ball (0 : ℂ)
    exact integrable_conf_of_bounded_support ξ _ r fun x h => by
      rw [p.tagPartial_eval_zero e _ (fun hx => h (hr hx))]
      norm_num
  refine (integral_mono_ae hi hQI hpoint).trans ?_
  rw [show Q = fun x => P^2 * ∑ j, (p.probeVec ξ j)^2 * c j * p.φ j x from rfl, integral_const_mul]
  have hsum : (∫ x, ∑ j, (p.probeVec ξ j)^2 * c j * p.φ j x ∂ξ.toMeasure) =
      ∑ j, ∫ x, (p.probeVec ξ j)^2 * c j * p.φ j x ∂ξ.toMeasure :=
    integral_finsetSum Finset.univ fun j _ =>
      ((p.φ j).continuous.integrable_of_hasCompactSupport (p.φ j).hasCompactSupport).const_mul _
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  rw [integral_const_mul]
  change (p.probeVec ξ j)^2 * c j * ξ.stat (p.φ j) ≤ c j
  rw [mul_comm _ (c j),mul_assoc]
  calc
    _ ≤ c j * 1 := mul_le_mul_of_nonneg_left
      (exp_sq_times_le_one (show 0 ≤ ξ.stat (p.φ j) from integral_nonneg (p.nonneg j))) (hc₀ j)
    _ = _ := mul_one _

theorem exists_grad_energy_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ : Conf, (∫ x, ‖particleGrad p.eval (ξ,x)‖^2 ∂ξ.toMeasure) ≤ C := by
  obtain ⟨C,hC,hdir⟩ := p.exists_dir_energy_bound
  refine ⟨2*C, by positivity,?_⟩
  intro ξ
  let g (e : ℂ) (x : ℂ) := (tagPartial e (reinsert p.eval) (atomLab ξ x))^2
  have hg (e : ℂ) : Integrable (g e) ξ.toMeasure := by
    obtain ⟨r,hr⟩ := p.isCompact_window.isBounded.subset_ball (0 : ℂ)
    exact integrable_conf_of_bounded_support ξ _ r fun x h => by
      change (tagPartial e (reinsert p.eval) (atomLab ξ x))^2 = 0
      rw [p.tagPartial_eval_zero e _ (fun hx => h (hr hx))]
      norm_num
  have hEq : (fun x => ‖particleGrad p.eval (ξ,x)‖^2) =ᵐ[ξ.toMeasure] fun x => g 1 x + g Complex.I x := by
    filter_upwards [ae_atom_row ξ] with x hx
    dsimp only [g]
    rw [tagPartial_reinsert_eq _ p.eval_mem_Csector,tagPartial_reinsert_eq _ p.eval_mem_Csector,kappa_atomLab hx]
    let u := particleGrad p.eval (ξ,x)
    change ‖u‖^2 = (inner ℝ u (1 : ℂ))^2 + (inner ℝ u Complex.I)^2
    rw [← real_inner_self_eq_norm_sq, real_inner_axes u u]
    ring
  rw [integral_congr_ae hEq,integral_add (hg 1) (hg Complex.I)]
  linarith [hdir ξ 1 (by simp),hdir ξ Complex.I (by simp)]

theorem particleGrad_memLp : MemLp (particleGrad p.eval) 2 (particleMeasure mu) := by
  obtain ⟨C,hC,hbound⟩ := p.exists_grad_energy_bound
  have hm := particleGrad_measurable p.eval_mem_Csector
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hf : ∀ᵐ ξ ∂mu, Integrable (fun x => ‖particleGrad p.eval (ξ,x)‖^2) (confKernel ξ) := by
    apply Eventually.of_forall
    intro ξ
    let g (e : ℂ) (x : ℂ) := (tagPartial e (reinsert p.eval) (atomLab ξ x))^2
    obtain ⟨r,hr⟩ := p.isCompact_window.isBounded.subset_ball (0 : ℂ)
    have hg (e : ℂ) : Integrable (g e) ξ.toMeasure :=
      integrable_conf_of_bounded_support ξ _ r fun x h => by
        change (tagPartial e (reinsert p.eval) (atomLab ξ x))^2 = 0
        rw [p.tagPartial_eval_zero e _ (fun hx => h (hr hx))]
        norm_num
    rw [confKernel_apply]
    apply ((hg 1).add (hg Complex.I)).congr
    filter_upwards [ae_atom_row ξ] with x hx
    change (tagPartial 1 (reinsert p.eval) (atomLab ξ x))^2 +
      (tagPartial Complex.I (reinsert p.eval) (atomLab ξ x))^2 = _
    rw [tagPartial_reinsert_eq _ p.eval_mem_Csector,tagPartial_reinsert_eq _ p.eval_mem_Csector,kappa_atomLab hx]
    let u := particleGrad p.eval (ξ,x)
    change (inner ℝ u (1 : ℂ))^2 + (inner ℝ u Complex.I)^2 = ‖u‖^2
    rw [← real_inner_self_eq_norm_sq,real_inner_axes u u]
    ring
  have hsq : Measurable (fun q => ‖particleGrad p.eval q‖^2) := hm.norm.pow_const 2
  apply (Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mpr
  refine ⟨hf,?_⟩
  exact (integrable_const C).mono' (hsq.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := confKernel)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [confKernel_apply]
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hbound ξ)

def core : D0Subtype mu := ⟨p.eval, p.eval_mem_Csector, p.eval_memLp, p.particleGrad_memLp⟩

end ProbeFamily

end ProbeEnergy

section L2Generator

open Ginibre.Dyn.MarkedCharts (kappa atomLab measurable_atomLab kappa_atomLab)
open private integrable_conf_of_bounded_support integral_ofTuple from Ginibre.Dyn.TagLift

theorem measurable_bLab : Measurable bLab := by
  have he : bLab = fun q => (1/2 : ℝ) • d_b q := by
    funext q
    rw [d_b_eq_two_bLab,smul_smul]
    norm_num
  rw [he]
  exact VarA4.measurable_d_b.const_smul (1/2 : ℝ)

/-- Windowed sum of squared physical forces over occurrences. -/
def forceSqRow (A : Set ℂ) (ξ : Conf) : ℝ :=
  ∫ x in A, ‖bLab (atomLab ξ x)‖^2 ∂ξ.toMeasure

private theorem forceSqRow_spec {A : Set ℂ} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) : Integrable (forceSqRow A) mu ∧
      (∫ ξ, forceSqRow A ξ ∂mu) = ∫ q, ‖bLab q‖^2 ∂Γwindow A := by
  let w : Lab → ℝ := fun q => ‖bLab q‖^2
  have hm : MemLp bLab 2 (Γwindow A) := by
    apply ((VarA4.d_b_memLp hA hb).const_smul (1/2 : ℝ)).ae_eq
    exact Eventually.of_forall fun q => by
      rw [Pi.smul_apply,d_b_eq_two_bLab,smul_smul]
      norm_num
  have hi : Integrable w (Γwindow A) := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hi' : Integrable ((A ×ˢ (univ : Set Conf)).indicator w) Γ :=
    (integrable_indicator_iff (hA.prod MeasurableSet.univ)).2 hi
  obtain ⟨h,hΓ⟩ := integral_to_particle hi'
  have hK := ((Measure.integrable_compProd_iff h.aestronglyMeasurable).mp h).2
  have he (ξ : Conf) : (∫ x, ‖(A ×ˢ (univ : Set Conf)).indicator w (atomLab ξ x)‖ ∂confKernel ξ) =
      forceSqRow A ξ := by
    rw [forceSqRow,confKernel_apply,← integral_indicator hA]
    congr 1
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem (show atomLab ξ x ∈ A ×ˢ (univ : Set Conf) from ⟨hx,mem_univ _⟩),
        indicator_of_mem hx]
      exact Real.norm_of_nonneg (sq_nonneg _)
    · rw [indicator_of_notMem (fun (ht : atomLab ξ x ∈ A ×ˢ (univ : Set Conf)) => hx ht.1),
        indicator_of_notMem hx,norm_zero]
  refine ⟨hK.congr (Eventually.of_forall he),?_⟩
  have hΓ' := hΓ.trans (Measure.integral_compProd (κ := confKernel) h)
  rw [integral_indicator (hA.prod MeasurableSet.univ)] at hΓ'
  refine (integral_congr_ae (Eventually.of_forall fun ξ => ?_)).trans hΓ'.symm
  rw [← he ξ]
  simp only [confKernel_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change ‖(A ×ˢ (univ : Set Conf)).indicator w (atomLab ξ x)‖ =
    (A ×ˢ (univ : Set Conf)).indicator w (atomLab ξ x)
  by_cases hx : atomLab ξ x ∈ A ×ˢ (univ : Set Conf)
  · rw [indicator_of_mem hx]
    exact Real.norm_of_nonneg (sq_nonneg _)
  · rw [indicator_of_notMem hx,norm_zero]

theorem integrable_forceSqRow {A : Set ℂ} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) : Integrable (forceSqRow A) mu :=
  (forceSqRow_spec hA hb).1

open private norm_toLp_sq from Ginibre.Dyn.VarA4

/-- The exact Campbell second-moment budget for the force in a tag window. -/
theorem integral_forceSqRow {A : Set ℂ} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    (∫ ξ, forceSqRow A ξ ∂mu) = Real.pi⁻¹ * ((volume : Measure ℂ) A).toReal := by
  rw [(forceSqRow_spec hA hb).2, VarA4.Γwindow_eq_map A hA,
    integral_map VarA4.laboratory.measurable.aemeasurable
      (measurable_bLab.norm.pow_const 2).aestronglyMeasurable]
  have he (q : Lab) : bLab (VarA4.laboratory q) = Force2.b q.2 := by
    change Force2.b (GinibrePalm.recentre (q.1, shift q.1 q.2)).2 = _
    simp [GinibrePalm.recentre,shift_shift,shift_zero]
  simp_rw [he]
  change (∫ q : Lab, ‖Force2.b q.2‖^2 ∂((ENNReal.ofReal Real.pi⁻¹) •
    (((volume : Measure ℂ).restrict A).prod palmLaw))) = _
  rw [integral_smul_measure,
    integral_fun_snd (μ := (volume : Measure ℂ).restrict A) (ν := palmLaw) (fun η => ‖Force2.b η‖^2),
    ← norm_toLp_sq Force2.b_memLp,
    Force2.b_norm_sq,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi⁻¹)]
  ring

private theorem row_inner_sq_le (ξ : Conf) (r : ℝ) (f g : ℂ → ℂ) :
    (∫ x in Metric.ball 0 r, inner ℝ (f x) (g x) ∂ξ.toMeasure)^2 ≤
      (∫ x in Metric.ball 0 r, ‖f x‖^2 ∂ξ.toMeasure) *
      (∫ x in Metric.ball 0 r, ‖g x‖^2 ∂ξ.toMeasure) := by
  obtain ⟨n,w,hw⟩ := exists_tuple_restrict ξ 0 r
  simp only [hw, ← ofTuple_toMeasure, integral_ofTuple]
  have habs : |∑ i, inner ℝ (f (w i)) (g (w i))| ≤ ∑ i, ‖f (w i)‖ * ‖g (w i)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)
  calc
    _ = |∑ i, inner ℝ (f (w i)) (g (w i))|^2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖f (w i)‖ * ‖g (w i)‖)^2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

namespace ProbeFamily

variable {m : ℕ} (p : ProbeFamily m)

private theorem particleGrad_zero_off_window {ξ : Conf} {x : ℂ}
    (h : 1 ≤ ξ.toMeasure {x}) (hx : x ∉ p.window) : particleGrad p.eval (ξ,x) = 0 := by
  apply Complex.ext
  · have h' := p.tagPartial_eval_zero 1 (atomLab ξ x) hx
    rw [tagPartial_reinsert_eq _ p.eval_mem_Csector, kappa_atomLab h] at h'
    simpa [Complex.inner,Complex.mul_re,atomLab] using h'
  · have h' := p.tagPartial_eval_zero Complex.I (atomLab ξ x) hx
    rw [tagPartial_reinsert_eq _ p.eval_mem_Csector, kappa_atomLab h] at h'
    simpa [Complex.inner,Complex.mul_re,atomLab] using h'

private theorem lap_zero_off_window {q : Lab} (hq : q.1 ∉ p.window) : tagLaplacian p.eval q = 0 := by
  rw [tagLaplacian,p.second_eval_zero 1 q hq,p.second_eval_zero Complex.I q hq,add_zero]

/-- Pointwise L² majorant for the full occurrence generator. The first term
uses the second count moment and the second uses only the windowed force L²
bound. -/
theorem exists_generator_sq_bound :
    ∃ (r C₁ C₂ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ ξ : Conf,
      occurrenceGenerator p.eval ξ ^ 2 ≤
        2*C₂^2 * ((ξ.toMeasure (Metric.ball 0 r)).toReal)^2 +
          2*C₁*forceSqRow (Metric.ball 0 r) ξ := by
  obtain ⟨r,hr⟩ := p.isCompact_window.isBounded.subset_ball (0 : ℂ)
  obtain ⟨C₁,hC₁,hE⟩ := p.exists_grad_energy_bound
  obtain ⟨d⟩ := p.exists_tagBounds
  have hC₂ : 0 ≤ d.C₂ := (norm_nonneg _).trans (d.second 1 (by simp) (0, ofTuple (@Fin.elim0 ℂ)))
  refine ⟨r,C₁,d.C₂,hC₁,hC₂,?_⟩
  intro ξ
  let A := Metric.ball (0 : ℂ) r
  let F : ℂ → ℝ := fun x => (1/2 : ℝ) * tagLaplacian p.eval (atomLab ξ x)
  let G : ℂ → ℝ := fun x => inner ℝ (bLab (atomLab ξ x)) (particleGrad p.eval (ξ,x))
  have hF : IntegrableOn F A ξ.toMeasure := integrable_on_bounded_conf Metric.isBounded_ball _ _
  have hG : IntegrableOn G A ξ.toMeasure := integrable_on_bounded_conf Metric.isBounded_ball _ _
  have hFG : (fun x => tagGenerator p.eval (atomLab ξ x)) =ᵐ[ξ.toMeasure]
      A.indicator (F+G) := by
    filter_upwards [ae_atom_row ξ] with x hx
    change F x + inner ℝ (bLab (atomLab ξ x))
      (particleGrad p.eval (kappa (atomLab ξ x),x)) = _
    rw [kappa_atomLab hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      rfl
    · have hxW : x ∉ p.window := fun h => hxA (hr h)
      rw [indicator_of_notMem hxA, p.particleGrad_zero_off_window hx hxW, inner_zero_right]
      change (1/2 : ℝ) * tagLaplacian p.eval (atomLab ξ x) + 0 = 0
      rw [p.lap_zero_off_window hxW,mul_zero,add_zero]
  have hsum : occurrenceGenerator p.eval ξ = (∫ x in A, F x ∂ξ.toMeasure) +
      ∫ x in A, G x ∂ξ.toMeasure := by
    rw [occurrenceGenerator, integral_congr_ae hFG,integral_indicator Metric.isOpen_ball.measurableSet]
    change (∫ x in A, F x + G x ∂ξ.toMeasure) = _
    exact integral_add hF hG
  have hFb : ‖∫ x in A, F x ∂ξ.toMeasure‖ ≤ d.C₂ * (ξ.toMeasure A).toReal := by
    let : IsFiniteMeasure (ξ.toMeasure.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact ξ.lt_top_of_bounded Metric.isBounded_ball⟩
    have hb := norm_integral_le_of_norm_le_const (μ := ξ.toMeasure.restrict A) (f := F)
      (C := d.C₂) (Eventually.of_forall fun x => by
        change ‖(1/2 : ℝ) * (tagPartial 1 (tagPartial 1 (reinsert p.eval)) (atomLab ξ x) +
          tagPartial Complex.I (tagPartial Complex.I (reinsert p.eval)) (atomLab ξ x))‖ ≤ _
        rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
        have h := (norm_add_le _ _).trans (add_le_add
          (d.second 1 (by simp) (atomLab ξ x)) (d.second Complex.I (by simp) (atomLab ξ x)))
        linarith)
    simpa only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm] using hb
  have hGsq : (∫ x in A, G x ∂ξ.toMeasure)^2 ≤ C₁ * forceSqRow A ξ := by
    have h := row_inner_sq_le ξ r (fun x => bLab (atomLab ξ x)) (fun x => particleGrad p.eval (ξ,x))
    refine h.trans ?_
    change forceSqRow A ξ * (∫ x in A, ‖particleGrad p.eval (ξ,x)‖^2 ∂ξ.toMeasure) ≤ _
    rw [mul_comm C₁]
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => sq_nonneg _)
    have he : ∀ᵐ x ∂ξ.toMeasure, x ∉ A → ‖particleGrad p.eval (ξ,x)‖^2 = 0 := by
      filter_upwards [ae_atom_row ξ] with x hx h
      simp [p.particleGrad_zero_off_window hx (fun hxW => h (hr hxW))]
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero he).trans_le (hE ξ)
  have hFsq := pow_le_pow_left₀ (norm_nonneg _) hFb 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hFsq
  rw [hsum]
  nlinarith [sq_nonneg ((∫ x in A, F x ∂ξ.toMeasure) - (∫ x in A, G x ∂ξ.toMeasure))]

/-- The generator source is square-integrable for the whole E3.3 class. -/
theorem occurrenceGenerator_memLp : MemLp (occurrenceGenerator p.eval) 2 mu := by
  obtain ⟨r,C₁,C₂,hC₁,hC₂,h⟩ := p.exists_generator_sq_bound
  let A := Metric.ball (0 : ℂ) r
  have hi : Integrable (fun ξ : Conf => ((ξ.toMeasure A).toReal)^2) mu := by
    simpa only [GinibreLimit.law,mu] using
      (GinibreLimit.integrable_count_pow_law none 2 Metric.isOpen_ball.measurableSet Metric.isBounded_ball :
        Integrable (fun ξ : Conf => ((ξ.toMeasure (Metric.ball (0 : ℂ) r)).toReal)^2) _)
  have hforce := integrable_forceSqRow (A := A) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  have hm := measurable_occurrenceGenerator p.eval_mem_Csector
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine ((hi.const_mul (2*C₂^2)).add (hforce.const_mul (2*C₁))).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs]
  exact h ξ

/-- Hilbert-space bound with the finite count moment and the exact Campbell
force budget, evaluated at the radius from the pointwise bound. -/
theorem exists_generator_norm_sq_bound :
    ∃ (r C₁ C₂ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ‖p.occurrenceGenerator_memLp.toLp (occurrenceGenerator p.eval)‖^2 ≤
        2*C₂^2 * (∫ ξ, ((ξ.toMeasure (Metric.ball 0 r)).toReal)^2 ∂mu) +
          2*C₁*(Real.pi⁻¹ * ((volume : Measure ℂ) (Metric.ball 0 r)).toReal) := by
  obtain ⟨r,C₁,C₂,hC₁,hC₂,h⟩ := p.exists_generator_sq_bound
  refine ⟨r,C₁,C₂,hC₁,hC₂,?_⟩
  let A := Metric.ball (0 : ℂ) r
  let k : Conf → ℝ := fun ξ => (ξ.toMeasure A).toReal^2
  let l := occurrenceGenerator p.eval
  have hk : Integrable k mu := by
    simpa only [k,A,GinibreLimit.law,mu] using
      GinibreLimit.integrable_count_pow_law none 2 Metric.isOpen_ball.measurableSet
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := r))
  have hl : Integrable (fun ξ => (l ξ)^2) mu := by
    simpa only [Real.norm_eq_abs,sq_abs,l] using
      (memLp_two_iff_integrable_sq_norm
        (measurable_occurrenceGenerator p.eval_mem_Csector).aestronglyMeasurable).mp
        p.occurrenceGenerator_memLp
  have hB := integrable_forceSqRow (A := A) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  have he := integral_mono hl ((hk.const_mul (2*C₂^2)).add (hB.const_mul (2*C₁))) h
  have hnorm : ‖p.occurrenceGenerator_memLp.toLp l‖^2 = ∫ ξ, (l ξ)^2 ∂mu := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.occurrenceGenerator_memLp.coeFn_toLp] with ξ hξ
    change inner ℝ ((p.occurrenceGenerator_memLp.toLp l) ξ) ((p.occurrenceGenerator_memLp.toLp l) ξ) = _
    rw [show (p.occurrenceGenerator_memLp.toLp l) ξ = l ξ from hξ]
    simp [Real.norm_eq_abs,sq_abs]
  simp only [Pi.add_apply] at he
  rw [integral_add (hk.const_mul (2*C₂^2)) (hB.const_mul (2*C₁)),integral_const_mul,
    integral_const_mul,integral_forceSqRow Metric.isOpen_ball.measurableSet Metric.isBounded_ball] at he
  exact hnorm.trans_le he

/-- The occurrence formula counts each atom with its actual multiplicity. -/
theorem occurrenceGenerator_eq_tsum (ξ : Conf) :
    occurrenceGenerator p.eval ξ = ∑' o : Occ ξ, tagGenerator p.eval (atomLab ξ o.1) := by
  let f : ℂ → ℝ := fun x => tagGenerator p.eval (atomLab ξ x)
  obtain ⟨r,hr⟩ := p.isCompact_window.isBounded.subset_ball (0 : ℂ)
  have hi : Integrable f ξ.toMeasure := integrable_conf_of_bounded_support ξ _ r fun x hx => by
    have hz : x ∉ p.window := fun h => hx (hr h)
    change tagGenerator p.eval (atomLab ξ x) = _
    rw [tagGenerator_eq_components p.eval_mem_Csector,
      p.tagPartial_eval_zero 1 _ hz,p.tagPartial_eval_zero Complex.I _ hz,
      p.second_eval_zero 1 _ hz,p.second_eval_zero Complex.I _ hz]
    ring
  have hm : Measurable f := (measurable_tagGenerator p.eval_mem_Csector).comp
    (measurable_atomLab.comp (measurable_prodMk_left (x := ξ)))
  change (∫ x, f x ∂ξ.toMeasure) = ∑' o : Occ ξ, f o.1
  rw [toMeasure_eq_sum] at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_dirac' _ _ hm.stronglyMeasurable]

/-- The actual closed unmarked form pairs each E3.3 probe with its
square-integrable occurrence generator. -/
theorem form_pairing (v : UnmarkedForm.FormSpace) :
    GinForm.ginForm.energy (UnmarkedForm.coreEmbed p.core) v =
      -inner ℝ (p.occurrenceGenerator_memLp.toLp _) (GinForm.ginForm.incl v) :=
  occurrenceGenerator_form_pairing p.core p.exists_tagBounds.some p.occurrenceGenerator_memLp v

/-- Resolvent characterization of generator-domain membership with Markov sign. -/
theorem generator_resolvent (a : ℝ) (ha : 0 < a) :
    GinForm.ginForm.resolvent a ha
      (a • GinForm.ginForm.incl (UnmarkedForm.coreEmbed p.core) -
        p.occurrenceGenerator_memLp.toLp _) =
      GinForm.ginForm.incl (UnmarkedForm.coreEmbed p.core) :=
  occurrenceGenerator_resolvent p.core p.exists_tagBounds.some p.occurrenceGenerator_memLp a ha

end ProbeFamily

end L2Generator

/-- The entire E3.3 family lives on the unmarked form: a constant probe does
not give a global laboratory Campbell L² vector. -/
theorem not_memLp_one_Campbell : ¬ MemLp (1 : Lab → ℝ) 2 Γ := by
  have hvol : (volume : Measure ℂ) univ = ⊤ := by
    by_contra hn
    let s := ((volume : Measure ℂ) univ).toReal
    let r := Real.sqrt ((s+1)/Real.pi)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hp : 0 ≤ (s+1)/Real.pi := div_nonneg (by dsimp [s]; positivity) Real.pi_pos.le
    have h := ENNReal.toReal_mono hn (measure_mono (subset_univ (Metric.ball (0 : ℂ) r))
      (μ := (volume : Measure ℂ)))
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr] at h
    have hR : r^2 * Real.pi = s+1 := by
      dsimp only [r]
      rw [Real.sq_sqrt hp,div_mul_cancel₀ _ Real.pi_ne_zero]
    change r^2 * Real.pi ≤ s at h
    linarith
  have hΓ : Γ univ = ⊤ := by
    rw [VarA4.Γ_eq_map,Measure.map_apply VarA4.laboratory.measurable MeasurableSet.univ,preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.smul_apply, smul_eq_mul,
      show palmLaw univ = 1 from measure_univ, mul_one, hvol]
    exact ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  intro h
  have hf := (memLp_const_iff (μ := Γ) (p := 2) (c := (1 : ℝ)) (by norm_num) (by norm_num)).1 h
  exact hf.elim (by norm_num) (fun hf' => hf'.ne hΓ)

end Ginibre.Dyn.ProbeGenerator
