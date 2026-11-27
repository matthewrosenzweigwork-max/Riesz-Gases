import Ginibre.Dyn.PathLift
import Ginibre.Dyn.NonCollision
import Ginibre.Dyn.UnmarkedDiffusion
import Mathlib.Probability.Kernel.CondDistrib

/-! ID-a: identify the path law from plain association with the upper form
and then use the common persistent labeling. -/

noncomputable section

namespace Ginibre.Dyn.VanIdentification

open Set Filter MeasureTheory ProbabilityTheory Ginibre.ConfSpace
open scoped NNReal ENNReal
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt past competitor measure_zero_of_polar)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.UnmarkedCore (mu)
open private measurable_ev pt_apply pt_zero_of_normal cylinder pathLaw_ext
  from Ginibre.Dirichlet.DiffusionUniqueness

abbrev UPath := Path Conf
abbrev Labels := PathLift.Labels
abbrev Init := ℕ → ℂ

/-- The single initial labeling from dC4, in configuration-first notation. -/
abbrev ell (ξ : Conf) : Init := fun i => Labeling.labelAt i ξ

theorem ell_eq_labelTotal : ell = Labeling.labelTotal := rfl

abbrev eval0 : Labels → Init := ev 0
abbrev liftTotal := PathLift.extend PathLift.lpath
abbrev P := PathLift.labeledKernel

/-- Ordinary Markov property at deterministic times, tested by raw past events
and single future coordinates. -/
def MarkovAt (R : Kernel Conf UPath) (ξ : Conf) (t s : ℝ≥0) : Prop :=
  ∀ (A : Set UPath), MeasurableSet[past t] A → ∀ (B : Set Conf), MeasurableSet B →
    R ξ (A ∩ ev (t + s) ⁻¹' B) = ∫⁻ w in A, pt R s (ev t w) B ∂(R ξ)

/-- Plain association of Van's continuous upper diffusion with its form.
The positive-time row action represents the semigroup in (L^2(\mu)). -/
def VanUpperAssoc (R : Kernel Conf UPath) : Prop :=
  IsMarkovKernel R ∧
    (∀ᵐ ξ ∂mu, ∀ᵐ w ∂(R ξ), ev 0 w = ξ) ∧
    (∀ t s : ℝ≥0, ∀ᵐ ξ ∂mu, MarkovAt R ξ t s) ∧
    ∀ (t : ℝ≥0), 0 < t → ∀ (f : Conf → ℝ), Measurable f →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ hf : MemLp f 2 mu,
        ClosedForm.act (pt R t) f =ᵐ[mu] ginForm.semigroup t (hf.toLp f)

/-- Properly associated competitors satisfy the plain upper-form interface. -/
theorem vanUpperAssoc_of_competitor {R : Kernel Conf UPath}
    (hR : competitor ginForm R) : VanUpperAssoc R := by
  obtain ⟨hMK, Y, ⟨_, hcap, hn⟩, hQC, hMark⟩ := hR
  have hY : ∀ᵐ ξ ∂mu, ξ ∈ Y := (ae_iff).2 (measure_zero_of_polar ginForm hcap)
  refine ⟨hMK, hY.mono (fun ξ hξ => (hn ξ hξ).mono fun _ hw => hw.1),
    ?_, fun t ht f hm hb hf => (hQC t ht f hm hb hf).2.2.symm⟩
  intro t s
  filter_upwards [hY] with ξ hξ
  intro A hA B hB
  have hp (y : Conf) : pt R s y B = R y (ev s ⁻¹' B) := by
    rw [pt_apply, Measure.map_apply (measurable_ev s) hB]
  have he : (ev s : UPath → Conf) ∘ Ginibre.Dirichlet.DiffusionUniqueness.shift t = ev (t+s) := rfl
  simpa only [hp, ← preimage_comp, he] using hMark ξ hξ t A hA _ (measurable_ev s hB)

theorem pinned_vanUpperAssoc : VanUpperAssoc GinConfKernel.P :=
  vanUpperAssoc_of_competitor UnmarkedDiffusion.ginInf_unmarked_competitor

private theorem eval_past {s t : ℝ≥0} (hst : s ≤ t) : Measurable[past t] (ev (X := Conf) s) :=
  Measurable.of_comap_le (le_iSup
    (fun u : Iic t => MeasurableSpace.comap (ev (X := Conf) u.val) inferInstance)
    ⟨s, hst⟩)

private theorem past_le_ambient (t : ℝ≥0) :
    past (X := Conf) t ≤ (inferInstance : MeasurableSpace UPath) :=
  iSup_le fun u => (measurable_ev u.val).comap_le

/-- At any fixed lag the two processes give the same transition probability on
each Borel test set, almost everywhere in the starting state. -/
theorem ae_transition_apply {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (t : ℝ≥0) {B : Set Conf} (hB : MeasurableSet B) :
    ∀ᵐ ξ ∂mu, pt R t ξ B = pt GinConfKernel.P t ξ B := by
  let _ := hR.1
  by_cases ht : 0 < t
  · let f : Conf → ℝ := B.indicator 1
    have hm : Measurable f := measurable_const.indicator hB
    have hb : ∀ ξ, |f ξ| ≤ 1 := fun ξ => by by_cases h : ξ ∈ B <;> simp [f, h]
    have hf : MemLp f 2 mu := MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall hb)
    have he := (hR.2.2.2 t ht f hm ⟨1, hb⟩ hf).trans
      (pinned_vanUpperAssoc.2.2.2 t ht f hm ⟨1, hb⟩ hf).symm
    let _ : IsMarkovKernel (pt R t) := Kernel.IsMarkovKernel.map R (measurable_ev t)
    let _ : IsMarkovKernel (pt GinConfKernel.P t) :=
      Kernel.IsMarkovKernel.map GinConfKernel.P (measurable_ev t)
    filter_upwards [he] with ξ hξ
    simp only [ClosedForm.act, f, integral_indicator_one hB, measureReal_def] at hξ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hξ
  · obtain rfl : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    filter_upwards [hR.2.1] with ξ hξ
    rw [pt_zero_of_normal hξ, GinConfAssociation.P_transition_zero, Kernel.id_apply]

private theorem pinned_stationary (t : ℝ≥0) : (mu.bind GinConfKernel.P).map (ev t) = mu := by
  ext B hB
  have hs := congrArg (fun ν : Measure (Conf × Conf) => ν (B ×ˢ univ))
    (GinConfAssociation.P_swap_symmetric t)
  let _ : IsMarkovKernel (pt GinConfKernel.P t) :=
    Kernel.IsMarkovKernel.map GinConfKernel.P (measurable_ev t)
  rw [Measure.map_apply measurable_swap (hB.prod MeasurableSet.univ),
    preimage_swap_prod, Measure.compProd_apply_prod MeasurableSet.univ hB,
    Measure.compProd_apply_prod hB MeasurableSet.univ, Measure.restrict_univ] at hs
  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ] at hs
  rw [Measure.map_apply (measurable_ev t) hB, Measure.bind_apply (measurable_ev t hB)
    GinConfKernel.P.aemeasurable]
  simpa only [pt_apply, Measure.map_apply (measurable_ev t) hB] using hs

/-- Equilibrium invariance for every plain-associated upper diffusion. -/
theorem stationary {R : Kernel Conf UPath} (hR : VanUpperAssoc R) (t : ℝ≥0) :
    (mu.bind R).map (ev t) = mu := by
  calc
    _ = (mu.bind GinConfKernel.P).map (ev t) := ?_
    _ = mu := pinned_stationary t
  ext B hB
  simp only [Measure.map_apply (measurable_ev t) hB,
    Measure.bind_apply (measurable_ev t hB) (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [ae_transition_apply hR t hB] with x hx
  simpa only [pt_apply, Measure.map_apply (measurable_ev t) hB] using hx

private theorem annealed_markov {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    {t s : ℝ≥0} {A : Set UPath} {B : Set Conf}
    (hA : MeasurableSet[past t] A) (hB : MeasurableSet B) :
    (mu.bind R) (A ∩ ev (t + s) ⁻¹' B) =
      ∫⁻ w in A, pt R s (ev t w) B ∂(mu.bind R) := by
  have hAm := (past_le_ambient t A hA)
  have hf : Measurable (A.indicator (fun w => pt R s (ev t w) B)) :=
    ((Kernel.measurable_coe (pt R s) hB).comp (measurable_ev t)).indicator hAm
  rw [Measure.bind_apply (hAm.inter (measurable_ev _ hB)) R.aemeasurable,
    ← lintegral_indicator hAm, Measure.lintegral_bind R.aemeasurable hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hR.2.2.1 t s] with ξ hξ
  rw [hξ A hA B hB, lintegral_indicator hAm]

private abbrev cyl (I : Finset ℚ≥0) (B : ℚ≥0 → Set Conf) := cylinder 0 I B

private theorem mem_cyl {I : Finset ℚ≥0} {B : ℚ≥0 → Set Conf} {w : UPath} :
    w ∈ cyl I B ↔ ∀ q ∈ I, ev (q : ℝ≥0) w ∈ B q := by
  change (∀ q ∈ I, ev ((q - 0 : ℚ≥0) : ℝ≥0) w ∈ B q) ↔ _
  simp only [tsub_zero]

private theorem cyl_past {I : Finset ℚ≥0} {a : ℚ≥0} {B : ℚ≥0 → Set Conf}
    (ha : ∀ q ∈ I, q ≤ a) (hB : ∀ q, MeasurableSet (B q)) :
    MeasurableSet[past (a : ℝ≥0)] (cyl I B) := by
  have he : cyl I B = ⋂ q : I, ev (q.val : ℝ≥0) ⁻¹' B q.val := by
    ext w
    simp [mem_cyl]
  rw [he]
  exact MeasurableSet.iInter fun q => eval_past (NNRat.cast_le.mpr (ha q.val q.property)) (hB _)

private theorem cyl_erase_split {I : Finset ℚ≥0} {d : ℚ≥0} (hd : d ∈ I)
    (B : ℚ≥0 → Set Conf) : cyl I B = cyl (I.erase d) B ∩ ev (d : ℝ≥0) ⁻¹' B d := by
  classical
  ext w
  simp only [mem_inter_iff, mem_cyl, mem_preimage]
  constructor
  · exact fun h => ⟨fun q hq => h q (Finset.mem_of_mem_erase hq), h d hd⟩
  · rintro ⟨h, hh⟩ q hq
    by_cases he : q = d
    · simpa only [he] using hh
    · exact h q (Finset.mem_erase.mpr ⟨he,hq⟩)

/-- Plain association determines the equilibrium continuous path law. Only
ordinary Markov identities and rational-time cylinders enter the comparison. -/
theorem bind_eq_pinned {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    mu.bind R = mu.bind GinConfKernel.P := by
  classical
  let _ := hR.1
  let ν := mu.bind R
  let μP := mu.bind GinConfKernel.P
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (R ∘ₘ mu))
  let _ : IsProbabilityMeasure μP :=
    inferInstanceAs (IsProbabilityMeasure (GinConfKernel.P ∘ₘ mu))
  change ν = μP
  apply pathLaw_ext
  intro I
  refine Finset.strongInductionOn I ?_
  intro I ih B hB
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have he : cyl ∅ B = (univ : Set UPath) := by ext w; simp [mem_cyl]
    change ν (cyl ∅ B) = μP (cyl ∅ B)
    simp [he]
  let d := I.max' hI
  have hd : d ∈ I := I.max'_mem hI
  let J := I.erase d
  have hJI : J ⊂ I := Finset.erase_ssubset hd
  change ν (cyl I B) = μP (cyl I B)
  rw [cyl_erase_split hd]
  change ν (cyl J B ∩ ev (d : ℝ≥0) ⁻¹' B d) = μP (cyl J B ∩ ev (d : ℝ≥0) ⁻¹' B d)
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · have he : cyl J B = (univ : Set UPath) := by rw [hJ]; ext w; simp [mem_cyl]
    rw [he, univ_inter, ← Measure.map_apply (measurable_ev _) (hB _),
      ← Measure.map_apply (measurable_ev _) (hB _)]
    exact congrArg (fun μ : Measure Conf => μ (B d))
      ((stationary hR _).trans (pinned_stationary _).symm)
  let a := J.max' hJ
  have ha : a ∈ J := J.max'_mem hJ
  have had : a ≤ d := I.le_max' a (Finset.mem_of_mem_erase ha)
  let s := ((d : ℝ≥0) - (a : ℝ≥0))
  have hs : (a : ℝ≥0) + s = (d : ℝ≥0) := add_tsub_cancel_of_le (NNRat.cast_le.mpr had)
  let A := cyl J B
  have hA : MeasurableSet[past (a : ℝ≥0)] A :=
    cyl_past (fun _ hq => J.le_max' _ hq) hB
  have hAm : MeasurableSet A := past_le_ambient _ _ hA
  have hl (L : Kernel Conf UPath) (hL : VanUpperAssoc L) :
      (mu.bind L) (A ∩ ev (d : ℝ≥0) ⁻¹' B d) =
        ∫⁻ z, pt L s z (B d) ∂((mu.bind L).restrict A).map (ev (a : ℝ≥0)) := by
    rw [lintegral_map (Kernel.measurable_coe _ (hB d)) (measurable_ev _), ← hs]
    exact annealed_markov hL hA (hB d)
  have he : (ν.restrict A).map (ev (a : ℝ≥0)) = (μP.restrict A).map (ev (a : ℝ≥0)) := by
    ext U hU
    simp only [Measure.map_apply (measurable_ev _) hU,
      Measure.restrict_apply (measurable_ev _ hU)]
    let B' (q : ℚ≥0) := if q = a then B q ∩ U else B q
    have hB' : ∀ q, MeasurableSet (B' q) := by
      intro q
      by_cases h : q = a <;> simp [B', h, hB, hU]
    have hset : ev (a : ℝ≥0) ⁻¹' U ∩ A = cyl J B' := by
      ext w
      simp only [A, mem_inter_iff, mem_preimage, mem_cyl]
      constructor
      · rintro ⟨hU', hw⟩ q hq
        by_cases he : q = a
        · subst q
          simpa [B'] using And.intro (hw a ha) hU'
        · simpa only [B', ite_eq_right he] using hw q hq
      · intro hw
        have hWa : ev (a : ℝ≥0) w ∈ B a ∩ U := by simpa [B'] using hw a ha
        refine ⟨hWa.2, fun q hq => ?_⟩
        by_cases he : q = a
        · subst q
          exact hWa.1
        · simpa only [B', ite_eq_right he] using hw q hq
    rw [hset]
    exact ih J hJI B' hB'
  change ν (A ∩ _) = μP (A ∩ _)
  rw [hl R hR, hl GinConfKernel.P pinned_vanUpperAssoc]
  change (∫⁻ z, pt R s z (B d) ∂(ν.restrict A).map (ev (a : ℝ≥0))) = _
  rw [he]
  apply lintegral_congr_ae
  have hle : (μP.restrict A).map (ev (a : ℝ≥0)) ≤ mu := by
    rw [← pinned_stationary (a : ℝ≥0)]
    exact Measure.map_mono Measure.restrict_le_self (measurable_ev _)
  exact ae_mono hle (ae_transition_apply hR s (hB d))

/-- Normality identifies the conditioning variable in the joint law. -/
private theorem joint_initial {R : Kernel Conf UPath} [IsMarkovKernel R]
    (hn : ∀ᵐ ξ ∂mu, ∀ᵐ w ∂(R ξ), ev 0 w = ξ) :
    (mu.bind R).map (fun w => (ev 0 w, w)) = mu ⊗ₘ R := by
  apply Measure.ext_prod
  intro A B hA hB
  have hm : Measurable (fun w : UPath => (ev 0 w, w)) :=
    (measurable_ev 0).prodMk measurable_id
  let C : Set UPath := ev 0 ⁻¹' A ∩ B
  have hC : MeasurableSet C := (measurable_ev 0 hA).inter hB
  rw [Measure.map_apply hm (hA.prod hB)]
  change (mu.bind R) C = _
  rw [Measure.bind_apply hC R.aemeasurable, Measure.compProd_apply_prod hA hB,
    ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hn] with ξ hξ
  by_cases hx : ξ ∈ A
  · rw [indicator_of_mem hx]
    apply measure_congr
    filter_upwards [hξ] with w hw
    simp [C, hw, hx]
  · rw [indicator_of_notMem hx, ← measure_empty (μ := R ξ)]
    apply measure_congr
    filter_upwards [hξ] with w hw
    simp [C, hw, hx]

/-- Plain association identifies whole unmarked path measures at almost every
initial configuration, using disintegration over their common time zero. -/
theorem ae_unmarked_rows {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    (⇑R : Conf → Measure UPath) =ᵐ[mu] GinConfKernel.P := by
  let _ := hR.1
  exact Kernel.ae_eq_of_compProd_eq ((joint_initial hR.2.1).symm.trans
    ((congrArg (fun ν : Measure UPath => ν.map (fun w => (ev 0 w, w)))
      (bind_eq_pinned hR)).trans (joint_initial pinned_vanUpperAssoc.2.1)))

/-- Equilibrium paths are carried by the common lift's deterministic domain,
also for a plain-associated source family. -/
theorem equilibrium_WNE {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    (mu.bind R) AtomBranches.WNE = 1 := by
  rw [bind_eq_pinned hR]
  exact NonCollision.equilibrium_WNE_eq_one

/-- Lift the upper equilibrium law by the persistent labeling. -/
def VanLabelLaw (R : Kernel Conf UPath) : Measure Labels := (mu.bind R).map liftTotal

/-- A regular conditional version of the lifted upper law given its time-zero label. -/
def VanVersions (R : Kernel Conf UPath) (Q : Kernel Init Labels) : Prop :=
  IsMarkovKernel Q ∧
    (VanLabelLaw R).map (fun v => (eval0 v, v)) = Labeling.labelledGin ⊗ₘ Q

/-- The pinned lifted rows start at the same label map used in the source. -/
theorem ae_lift_start :
    ∀ᵐ ξ ∂mu, ∀ᵐ v ∂(P ξ), eval0 v = ell ξ := by
  have hw := Measure.ae_ae_of_ae_bind GinConfKernel.P.measurable.aemeasurable
    ((AtomBranches.measure_WNE_eq_one_iff_ae _).mp NonCollision.equilibrium_WNE_eq_one)
  filter_upwards [hw] with ξ hξ
  change ∀ᵐ v ∂((GinConfKernel.P.map liftTotal) ξ), eval0 v = ell ξ
  rw [Kernel.map_apply _ (PathLift.measurable_extend PathLift.measurable_lpath)]
  apply (ae_map_iff (PathLift.measurable_extend PathLift.measurable_lpath).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2
  filter_upwards [hξ, GinConfKernel.P_normal ξ] with w hw h0
  change (PathLift.extend PathLift.lpath w) 0 = ell ξ
  rw [PathLift.extend_coe PathLift.lpath ⟨w,hw⟩, PathLift.lpath_initial]
  rw [show w 0 = ξ from h0]

theorem measurable_eval0 : Measurable eval0 := ContinuousMap.measurable_eval _

theorem measurable_liftTotal : Measurable liftTotal :=
  PathLift.measurable_extend PathLift.measurable_lpath

def decode (a : Init) : Conf := by
  classical
  exact if h : a ∈ Labeling.simpleLabelSequences then Labeling.unlabel ⟨a,h⟩ else ofTuple (fun i : Fin 0 => i.elim0)

theorem measurable_decode : Measurable decode := by
  classical
  exact Labeling.measurable_unlabel.dite measurable_const Labeling.measurableSet_simpleLabelSequences

theorem ae_decode_ell : ∀ᵐ ξ ∂mu, decode (ell ξ) = ξ := by
  filter_upwards [Labeling.ae_ginInf_simpleInfinite] with ξ hξ
  rw [ell_eq_labelTotal]
  simpa only [decode, dite_eq_left (Labeling.labelTotal_mem_simpleLabelSequences hξ)]
    using Labeling.unlabel_labelTotal hξ

def pinnedQ : Kernel Init Labels := P.comap decode measurable_decode

instance : IsMarkovKernel pinnedQ := Kernel.IsMarkovKernel.comap _ _

theorem pinnedQ_versions :
    VanVersions GinConfKernel.P pinnedQ := by
  refine ⟨inferInstance, ?_⟩
  have hmPair : Measurable (fun v : Labels => (eval0 v, v)) :=
    measurable_eval0.prod measurable_id
  have hmLaw : IsFiniteMeasure (VanLabelLaw GinConfKernel.P) := by
    change IsFiniteMeasure ((GinConfKernel.P ∘ₘ mu).map liftTotal)
    infer_instance
  apply Measure.ext_prod
  intro A B hA hB
  let C : Set Labels := eval0 ⁻¹' A ∩ B
  have hC : MeasurableSet C := (measurable_eval0 hA).inter hB
  rw [Measure.map_apply hmPair (hA.prod hB)]
  change VanLabelLaw GinConfKernel.P C = _
  rw [VanLabelLaw, Measure.map_apply measurable_liftTotal hC,
    Measure.bind_apply (measurable_liftTotal hC) GinConfKernel.P.measurable.aemeasurable,
    Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA, Labeling.labelledGin,
    lintegral_map ((Kernel.measurable_coe pinnedQ hB).indicator hA) Labeling.measurable_labelTotal]
  apply lintegral_congr_ae
  filter_upwards [ae_decode_ell, ae_lift_start] with ξ hx hh
  change (GinConfKernel.P ξ) (liftTotal ⁻¹' C) = A.indicator (fun a => pinnedQ a B) (ell ξ)
  rw [← Measure.map_apply measurable_liftTotal hC, ← Kernel.map_apply _ measurable_liftTotal ξ]
  change P ξ C = _
  have hq : pinnedQ (ell ξ) = P ξ := by simp [pinnedQ, Kernel.comap_apply, hx]
  by_cases H : ell ξ ∈ A
  · rw [indicator_of_mem H, hq]
    apply measure_congr
    filter_upwards [hh] with v hv
    simp [C, hv, H]
  · rw [indicator_of_notMem H]
    rw [← measure_empty (μ := P ξ)]
    apply measure_congr
    filter_upwards [hh] with v hv
    simp [C, hv, H]

def vanConditional (R : Kernel Conf UPath) (hR : IsMarkovKernel R) : Kernel Init Labels := by
  let _ : IsMarkovKernel R := hR
  let _ : IsFiniteMeasure (VanLabelLaw R) := by
    change IsFiniteMeasure ((R ∘ₘ mu).map liftTotal)
    infer_instance
  exact condDistrib (id : Labels → Labels) eval0 (VanLabelLaw R)

/-- Mathlib's regular conditional distribution gives a source version for every
plain-associated family. -/
theorem vanConditional_version {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    VanVersions R (vanConditional R hR.1) := by
  let _ : IsMarkovKernel R := hR.1
  have hbind := bind_eq_pinned hR
  have hm : IsFiniteMeasure (VanLabelLaw R) := by
    change IsFiniteMeasure ((R ∘ₘ mu).map liftTotal)
    infer_instance
  refine ⟨?_, ?_⟩
  · unfold vanConditional
    infer_instance
  have hp : (VanLabelLaw R).map (fun v => (eval0 v, v)) = Labeling.labelledGin ⊗ₘ pinnedQ := by
    have he : VanLabelLaw R = VanLabelLaw GinConfKernel.P := by simp only [VanLabelLaw, hbind]
    rw [he]
    exact pinnedQ_versions.2
  have hMarginal : (VanLabelLaw R).map eval0 = Labeling.labelledGin := by
    have he := congrArg Measure.fst hp
    rw [Measure.fst_compProd, Measure.fst,
      Measure.map_map measurable_fst (measurable_eval0.prod measurable_id)] at he
    exact he
  rw [← hMarginal]
  simpa only [vanConditional, id_eq] using (compProd_map_condDistrib
    (μ := VanLabelLaw R) measurable_eval0.aemeasurable aemeasurable_id).symm

theorem versions_nonempty : ∃ R Q, VanUpperAssoc R ∧ VanVersions R Q :=
  ⟨GinConfKernel.P, pinnedQ, pinned_vanUpperAssoc, pinnedQ_versions⟩

/-- The conditional identity needs only equality of the annealed unmarked laws. -/
theorem t5_id_of_bind (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hb : mu.bind R = mu.bind GinConfKernel.P)
    (hQ : VanVersions R Q) : ∀ᵐ ξ ∂mu, P ξ = Q (ell ξ) := by
  have hp := pinnedQ_versions.2
  have hq := hQ.2
  let _ : IsMarkovKernel Q := hQ.1
  have hj : Labeling.labelledGin ⊗ₘ pinnedQ = Labeling.labelledGin ⊗ₘ Q := by
    rw [← hp, ← hq, VanLabelLaw, VanLabelLaw, hb]
  have he := Kernel.ae_eq_of_compProd_eq hj
  have he' := ae_of_ae_map Labeling.measurable_labelTotal.aemeasurable he
  filter_upwards [he', ae_decode_ell] with ξ hξ hx
  change pinnedQ (ell ξ) = Q (ell ξ) at hξ
  simpa only [pinnedQ, Kernel.comap_apply, hx] using hξ

/-- Q is a conditional version of the lifted upper diffusion used in Van's
Theorems 1.2 and 1.3, defined before (A4). The proof uses plain association
with the upper form and the common lift. It does not use (A4). -/
theorem ginInf_T5_ID (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) :
    ∀ᵐ ξ ∂mu, P ξ = Q (ell ξ) :=
  t5_id_of_bind R Q (bind_eq_pinned hR) hQ

/-- In particular the identification applies to every proper competitor. -/
theorem ginInf_T5_ID_of_competitor (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : competitor ginForm R) (hQ : VanVersions R Q) :
    ∀ᵐ ξ ∂mu, P ξ = Q (ell ξ) :=
  ginInf_T5_ID R Q (vanUpperAssoc_of_competitor hR) hQ

/-- The same identity for the canonical conditional distribution. -/
theorem t5_id_condDistrib {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    ∀ᵐ ξ ∂mu, P ξ = vanConditional R hR.1 (ell ξ) :=
  ginInf_T5_ID R _ hR (vanConditional_version hR)

/-- The row version indexed by the unmarked start, as in Van's Theorems 1.2 and 1.3. -/
theorem t5_id_rows {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    ∀ᵐ ξ ∂mu, P ξ = (R ξ).map liftTotal := by
  filter_upwards [ae_unmarked_rows hR] with ξ hξ
  change (GinConfKernel.P.map liftTotal) ξ = _
  rw [Kernel.map_apply _ measurable_liftTotal, ← hξ]

end Ginibre.Dyn.VanIdentification
