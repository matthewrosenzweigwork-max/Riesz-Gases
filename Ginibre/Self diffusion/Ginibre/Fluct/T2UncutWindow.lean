import Ginibre.Fluct.T2Assembly
import Ginibre.Dyn.VanSup
import Ginibre.Dyn.VanQG
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Ordered uncut window densities from the increasing quasi-Gibbs cutoffs. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory Set Filter ProbabilityTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Dyn Ginibre.Dyn.SectorLift
open Ginibre.Fluct.T2.Core
open scoped ENNReal Topology

section IncreasingMeasures

variable {α : Type*} [MeasurableSpace α]

private theorem ae_le_of_density_le (M : Measure α) [SigmaFinite M] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (h : M.withDensity f ≤ M.withDensity g) : f ≤ᵐ[M] g := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
  intro s hs _
  rw [← withDensity_apply f hs, ← withDensity_apply g hs]
  exact h s

private theorem cutoff_marginal_rnDeriv (M : Measure α) [IsFiniteMeasure M] (P : ℕ → Measure α)
    (hmono : Monotone P)
    (hsup : ∀ s : Set α, MeasurableSet s → M s = ⨆ k, P k s) :
    (∀ k, M.withDensity ((P k).rnDeriv M) = P k) ∧
    (∀ᵐ x ∂M, Monotone (fun k => (P k).rnDeriv M x) ∧ (⨆ k, (P k).rnDeriv M x) = 1) := by
  let a (k : ℕ) := (P k).rnDeriv M
  have hle (k : ℕ) : P k ≤ M := Measure.le_iff.mpr fun s hs =>
    (le_iSup (fun j => P j s) k).trans_eq (hsup s hs).symm
  let (k : ℕ) : IsFiniteMeasure (P k) := isFiniteMeasure_of_le M (hle k)
  have ha (k : ℕ) : Measurable (a k) := (P k).measurable_rnDeriv M
  have hrepr (k : ℕ) : M.withDensity (a k) = P k :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle k))
  have hainc (k : ℕ) : a k ≤ᵐ[M] a (k+1) :=
    ae_le_of_density_le M (ha k) (by rw [hrepr, hrepr]; exact hmono (Nat.le_succ k))
  have hMon : ∀ᵐ x ∂M, Monotone (fun k => a k x) :=
    (ae_all_iff.mpr hainc).mono fun x hx => monotone_nat_of_le_succ hx
  have htop : M.withDensity (fun x => ⨆ k, a k x) = M.withDensity (fun _ => 1) := by
    change M.withDensity (fun x => ⨆ k, a k x) = M.withDensity 1
    rw [withDensity_one]
    ext s hs
    rw [withDensity_apply _ hs, hsup s hs,
      lintegral_iSup' (fun k => (ha k).aemeasurable)
        (Measure.restrict_le_self.absolutelyContinuous hMon)]
    apply iSup_congr
    intro k
    rw [← withDensity_apply _ hs, hrepr]
  refine ⟨hrepr, ?_⟩
  have heq := (withDensity_eq_iff_of_sigmaFinite (Measurable.iSup ha).aemeasurable
    measurable_const.aemeasurable).mp htop
  exact hMon.and heq

private theorem lintegral_of_cutoff_sup (M : Measure α) [IsFiniteMeasure M] (P : ℕ → Measure α)
    (hmono : Monotone P) (hsup : ∀ s : Set α, MeasurableSet s → M s = ⨆ k, P k s)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂M) = ⨆ k, ∫⁻ x, f x ∂P k := by
  obtain ⟨hP, ha⟩ := cutoff_marginal_rnDeriv M P hmono hsup
  let a (k : ℕ) := (P k).rnDeriv M
  have hm (k : ℕ) : Measurable (fun x => a k x * f x) :=
    ((P k).measurable_rnDeriv M).mul hf
  calc
    _ = ∫⁻ x, ⨆ k, a k x * f x ∂M := by
      apply lintegral_congr_ae
      filter_upwards [ha] with x hx
      rw [← ENNReal.iSup_mul, hx.2, one_mul]
    _ = ⨆ k, ∫⁻ x, a k x * f x ∂M := by
      apply lintegral_iSup' (fun k => (hm k).aemeasurable)
      filter_upwards [ha] with x hx i j hij
      have hw := hx.1 hij
      change a i x * f x ≤ a j x * f x
      gcongr
    _ = _ := by
      apply iSup_congr
      intro k
      change (∫⁻ x, (a k * f) x ∂M) = _
      rw [← lintegral_withDensity_eq_lintegral_mul _ ((P k).measurable_rnDeriv M) hf, hP]

end IncreasingMeasures

section OrderedLift

private def chartCount {B : Set ℂ} {m : ℕ} (S : Set (Conf × (Fin m → ℂ))) (ξ : Conf) : ℝ≥0∞ :=
  ∑' ι : Fin m ↪ Occ ξ,
    (windowSet B m).indicator (fun y => S.indicator 1 y.swap) (tuple ξ ι, erase ξ ι)

private theorem measurable_chartCount {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    {S : Set (Conf × (Fin m → ℂ))} (hS : MeasurableSet S) :
    Measurable (chartCount (B := B) S) :=
  measurable_occSum _ (((measurable_one.indicator hS).comp measurable_swap).indicator
    (measurableSet_windowSet hB m))

private theorem windowJoint_apply_chartCount (P : Measure Conf) {B : Set ℂ}
    (hB : MeasurableSet B) {m : ℕ} {S : Set (Conf × (Fin m → ℂ))} (hS : MeasurableSet S) :
    windowJoint P B m S = (m.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ξ, chartCount (B := B) S ξ ∂P := by
  rw [← lintegral_indicator_one hS, lintegral_windowJoint P hB m (measurable_one.indicator hS)]
  rfl

private theorem windowJoint_mono_of_measurable {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ)
    {P Q : Measure Conf} (hle : P ≤ Q) : windowJoint P B m ≤ windowJoint Q B m := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [windowJoint_apply_chartCount P hB hS, windowJoint_apply_chartCount Q hB hS]
  gcongr

private theorem windowJoint_restrict_sector (P : Measure Conf) {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) :
    windowJoint (P.restrict (sectorSet B m)) B m = windowJoint P B m := by
  ext S hS
  rw [windowJoint_apply_chartCount _ hB hS, windowJoint_apply_chartCount _ hB hS,
    ← lintegral_indicator (measurableSet_sectorSet hB m)]
  congr 1
  apply lintegral_congr
  intro ξ
  by_cases hξ : ξ ∈ sectorSet B m
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ]
    unfold chartCount
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro ι
    apply indicator_of_notMem
    exact fun h => hξ (toMeasure_eq_of_mem_windowSet ξ ι hB h)

end OrderedLift

/-- The cutoff limit and its first marginal are setwise suprema on the exact
ambient ordered carrier. Every lower constant is positive for its own cutoff. -/
theorem ginInf_ordered_cutoff_exhaustion (R : ℕ+) (m : ℕ) :
    ∃ P : ℕ → FiniteMeasure Conf,
      let J (k : ℕ) := windowJoint (P k : Measure Conf) (window R) m
      let W := windowReference (window R) m
      Monotone J ∧
      (∀ S, MeasurableSet S → ordered R m S = ⨆ k, J k S) ∧
      (∀ S, MeasurableSet S → (ordered R m).fst S = ⨆ k, (J k).fst S) ∧
      (∀ k, 0 < QGAssemble.lowerConstant R m k ∧
        ENNReal.ofReal (QGAssemble.lowerConstant R m k) • (J k).fst.prod W ≤ J k ∧
        J k ≤ ENNReal.ofReal (QGAssemble.upperConstant R m k) • (J k).fst.prod W) := by
  obtain ⟨P, hmono, _, hbound, hsup⟩ := VanQG.ginInf_orderedCutoffsAt_sup R m
  let J (k : ℕ) := windowJoint (P k : Measure Conf) (window R) m
  have hB : MeasurableSet (window R) := Metric.isOpen_ball.measurableSet
  have hJ (S : Set (Conf × (Fin m → ℂ))) (hS : MeasurableSet S) :
      ordered R m S = ⨆ k, J k S := by
    change windowJoint μ (window R) m S = _
    rw [← windowJoint_restrict_sector μ hB m, windowJoint_apply_chartCount _ hB hS]
    have he := lintegral_of_cutoff_sup (μ.restrict (sectorSet (window R) m))
      (fun k => (P k : Measure Conf)) hmono hsup (measurable_chartCount hB hS)
    rw [he, ENNReal.mul_iSup]
    exact iSup_congr fun k => (windowJoint_apply_chartCount _ hB hS).symm
  refine ⟨P, fun i j hij => windowJoint_mono_of_measurable hB m (hmono hij), hJ, ?_, ?_⟩
  · intro S hS
    simp_rw [Measure.fst_apply hS]
    exact hJ _ (measurable_fst hS)
  · intro k
    exact ⟨VanQG.lowerConstant_pos R m k, (hbound k).2⟩


/-- The ordered contract uses the same squared Vandermonde as the cutoff reference. -/
theorem vdmSq_eq_vdm2 {m : ℕ} (x : Fin m → ℂ) : vdmSq x = Ginibre.Finite.vdm2 x := by
  unfold vdmSq Ginibre.Finite.vdm2
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ext j
  simp

private theorem measurable_vdmSq_density (m : ℕ) :
    Measurable (fun x : Fin m → ℂ => ENNReal.ofReal (vdmSq x)) := by
  simp only [vdmSq_eq_vdm2]
  exact (Ginibre.Finite.continuous_vdm2 m).measurable.ennreal_ofReal

private theorem measurable_wt_density (m : ℕ) :
    Measurable (fun x : Fin m → ℂ => ENNReal.ofReal (Ginibre.Finite.wt x)) := by
  exact (Ginibre.Finite.continuous_wt m).measurable.ennreal_ofReal

private theorem ordered_absolutelyContinuous_of_cutoffs (R : ℕ+) (m : ℕ)
    (Jk : ℕ → Measure (Conf × (Fin m → ℂ)))
    (hsup : ∀ S, MeasurableSet S → ordered R m S = ⨆ k, Jk k S)
    (hupper : ∀ k, Jk k ≤ ENNReal.ofReal (QGAssemble.upperConstant R m k) •
      (Jk k).fst.prod (windowReference (window R) m)) :
    ordered R m ≪ (ordered R m).fst.prod (windowVolume R m) := by
  let J := ordered R m
  let M := J.fst
  let V := windowVolume R m
  let W := windowReference (window R) m
  let : IsFiniteMeasure W := (QGAssemble.reference R m).2
  let : SigmaFinite V := inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
  have hprod : M.prod W ≪ M.prod V := by
    change M.prod (V.withDensity _) ≪ M.prod V
    rw [prod_withDensity_right (measurable_wt_density m)]
    exact withDensity_absolutelyContinuous _ _
  have hcut (k : ℕ) : Jk k ≪ M.prod V := by
    have hle : Jk k ≤ J := Measure.le_iff.mpr fun s hs =>
      (le_iSup (fun j => Jk j s) k).trans_eq (hsup s hs).symm
    have hm : (Jk k).fst.prod W ≤ M.prod W := Measure.prod_mono (Measure.fst_mono hle) le_rfl
    exact (Measure.absolutelyContinuous_of_le_smul (hupper k)).trans
      ((Measure.absolutelyContinuous_of_le hm).trans hprod)
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hp
  rw [hsup s hs]
  simp only [hcut _ hp, iSup_const]

/-- The uncut ordered lift has a density with respect to its own exterior
marginal times restricted tuple volume. -/
theorem ginInf_ordered_absolutelyContinuous (R : ℕ+) (m : ℕ) :
    ordered R m ≪ (ordered R m).fst.prod (windowVolume R m) := by
  obtain ⟨P, _, hsup, _, hbounds⟩ := ginInf_ordered_cutoff_exhaustion R m
  exact ordered_absolutelyContinuous_of_cutoffs R m
    (fun k => windowJoint (P k : Measure Conf) (window R) m) hsup (fun k => (hbounds k).2.2)

/-- A measurable Radon–Nikodym representative on the ambient ordered product.
Its Vandermonde lower constant is positive for almost every exterior and is
uniform over the tuples in that exterior's section. -/
theorem ginInf_ordered_rnDeriv (R : ℕ+) (m : ℕ) :
    let J := ordered R m
    let V := windowVolume R m
    let w := J.rnDeriv (J.fst.prod V)
    Measurable w ∧ J = (J.fst.prod V).withDensity w ∧
      ∀ᵐ η ∂J.fst, ∃ b : ℝ, 0 < b ∧
        ∀ᵐ x ∂V, ENNReal.ofReal (b * vdmSq x) ≤ w (η,x) := by
  let J := ordered R m
  let M := J.fst
  let V := windowVolume R m
  let W := windowReference (window R) m
  let σ := M.prod V
  let w := J.rnDeriv σ
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
  let : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure J.fst)
  let : IsFiniteMeasure W := (QGAssemble.reference R m).2
  let : SigmaFinite V := inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
  let : SigmaFinite σ := inferInstanceAs (SigmaFinite (M.prod V))
  obtain ⟨P, hMon, hsup, hsupF, hcomp⟩ := ginInf_ordered_cutoff_exhaustion R m
  let Jk (k : ℕ) := windowJoint (P k : Measure Conf) (window R) m
  have hacc : J ≪ σ :=
    ordered_absolutelyContinuous_of_cutoffs R m Jk hsup (fun k => (hcomp k).2.2)
  have hw : Measurable w := J.measurable_rnDeriv σ
  have hwd : σ.withDensity w = J := Measure.withDensity_rnDeriv_eq _ _ hacc
  refine ⟨hw, hwd.symm, ?_⟩
  let Λ (k : ℕ) := (Jk k).fst
  let a (k : ℕ) := (Λ k).rnDeriv M
  have hΛ : Monotone Λ := fun _ _ hij => Measure.fst_mono (hMon hij)
  obtain ⟨haRep, haSupr⟩ := cutoff_marginal_rnDeriv M Λ hΛ hsupF
  let γ := Real.exp (-(m : ℝ) * QGAssemble.radiusReal R ^ 2)
  have hγ : 0 < γ := Real.exp_pos _
  let d₀ (x : Fin m → ℂ) := ENNReal.ofReal (vdmSq x)
  have hd₀ : Measurable d₀ := measurable_vdmSq_density m
  have href : ENNReal.ofReal γ • V.withDensity d₀ ≤ W := by
    change ENNReal.ofReal γ • (V.withDensity
      (fun x => ENNReal.ofReal (vdmSq x))) ≤ W
    simp only [vdmSq_eq_vdm2]
    exact (VanQG.windowReference_gaussian_bounds R m).1
  have hLo (k : ℕ) : ∀ᵐ y ∂σ,
      ENNReal.ofReal (QGAssemble.lowerConstant R m k) *
        (a k y.1 * (ENNReal.ofReal γ * d₀ y.2)) ≤ w y := by
    let l := ENNReal.ofReal (QGAssemble.lowerConstant R m k)
    have hprod := Measure.prod_mono (μ := Λ k) (μ' := Λ k) le_rfl href
    have hle : l • (Λ k).prod (ENNReal.ofReal γ • V.withDensity d₀) ≤ J := by
      apply le_trans _ ((hcomp k).2.1.trans ?_)
      · gcongr
      · exact Measure.le_iff.mpr fun s hs =>
          (le_iSup (fun j => Jk j s) k).trans_eq (hsup s hs).symm
    have hg : Measurable (fun x => ENNReal.ofReal γ * d₀ x) := measurable_const.mul hd₀
    have hm : Measurable (fun y : Conf × (Fin m → ℂ) =>
        a k y.1 * (ENNReal.ofReal γ * d₀ y.2)) :=
      (((Λ k).measurable_rnDeriv M).comp measurable_fst).mul (hg.comp measurable_snd)
    have hrewrite :
        (Λ k).prod (ENNReal.ofReal γ • V.withDensity d₀) =
          σ.withDensity (fun y => a k y.1 * (ENNReal.ofReal γ * d₀ y.2)) := by
      rw [← haRep k, ← withDensity_smul _ hd₀]
      exact prod_withDensity ((Λ k).measurable_rnDeriv M) hg
    rw [hrewrite, ← withDensity_smul _ hm, ← hwd] at hle
    exact ae_le_of_density_le σ (measurable_const.mul hm) hle
  have hrows : ∀ᵐ η ∂M, ∀ᵐ x ∂V, ∀ k,
      ENNReal.ofReal (QGAssemble.lowerConstant R m k) *
        (a k η * (ENNReal.ofReal γ * d₀ x)) ≤ w (η,x) :=
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hLo)
  filter_upwards [haSupr, hrows] with η hη hrow
  have hsupA : (⨆ k, a k η) = 1 := hη.2
  obtain ⟨k, hk⟩ : ∃ k, 0 < a k η := by
    by_contra! hn
    have hz (k : ℕ) : a k η = 0 := le_antisymm (hn k) bot_le
    simp only [hz, iSup_const, zero_ne_one] at hsupA
  have htop : a k η ≠ ⊤ := ((le_iSup (fun j => a j η) k).trans_eq hsupA).trans_lt
    ENNReal.one_lt_top |>.ne
  let l := QGAssemble.lowerConstant R m k
  let b := l * (a k η).toReal * γ
  have hl : 0 < l := (hcomp k).1
  have hto : 0 < (a k η).toReal := ENNReal.toReal_pos hk.ne' htop
  refine ⟨b, mul_pos (mul_pos hl hto) hγ, ?_⟩
  filter_upwards [hrow] with x hx
  calc
    ENNReal.ofReal (b * vdmSq x) =
        ENNReal.ofReal l * (a k η * (ENNReal.ofReal γ * d₀ x)) := by
      simp only [b, mul_assoc, ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hto.le,
        ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_toReal htop, d₀]
    _ ≤ w (η,x) := hx k

/-- The uncut ordered-window comparison for the ordinary Ginibre law. -/
theorem ginInf_H4 : H4 := by
  intro R m _
  exact ⟨_, ginInf_ordered_rnDeriv R m⟩


section Disintegration

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem density_row_mass (J : Measure (α × β)) [IsFiniteMeasure J]
    (V : Measure β) [SigmaFinite V] (w : α × β → ℝ≥0∞) (hw : Measurable w)
    (hJ : J = (J.fst.prod V).withDensity w) :
    ∀ᵐ η ∂J.fst, (∫⁻ x, w (η,x) ∂V) = 1 := by
  let M := J.fst
  let r (η : α) := ∫⁻ x, w (η,x) ∂V
  have hr : Measurable r := hw.lintegral_prod_right'
  have hMarg : M.withDensity r = M := by
    ext A hA
    have hrect : A ×ˢ (univ : Set β) = Prod.fst ⁻¹' A := by ext p; simp
    calc
      M.withDensity r A = ∫⁻ η in A, r η ∂M := withDensity_apply r hA
      _ = ∫⁻ y in A ×ˢ (univ : Set β), w y ∂M.prod V := by
        rw [setLIntegral_prod _ hw.aemeasurable, Measure.restrict_univ]
      _ = ((M.prod V).withDensity w) (A ×ˢ (univ : Set β)) :=
        (withDensity_apply _ (hA.prod MeasurableSet.univ)).symm
      _ = M A := by
        rw [← hJ, hrect]
        exact (Measure.fst_apply hA).symm
  apply (withDensity_eq_iff_of_sigmaFinite hr.aemeasurable
    (measurable_one : Measurable (1 : α → ℝ≥0∞)).aemeasurable).mp
  rw [hMarg, withDensity_one]

end Disintegration

/-- The measurable ambient density integrates to one in almost every
exterior section, with respect to the ordered lift's own first marginal. -/
theorem ginInf_ordered_rnDeriv_row_mass (R : ℕ+) (m : ℕ) :
    let J := ordered R m
    let V := windowVolume R m
    let w := J.rnDeriv (J.fst.prod V)
    ∀ᵐ η ∂J.fst, (∫⁻ x, w (η,x) ∂V) = 1 := by
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure (ordered R m) := isFiniteMeasure_windowJoint μ (window R) m
  let : SigmaFinite (windowVolume R m) :=
    inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
  obtain ⟨hw, hJ, _⟩ := ginInf_ordered_rnDeriv R m
  exact density_row_mass (ordered R m) (windowVolume R m) _ hw hJ

/-- The density sections are versions of the ordered conditional kernel with
the existing first marginal as exterior law. -/
theorem ginInf_ordered_condKernel_eq_rnDeriv (R : ℕ+) (m : ℕ) :
    let J := ordered R m
    let V := windowVolume R m
    let w := J.rnDeriv (J.fst.prod V)
    letI : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
    letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
    ∀ᵐ η ∂J.fst, J.condKernel η = V.withDensity (fun x => w (η,x)) := by
  let J := ordered R m
  let V := windowVolume R m
  let w := J.rnDeriv (J.fst.prod V)
  let M := J.fst
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
  let : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure J.fst)
  let : SigmaFinite V := inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
  obtain ⟨hw, hJ, _⟩ := ginInf_ordered_rnDeriv R m
  let K₀ := (Kernel.const Conf V).withDensity (fun η x => w (η,x))
  have hK₀ (η : Conf) : K₀ η = V.withDensity (fun x => w (η,x)) := by
    have hmeas : Measurable (Function.uncurry (fun η : Conf => fun x : Fin m → ℂ => w (η,x))) :=
      hw
    rw [Kernel.withDensity_apply _ hmeas]
    rfl
  let A := {η | (∫⁻ x, w (η,x) ∂V) = 1}
  have hA : MeasurableSet A := hw.lintegral_prod_right' (measurableSet_singleton 1)
  have ha : ∀ᵐ η ∂M, η ∈ A := ginInf_ordered_rnDeriv_row_mass R m
  let K := Kernel.piecewise hA K₀ 0
  have hk (η : Conf) (hη : η ∈ A) : K η = V.withDensity (fun x => w (η,x)) := by
    rw [Kernel.piecewise_apply, ite_eq_left hη, hK₀]
  let : IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, fun η => by
    by_cases hη : η ∈ A
    · rw [hk η hη, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hη.le
    · simp [K, Kernel.piecewise_apply, hη]⟩
  have hprod : M ⊗ₘ K = J := by
    ext S hS
    calc
      (M ⊗ₘ K) S = ∫⁻ η, K η (Prod.mk η ⁻¹' S) ∂M := Measure.compProd_apply hS
      _ = ∫⁻ η, ∫⁻ x, S.indicator w (η,x) ∂V ∂M := by
        apply lintegral_congr_ae
        filter_upwards [ha] with η hη
        rw [hk η hη, withDensity_apply _ (measurable_prodMk_left hS),
          ← lintegral_indicator (measurable_prodMk_left hS)]
        rfl
      _ = ∫⁻ y, S.indicator w y ∂M.prod V :=
        (lintegral_prod _ (hw.indicator hS).aemeasurable).symm
      _ = J S := by
        rw [lintegral_indicator hS, ← withDensity_apply _ hS]
        exact congrArg (fun Q : Measure (Conf × (Fin m → ℂ)) => Q S) hJ.symm
  have hdis : M ⊗ₘ J.condKernel = J := Measure.disintegrate _ _
  have heq : J.condKernel =ᵐ[M] K :=
    Kernel.ae_eq_of_compProd_eq (hdis.trans hprod.symm)
  filter_upwards [heq, ha] with η hη hAη
  exact hη.trans (hk η hAη)

/-- Reinserting the ordered labels gives the original sector restriction, and
the exterior and the unordered tuple can be recovered after reinsertion. -/
theorem ginInf_ordered_reinsert (R : ℕ+) (m : ℕ) :
    (ordered R m).map reinsert = μ.restrict (sectorSet (window R) m) ∧
    ∀ᵐ y ∂ordered R m, (VanQG.E R (reinsert y), VanQG.I R (reinsert y)) =
      (y.1, ofTuple y.2) :=
  ⟨windowJoint_map_reinsert μ Metric.isOpen_ball.measurableSet m,
    VanQG.ae_reinsert_window_support μ R m⟩

open private vdm2_permAct_eq from Ginibre.Dyn.VanReference

/-- One full tuple set per exterior works for all permutations of the labels. -/
theorem ginInf_ordered_rnDeriv_perm_lower (R : ℕ+) (m : ℕ) :
    let J := ordered R m
    let V := windowVolume R m
    let w := J.rnDeriv (J.fst.prod V)
    ∀ᵐ η ∂J.fst, ∃ b : ℝ, 0 < b ∧
      ∀ᵐ x ∂V, ∀ p : Equiv.Perm (Fin m),
        ENNReal.ofReal (b * vdmSq x) ≤ w (η, Ginibre.Finite.permAct p x) := by
  let J := ordered R m
  let V := windowVolume R m
  let w := J.rnDeriv (J.fst.prod V)
  let B := windowLabels (window R) m
  have hp (p : Equiv.Perm (Fin m)) : MeasurePreserving (Ginibre.Finite.permAct p) V V := by
    have hpre : Ginibre.Finite.permAct p ⁻¹' B = B := by
      ext x
      change (∀ i, x (p i) ∈ window R) ↔ ∀ i, x i ∈ window R
      exact ⟨fun h i => by simpa only [Equiv.apply_symm_apply] using h (p.symm i),
        fun h i => h (p i)⟩
    have hB : MeasurableSet B :=
      measurableSet_windowLabels (B := window R) Metric.isOpen_ball.measurableSet m
    have h := (Ginibre.Finite.permAct_measurePreserving p).restrict_preimage hB
    change MeasurePreserving _ (volume.restrict (Ginibre.Finite.permAct p ⁻¹' B))
      (volume.restrict B) at h
    rw [hpre] at h
    exact h
  obtain ⟨_, _, hLower⟩ := ginInf_ordered_rnDeriv R m
  filter_upwards [hLower] with η hη
  obtain ⟨b, hb, h⟩ := hη
  refine ⟨b, hb, ae_all_iff.mpr fun p => ?_⟩
  filter_upwards [(hp p).quasiMeasurePreserving.ae h] with x hx
  change ENNReal.ofReal (b * vdmSq (Ginibre.Finite.permAct p x)) ≤ _ at hx
  rwa [vdmSq_eq_vdm2, vdm2_permAct_eq, ← vdmSq_eq_vdm2] at hx

end Ginibre.Fluct.T2
