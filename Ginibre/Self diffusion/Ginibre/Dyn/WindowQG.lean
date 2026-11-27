import Ginibre.Dyn.SectorLift
import Ginibre.Finite.Weight
import Ginibre.Limit.Abstract

/-!
# Window quasi-Gibbs data (dB1 as an input)
This is the cutoff contract of DB1-RR-SPEC §(a) and M10-SPEC-v2 M10.5.
The joint measure uses ambient ordered tuples, as in `SectorLift.windowJoint`.
-/

namespace Ginibre.Dyn
open Filter MeasureTheory ProbabilityTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.SectorLift
open scoped ENNReal
noncomputable section

/-- The ambient carrier of the window's label subtype. -/
def windowLabels (B : Set ℂ) (m : ℕ) : Set (Fin m → ℂ) :=
  {x | ∀ i, x i ∈ B}

theorem measurableSet_windowLabels {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet (windowLabels B m) := by
  have he : windowLabels B m = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' B := by
    ext x
    simp [windowLabels]
  rw [he]
  exact MeasurableSet.iInter (fun i : Fin m => measurable_pi_apply i hB)

/-- The comparisons on the label subtype and after inclusion into the ambient tuple
space are equivalent. The subtype has its induced measurable space. -/
theorem windowLabel_comparison_map_iff {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (κ W : Measure (windowLabels B m)) (a c : ℝ≥0∞) :
    let e : windowLabels B m → (Fin m → ℂ) := Subtype.val
    (a • W.map e ≤ κ.map e ∧ κ.map e ≤ c • W.map e) ↔
      (a • W ≤ κ ∧ κ ≤ c • W) := by
  dsimp only
  have he : MeasurableEmbedding (Subtype.val : windowLabels B m → (Fin m → ℂ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_windowLabels hB m)
  have horder (μ ν : Measure (windowLabels B m)) :
      μ.map Subtype.val ≤ ν.map Subtype.val ↔ μ ≤ ν := by
    constructor
    · intro h
      apply Measure.le_iff.2
      intro s hs
      have hi := h (Subtype.val '' s)
      rwa [he.map_apply, he.map_apply, he.injective.preimage_image] at hi
    · exact fun h => Measure.map_mono h he.measurable
  rw [← Measure.map_smul _ he.measurable.aemeasurable,
    ← Measure.map_smul _ he.measurable.aemeasurable, horder, horder]

/-- Every ambient measure concentrated on the window is the image of its pullback.
Together with `windowLabel_comparison_map_iff`, this lets a construction use either carrier. -/
theorem windowLabel_map_comap {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (κ : Measure (Fin m → ℂ)) (hκ : κ (windowLabels B m)ᶜ = 0) :
    (κ.comap (Subtype.val : windowLabels B m → (Fin m → ℂ))).map Subtype.val = κ := by
  rw [map_comap_subtype_coe (measurableSet_windowLabels hB m)]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hκ)

/-- The ambient version of the Boltzmann reference in (2.8).
The factor (1/m!) belongs to the Campbell lift; constant factors in the reference
measure can be absorbed into the comparison constant. -/
def windowReference (B : Set ℂ) (m : ℕ) : Measure (Fin m → ℂ) :=
  (volume.restrict (windowLabels B m)).withDensity
    (fun x => ENNReal.ofReal (Ginibre.Finite.wt x))

/-- The empty-label reference is unit mass at the empty tuple. -/
theorem windowReference_zero (B : Set ℂ) :
    windowReference B 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  have hB : windowLabels B 0 = Set.univ := by
    ext x
    simp [windowLabels]
  have hw : (fun x : Fin 0 → ℂ => ENNReal.ofReal (Ginibre.Finite.wt x)) = 1 := by
    funext x
    simp [Ginibre.Finite.wt, Ginibre.Finite.vdm2]
  rw [windowReference, hB, Measure.restrict_univ, hw, withDensity_one]
  exact Measure.volume_pi_eq_dirac _

theorem windowReference_supported {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    windowReference B m (windowLabels B m)ᶜ = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurableSet_windowLabels hB m).compl]
  simp

/-- The disintegration lives on the same label carrier as the reference, almost everywhere. -/
theorem windowJoint_condKernel_supported (P : Measure Conf) [IsFiniteMeasure P]
    (B : Set ℂ) [Fact (MeasurableSet B)] (m : ℕ) :
    let J := windowJoint P B m
    ∀ᵐ ζ ∂J.fst, J.condKernel ζ (windowLabels B m)ᶜ = 0 := by
  let J := windowJoint P B m
  have h : ∀ᵐ y ∂J, (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0 :=
    ae_windowJoint P (Fact.out : MeasurableSet B) m
  have hd : J.fst ⊗ₘ J.condKernel = J := windowJoint_disintegrate P B m
  rw [← hd] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with ζ hζ
  apply mem_ae_iff.1
  filter_upwards [hζ] with x hx
  exact hx.1

/-- The open window in Osada (2.6). -/
def qgBall (R : ℕ+) : Set ℂ := Metric.ball 0 (R : ℕ)

/-- Data for Definition 2.1, specialized to the Ginibre Boltzmann weight.
The finite-sector field is the type witness for the weak finite-measure limit in (2.7).
The kernel in (2.8)–(2.10) is for the normalized ordered Campbell lift. -/
structure WindowQGData (P : Measure Conf) where
  radius : ℕ → ℕ+
  radius_strictMono : StrictMono radius
  radius_tendsto : Tendsto (fun b => (radius b : ℕ)) atTop atTop
  cutoff : ℕ → ℕ → ℕ → FiniteMeasure Conf
  sectorFinite : ∀ b m, IsFiniteMeasure (P.restrict (sectorSet (qgBall (radius b)) m))
  cutoff_mono : ∀ b m, Monotone (fun k => (cutoff b m k : Measure Conf))
  cutoff_tendsto : ∀ b m, Tendsto (cutoff b m) atTop
    (𝓝 (⟨P.restrict (sectorSet (qgBall (radius b)) m), sectorFinite b m⟩ :
      FiniteMeasure Conf))
  comparison : ∀ b m k,
    letI : Fact (MeasurableSet (qgBall (radius b))) := ⟨Metric.isOpen_ball.measurableSet⟩
    let J := windowJoint (cutoff b m k : Measure Conf) (qgBall (radius b)) m
    letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
    ∀ᵐ ζ ∂J.fst, ∃ c : ℝ, 0 < c ∧
      ENNReal.ofReal c⁻¹ • windowReference (qgBall (radius b)) m ≤ J.condKernel ζ ∧
      J.condKernel ζ ≤ ENNReal.ofReal c • windowReference (qgBall (radius b)) m

/-- The dB1 input of the M10.5 assembly. -/
def GinibreWindowQG (P : Measure Conf) : Prop := Nonempty (WindowQGData P)

namespace WindowQGData

/-- The cutoff is a submeasure of the sector restriction, by weak convergence of the
increasing tail. This is a consequence of (2.7). -/
theorem cutoff_le_sector {P : Measure Conf} (D : WindowQGData P) (b m k : ℕ) :
    (D.cutoff b m k : Measure Conf) ≤ P.restrict (sectorSet (qgBall (D.radius b)) m) := by
  have ht : Tendsto (fun j : ℕ => D.cutoff b m (j + k)) atTop
      (𝓝 (⟨P.restrict (sectorSet (qgBall (D.radius b)) m), D.sectorFinite b m⟩ :
        FiniteMeasure Conf)) :=
    (D.cutoff_tendsto b m).comp (tendsto_add_atTop_nat k)
  simpa using GinibreLimit.le_smul_of_tendsto (R := 1) ENNReal.one_ne_top
    (μs := fun _ => D.cutoff b m k) tendsto_const_nhds ht
    (fun j => by simpa using D.cutoff_mono b m (Nat.le_add_left k j))

/-- In particular the cutoff is dominated by the original law. -/
theorem cutoff_le {P : Measure Conf} (D : WindowQGData P) (b m k : ℕ) :
    (D.cutoff b m k : Measure Conf) ≤ P :=
  (D.cutoff_le_sector b m k).trans Measure.restrict_le_self

/-- The normalized lift can be applied to each cutoff on its sector. -/
theorem cutoff_supported {P : Measure Conf} (D : WindowQGData P) (b m k : ℕ) :
    (D.cutoff b m k : Measure Conf) (sectorSet (qgBall (D.radius b)) m)ᶜ = 0 := by
  apply le_antisymm ((D.cutoff_le_sector b m k) _ |>.trans_eq _) bot_le
  have hm : MeasurableSet (sectorSet (qgBall (D.radius b)) m) :=
    measurableSet_sectorSet Metric.isOpen_ball.measurableSet m
  rw [Measure.restrict_apply hm.compl]
  simp


/-- The sector restriction is the setwise increasing limit of the cutoffs. -/
theorem cutoff_apply_eq_iSup {P : Measure Conf} (D : WindowQGData P) (b m : ℕ)
    {s : Set Conf} (hs : MeasurableSet s) :
    P.restrict (sectorSet (qgBall (D.radius b)) m) s =
      ⨆ k, (D.cutoff b m k : Measure Conf) s := by
  let μ (k : ℕ) : Measure Conf := D.cutoff b m k
  let ν := P.restrict (sectorSet (qgBall (D.radius b)) m)
  let diff (k : ℕ) := μ (k + 1) - μ k
  let σ := μ 0 + Measure.sum diff
  let (k : ℕ) : IsFiniteMeasure (μ k) := inferInstanceAs
    (IsFiniteMeasure (D.cutoff b m k : Measure Conf))
  have htel (k : ℕ) : μ 0 + ∑ j ∈ Finset.range k, diff j = μ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, add_comm (μ k)]
      exact Measure.sub_add_cancel_of_le (D.cutoff_mono b m (Nat.le_succ k))
  have hsup (A : Set Conf) (hA : MeasurableSet A) : σ A = ⨆ k, μ k A := by
    simp only [σ, Measure.add_apply, Measure.sum_apply _ hA, ENNReal.tsum_eq_iSup_nat,
      ENNReal.add_iSup]
    apply iSup_congr
    intro k
    simpa only [Measure.add_apply, Measure.finsetSum_apply, hA] using
      congrArg (fun M : Measure Conf => M A) (htel k)
  have hle : σ ≤ ν := Measure.le_iff.2 fun A hA =>
    (hsup A hA).trans_le (iSup_le fun k => D.cutoff_le_sector b m k A)
  have : IsFiniteMeasure ν := D.sectorFinite b m
  have : IsFiniteMeasure σ := ⟨(hle Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hge : ν ≤ σ := by
    have hweak := GinibreLimit.le_smul_of_tendsto (R := 1)
      (νs := fun _ => (⟨σ, inferInstance⟩ : FiniteMeasure Conf)) ENNReal.one_ne_top
      (D.cutoff_tendsto b m) tendsto_const_nhds (fun k => by
        rw [one_smul]
        change μ k ≤ σ
        exact Measure.le_iff.2 fun A hA =>
          (le_iSup (fun j => μ j A) k).trans_eq (hsup A hA).symm)
    rw [one_smul] at hweak
    exact hweak
  have he : ν = σ := le_antisymm hge hle
  exact (congrArg (fun M : Measure Conf => M s) he).trans (hsup s hs)

end WindowQGData
end
end Ginibre.Dyn
