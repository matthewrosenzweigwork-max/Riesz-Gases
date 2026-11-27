import Ginibre.OsadaMatch.RawVersion
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The residual published upper-family interface and its canonical-path Borel
version, with deterministic-time Markov and association transferred together. -/

noncomputable section

namespace Ginibre.OsadaMatch

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.DiffusionUniqueness (ev past pt)
open Ginibre.Dyn.GinForm (ginForm ginForm_semigroup_one)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.UnmarkedForm (oneV oneV_ae)
open Ginibre.Dyn.VanIdentification (UPath MarkovAt VanUpperAssoc)

/-- The raw deterministic-time Markov identity on the uncompleted past σ-field.
The next row is evaluated as a measure even if the row map is only universally
measurable. -/
def SourceMarkovAt (p : Conf → Measure UPath) (ξ : Conf) (t s : ℝ≥0) : Prop :=
  ∀ (A : Set UPath), MeasurableSet[past t] A → ∀ (B : Set Conf), MeasurableSet B →
    p ξ (A ∩ ev (t + s) ⁻¹' B) = ∫⁻ w in A, p (ev t w) (ev s ⁻¹' B) ∂(p ξ)

/-- Association with a source upper semigroup, on the source's positive-time
bounded Borel tests in L²(μ). The semigroup acts on the pinned value space. -/
def SourceUpperAssoc
    (T : ℝ≥0 → Lp ℝ 2 mu →L[ℝ] Lp ℝ 2 mu) (p : Conf → Measure UPath) : Prop :=
  ∀ (t : ℝ≥0), 0 < t → ∀ (f : Conf → ℝ), Measurable f →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ hf : MemLp f 2 mu,
      (fun ξ => ∫ w, f (ev t w) ∂(p ξ)) =ᵐ[mu] T t (hf.toLp f)

/-- Residual hypotheses about the published source rows themselves. None of the
source-family fields is discharged by this interface. At C2 assembly, supply
the capacity of the literal source upper form as cap and its L² semigroup as T.
A source given on qeDomain is totalized with a fixed probability row (for
example a Dirac path) outside that domain. -/
structure PublishedFamily (cap : Set Conf → ℝ≥0∞)
    (T : ℝ≥0 → Lp ℝ 2 mu →L[ℝ] Lp ℝ 2 mu) where
  qeDomain : Set Conf
  qe_compl : cap qeDomainᶜ = 0
  good : Set Conf
  good_subset : good ⊆ qeDomain
  good_borel : MeasurableSet good
  good_full : mu goodᶜ = 0
  row : Conf → Measure UPath
  probability : ∀ ξ, IsProbabilityMeasure (row ξ)
  universal : UniversallyMeasurableRows row
  normal : ∀ ξ ∈ good, ∀ᵐ w ∂row ξ, ev 0 w = ξ
  markov_raw : ∀ t s : ℝ≥0, ∀ᵐ ξ ∂mu, SourceMarkovAt row ξ t s
  upper_assoc : SourceUpperAssoc T row

/-- Countable generation uses the compact-open second-countability theorem,
and the Borel σ-algebra of continuous maps. -/
theorem sourceUPath_countablyGenerated : MeasurableSpace.CountablyGenerated UPath := by
  let : SecondCountableTopology UPath :=
    ContinuousMap.instSecondCountableTopology (X := ℝ≥0) (Y := Conf)
  exact BorelSpace.countablyGenerated

private theorem source_measurable_ev (t : ℝ≥0) : Measurable (ev (X := Conf) t) :=
  ContinuousMap.measurable_eval t

/-- The raw Markov integrand is measurable in the completion of the starting
path law, by universality for that row's time marginal. -/
theorem nullMeasurable_source_future {p : Conf → Measure UPath}
    (hp : ∀ ξ, IsProbabilityMeasure (p ξ)) (hu : UniversallyMeasurableRows p)
    (ξ : Conf) (t s : ℝ≥0) {B : Set Conf} (hB : MeasurableSet B) :
    NullMeasurable (fun w => p (ev t w) (ev s ⁻¹' B)) (p ξ) := by
  let := hp ξ
  have ht := source_measurable_ev t
  have : IsProbabilityMeasure ((p ξ).map (ev t)) :=
    ⟨by rw [Measure.map_apply ht MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact (hu ((p ξ).map (ev t)) _ (source_measurable_ev s hB)).comp_quasiMeasurePreserving
    ⟨ht, Measure.AbsolutelyContinuous.rfl⟩

namespace PublishedFamily

variable {cap : Set Conf → ℝ≥0∞} {T : ℝ≥0 → Lp ℝ 2 mu →L[ℝ] Lp ℝ 2 mu}

/-- A simultaneous version of all probability rows on a single Borel,
μ-conull subset of the source's usable domain. -/
structure Version (F : PublishedFamily cap T) (R : Kernel Conf UPath) (G : Set Conf) : Prop where
  markovKernel : IsMarkovKernel R
  measurableSet : MeasurableSet G
  full : mu Gᶜ = 0
  subset_good : G ⊆ F.good
  agree : ∀ ξ ∈ G, R ξ = F.row ξ

/-- The reviewed Borel modification applied to the usable source starts. -/
theorem exists_version (F : PublishedFamily cap T) :
    ∃ (R : Kernel Conf UPath) (G : Set Conf), F.Version R G := by
  let := sourceUPath_countablyGenerated
  obtain ⟨R, G, hR, hG, hFull, hSub, hEq⟩ :=
    exists_markovKernel_version_on mu F.row F.probability F.universal F.good_borel F.good_full
  exact ⟨R, G, hR, hG, hFull, hSub, hEq⟩

namespace Version

variable {F : PublishedFamily cap T} {R : Kernel Conf UPath} {G : Set Conf}

/-- Agreement is equality of measures, on one event for all path tests. -/
theorem ae_eq (h : F.Version R G) : ∀ᵐ ξ ∂mu, R ξ = F.row ξ :=
  ((ae_iff).2 h.full : ∀ᵐ ξ ∂mu, ξ ∈ G).mono h.agree

/-- The Borel mixture equals the bind of the original, a.e. measurable rows. -/
theorem bind_eq_raw (h : F.Version R G) : mu.bind R = mu.bind F.row :=
  bind_eq_bind_raw h.ae_eq

/-- Normality on the common agreement set. -/
theorem normal (h : F.Version R G) (ξ : Conf) (hξ : ξ ∈ G) :
    ∀ᵐ w ∂(R ξ), ev 0 w = ξ := by
  rw [h.agree ξ hξ]
  exact F.normal ξ (h.subset_good hξ)

/-- Association with the source semigroup is preserved by the Borel version. -/
theorem upper_assoc (h : F.Version R G) : SourceUpperAssoc T R := by
  intro t ht f hm hb hf
  filter_upwards [h.ae_eq, F.upper_assoc t ht f hm hb hf] with ξ hξ hUpper
  exact hξ.symm ▸ hUpper

private theorem integral_coeLp (v : Lp ℝ 2 mu) :
    (∫ x, v x ∂mu) = inner ℝ v oneV := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneV_ae] with x hx
  simp [hx]

/-- Fixed-time stationarity follows from source association, symmetry, and
preservation of the constant one at positive times. Normality gives time zero. -/
theorem stationary (h : F.Version R G)
    (hSymm : ∀ t : ℝ≥0, 0 < t → IsSelfAdjoint (T t))
    (hOne : ∀ t : ℝ≥0, 0 < t → T t oneV = oneV)
    (t : ℝ≥0) : (mu.bind R).map (ev t) = mu := by
  let := h.markovKernel
  change ((R ∘ₘ mu).map (ev t)) = mu
  ext B hB
  let f : Conf → ℝ := B.indicator 1
  have hfM : Measurable f := measurable_const.indicator hB
  have hb : ∀ x, |f x| ≤ 1 := fun x => by by_cases hx : x ∈ B <;> simp [f, hx]
  have hf : MemLp f 2 mu := (memLp_const 1).indicator hB
  have hwM := hfM.comp (source_measurable_ev t)
  have hwI : Integrable (fun w => f (ev t w)) (R ∘ₘ mu) :=
    Integrable.of_bound hwM.aestronglyMeasurable 1
      (.of_forall fun w => by simpa [Real.norm_eq_abs] using hb (ev t w))
  suffices hInt : (∫ w, f (ev t w) ∂(R ∘ₘ mu)) = ∫ x, f x ∂mu by
    rw [← integral_map (source_measurable_ev t).aemeasurable hfM.aestronglyMeasurable] at hInt
    simp only [f, integral_indicator_one hB, measureReal_def] at hInt
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hInt
  have hComp :
      (∫ w, f (ev t w) ∂(R ∘ₘ mu)) = ∫ ξ, ∫ w, f (ev t w) ∂(R ξ) ∂mu := by
    change (∫ w, f (ev t w) ∂((R ∘ₖ Kernel.const Unit mu) ())) = _
    rw [Kernel.integral_comp (by exact hwI), Kernel.const_apply]
  rw [hComp]
  by_cases ht : 0 < t
  · calc
      _ = ∫ x, (T t (hf.toLp f)) x ∂mu := integral_congr_ae (h.upper_assoc t ht f hfM ⟨1, hb⟩ hf)
      _ = inner ℝ (T t (hf.toLp f)) oneV := integral_coeLp _
      _ = inner ℝ (hf.toLp f) oneV := by
        calc
          _ = inner ℝ (hf.toLp f) (T t oneV) :=
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hSymm t ht)) (hf.toLp f) oneV
          _ = _ := by rw [hOne t ht]
      _ = ∫ x, f x ∂mu := (integral_coeLp _).symm.trans (integral_congr_ae hf.coeFn_toLp)
  · obtain rfl : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    apply integral_congr_ae
    have hG : ∀ᵐ ξ ∂mu, ξ ∈ G := (ae_iff).2 h.full
    filter_upwards [hG] with ξ hξ
    let : IsProbabilityMeasure (R ξ) := inferInstance
    rw [integral_congr_ae ((h.normal ξ hξ).mono (fun w hw => congrArg f hw)),
      integral_const, probReal_univ, one_smul]

/-- At each fixed time the patched starts are avoided by the version row for
μ-a.e. initial state. The event inside a row is independent of future tests. -/
theorem ae_mem_at (h : F.Version R G) (t : ℝ≥0)
    (hStat : (mu.bind R).map (ev t) = mu) :
    ∀ᵐ ξ ∂mu, ∀ᵐ w ∂(R ξ), ev t w ∈ G := by
  have hMap : ∀ᵐ x ∂(mu.bind R).map (ev t), x ∈ G := by
    rw [hStat]
    exact (ae_iff).2 h.full
  exact Measure.ae_ae_of_ae_bind R.aemeasurable
    ((ae_map_iff (source_measurable_ev t).aemeasurable h.measurableSet).mp hMap)

/-- For each deterministic pair of times, the source Markov identity carries
over on one μ-a.e. event for all raw-past and future-coordinate test sets. -/
theorem markovAt (h : F.Version R G) (t s : ℝ≥0)
    (hStat : (mu.bind R).map (ev t) = mu) :
    ∀ᵐ ξ ∂mu, MarkovAt R ξ t s := by
  filter_upwards [h.ae_eq, h.ae_mem_at t hStat, F.markov_raw t s] with ξ hξ hAt hRaw
  intro A hA B hB
  have hEq : (fun w => pt R s (ev t w) B) =ᵐ[(R ξ).restrict A]
      fun w => F.row (ev t w) (ev s ⁻¹' B) :=
    ae_restrict_of_ae (hAt.mono fun w hw => by
      change pt R s (ev t w) B = F.row (ev t w) (ev s ⁻¹' B)
      rw [pt, Kernel.map_apply R (source_measurable_ev s), Measure.map_apply (source_measurable_ev s) hB,
        h.agree _ hw])
  calc
    _ = F.row ξ (A ∩ ev (t + s) ⁻¹' B) := by rw [hξ]
    _ = ∫⁻ w in A, F.row (ev t w) (ev s ⁻¹' B) ∂(F.row ξ) := hRaw A hA B hB
    _ = _ := by rw [← hξ]; exact (lintegral_congr_ae hEq).symm

/-- C2 identifies the literal source upper semigroup with the pinned core
semigroup. The latter supplies symmetry and conservativity and the resulting
kernel meets the existing plain association interface. -/
theorem vanUpperAssoc (h : F.Version R G) (hT : T = ginForm.semigroup) :
    VanUpperAssoc R := by
  have hStat (t : ℝ≥0) : (mu.bind R).map (ev t) = mu :=
    h.stationary (fun s _ => hT.symm ▸ ginForm.semigroup_selfAdjoint s)
      (fun s _ => hT.symm ▸ ginForm_semigroup_one s) t
  have hG : ∀ᵐ ξ ∂mu, ξ ∈ G := (ae_iff).2 h.full
  refine ⟨h.markovKernel, hG.mono h.normal, fun t s => h.markovAt t s (hStat t), ?_⟩
  intro t ht f hfM hb hf
  rw [← hT]
  filter_upwards [h.upper_assoc t ht f hfM hb hf] with ξ hUpper
  rw [ClosedForm.act, pt, Kernel.map_apply R (source_measurable_ev t),
    integral_map (source_measurable_ev t).aemeasurable hfM.aestronglyMeasurable]
  exact hUpper

end Version

/-- OM-C1 step 2, conditional on the source fields and C2's semigroup equality.
The returned version agrees with the original whole probability rows on a
Borel μ-conull subset of the usable domain. -/
theorem exists_vanUpperAssoc (F : PublishedFamily cap T) (hT : T = ginForm.semigroup) :
    ∃ (R : Kernel Conf UPath) (G : Set Conf), F.Version R G ∧ VanUpperAssoc R := by
  obtain ⟨R, G, h⟩ := F.exists_version
  exact ⟨R, G, h, h.vanUpperAssoc hT⟩

end PublishedFamily

end Ginibre.OsadaMatch
