import Ginibre.Dyn.UnmarkedDiffusion

/-! The local core and upper form in Osada (2025), (1.22)–(1.28), (2.2)–(2.5)
and Lemma 2.2. All charts are on counting configurations, including multiplicities. -/

noncomputable section

namespace Ginibre.Dyn.VanUpperForm

open Set Filter MeasureTheory Metric Ginibre.ConfSpace Ginibre.Core GinibrePalm
open Ginibre.Dyn.UnmarkedCore
open scoped ContDiff ENNReal Topology

/-- The open integer-radius window of (1.22). -/
def ball (R : ℕ) : Set ℂ := Metric.ball 0 (R : ℝ)

/-- The outside configuration, retaining atoms on the boundary. -/
def exterior (R : ℕ) (ξ : Conf) : Conf :=
  CompactCaps.restrict ξ (ball R)ᶜ measurableSet_ball.compl

/-- The sector representative (1.23)–(1.27). The value at a tuple on the sector
is obtained by keeping the exterior and replacing the interior by that tuple.
For `m = 0`, (1.26) gives `f ξ` at the empty tuple in the zero-particle sector. -/
def vanChart (f : Conf → ℝ) (R m : ℕ) (ξ : Conf) (x : Fin m → ℂ) : ℝ :=
  if ξ.toMeasure (ball R) = (m : ℝ≥0∞) then chart f (exterior R ξ) x else 0

private theorem addExterior_eq {R m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    (h : ξ.toMeasure.restrict (ball R) = (ofTuple x).toMeasure) :
    Dict.addConf (exterior R ξ) (ofTuple x) = ξ := by
  apply Conf.ext
  rw [Dict.addConf_toMeasure, ← h]
  exact Measure.restrict_compl_add_restrict measurableSet_ball

private theorem count_eq_of_repr {R m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    (h : ξ.toMeasure.restrict (ball R) = (ofTuple x).toMeasure) :
    ξ.toMeasure (ball R) = (m : ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ, h, ofTuple_toMeasure, Ginibre.Finite.conf]
  simp [Measure.coe_finsetSum, Finset.sum_apply]

/-- Chart consistency in the original coordinates, including the empty interior. -/
theorem vanChart_eq_of_repr {f : Conf → ℝ} {R m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    (h : ξ.toMeasure.restrict (ball R) = (ofTuple x).toMeasure) :
    vanChart f R m ξ x = f ξ := by
  rw [vanChart, ite_eq_left (count_eq_of_repr h), chart, addExterior_eq h]

/-- The representation is symmetric, without any distinctness hypothesis. -/
theorem vanChart_relabel (f : Conf → ℝ) (R m : ℕ) (ξ : Conf) (x : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) :
    vanChart f R m ξ (x ∘ σ) = vanChart f R m ξ x := by
  classical
  unfold vanChart
  split
  · exact chart_relabel f (exterior R ξ) x σ
  · rfl

/-- On a sector, (1.25) depends only on the common exterior. -/
theorem vanChart_eq_of_exterior {f : Conf → ℝ} {R m : ℕ} {ξ η : Conf}
    (hξ : ξ.toMeasure (ball R) = (m : ℝ≥0∞))
    (hη : η.toMeasure (ball R) = (m : ℝ≥0∞))
    (h : ξ.toMeasure.restrict (ball R)ᶜ = η.toMeasure.restrict (ball R)ᶜ) :
    vanChart f R m ξ = vanChart f R m η := by
  have he : exterior R ξ = exterior R η := Conf.ext h
  funext x
  simp only [vanChart, ite_eq_left hξ, ite_eq_left hη, he]

/-- The Borel, local, smooth class `D◦` of (1.28). Locality is the actual
sigma-field pulled back along the counting-measure restriction. -/
def vanLocalCore : Set (Conf → ℝ) :=
  {f | Measurable f ∧
    (∃ R : ℕ, Measurable[MeasurableSpace.comap
      (fun ξ : Conf => CompactCaps.restrict ξ (ball R) measurableSet_ball) inferInstance] f) ∧
    ∀ (R m : ℕ) (ξ : Conf),
      ContDiffOn ℝ ∞ (vanChart f R m ξ) (Set.pi univ fun _ => ball R)}

private theorem tuple_restrict_ball {R m : ℕ} {x : Fin m → ℂ}
    (hx : ∀ j, x j ∈ ball R) :
    (ofTuple x).toMeasure.restrict (ball R) = (ofTuple x).toMeasure := by
  classical
  rw [ofTuple_toMeasure, Ginibre.Finite.conf, ← Measure.restrictₗ_apply, map_sum]
  simp only [Measure.restrictₗ_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [restrict_dirac, ite_eq_left (hx i)]

/-- Van's literal local smooth class is the full sector core. -/
theorem vanLocalCore_eq_Csector : vanLocalCore = Csector := by
  classical
  ext f
  constructor
  · rintro ⟨hm, ⟨R, hR⟩, hc⟩
    refine ⟨hm, ⟨(R : ℝ), (OsadaSource.measurable_comap_restrict_iff
      (K := ball R) measurableSet_ball).1 hR |>.2⟩, ?_⟩
    intro m
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨R, hR⟩ := exists_nat_gt (∑ i : Fin m, ‖x i‖)
    let B := Set.pi univ (fun _ : Fin m => ball R)
    have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)
    have hx : x ∈ B := fun i _ => by
      rw [ball, mem_ball, dist_zero_right]
      exact (Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)).trans_lt hR
    have hn := hB.mem_nhds hx
    apply ((hc R m (ofTuple x)).contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    have hext : (exterior R (ofTuple x)).toMeasure = 0 := by
      change (ofTuple x).toMeasure.restrict (ball R)ᶜ = 0
      rw [ofTuple_toMeasure, Ginibre.Finite.conf, ← Measure.restrictₗ_apply, map_sum]
      simp only [Measure.restrictₗ_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [restrict_dirac, ite_eq_right (show ¬ x i ∈ (ball R)ᶜ from not_not_intro (hx i (mem_univ i)))]
    have hadd : Dict.addConf (exterior R (ofTuple x)) (ofTuple y) = ofTuple y := by
      apply Conf.ext
      rw [Dict.addConf_toMeasure, hext, zero_add]
    rw [vanChart, ite_eq_left (count_eq_of_repr (tuple_restrict_ball fun i => hx i (mem_univ i))),
      chart, hadd]
  · intro hf
    refine ⟨hf.1, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hf.2.1
      obtain ⟨R, hR⟩ := exists_nat_gt r
      refine ⟨R, (OsadaSource.measurable_comap_restrict_iff
        (K := ball R) measurableSet_ball).2 ⟨hf.1, ?_⟩⟩
      intro ξ η he
      apply hr
      have hsub : Metric.ball (0 : ℂ) r ⊆ ball R := ball_subset_ball hR.le
      have he' := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 r)) he
      simpa only [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hsub] using he'
    · intro R m ξ
      by_cases hs : ξ.toMeasure (ball R) = (m : ℝ≥0∞)
      · have he : vanChart f R m ξ = chart (n := m) f (exterior R ξ) :=
          funext fun x => by rw [vanChart, ite_eq_left hs]
        exact he ▸ (contDiff_chart (n := m) hf (exterior R ξ)).contDiffOn
      · have he : vanChart f R m ξ = (fun _ => (0 : ℝ)) :=
          funext fun x => by rw [vanChart, ite_eq_right hs]
        exact he ▸ contDiffOn_const

/-- Van's interior slot derivative agrees with the physical one-occurrence derivative. -/
theorem vanChart_gradient {f : Conf → ℝ} (hf : f ∈ vanLocalCore)
    {R m : ℕ} {ξ : Conf} {x : Fin m → ℂ}
    (h : ξ.toMeasure.restrict (ball R) = (ofTuple x).toMeasure) (j : Fin m) :
    gradient (fun v : ℂ => vanChart f R m ξ (x + Pi.single j v)) 0 =
      particleGrad f (ξ, x j) := by
  have hG := hasGradientAt_chart_slot (vanLocalCore_eq_Csector ▸ hf) (exterior R ξ) x j
  simpa only [vanChart, ite_eq_left (count_eq_of_repr h), addExterior_eq h] using hG.gradient

/-- The finite-window energy density in (2.2)–(2.3), expressed by restriction. -/
def windowCarré (R : ℕ) (f g : Conf → ℝ) (ξ : Conf) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, inner ℝ (particleGrad f (ξ, z)) (particleGrad g (ξ, z))
    ∂(ξ.toMeasure.restrict (ball R))

/-- The window energy is exactly Van's sum over chart slots with factor one half. -/
theorem windowCarré_eq_slots {f g : Conf → ℝ} (hf : f ∈ vanLocalCore) (hg : g ∈ vanLocalCore)
    {R m : ℕ} {ξ : Conf} (x : Fin m → ℂ)
    (h : ξ.toMeasure.restrict (ball R) = (ofTuple x).toMeasure) :
    windowCarré R f g ξ =
      (1 / 2 : ℝ) * ∑ j, inner ℝ
        (gradient (fun v : ℂ => vanChart f R m ξ (x + Pi.single j v)) 0)
        (gradient (fun v : ℂ => vanChart g R m ξ (x + Pi.single j v)) 0) := by
  simp_rw [vanChart_gradient hf h, vanChart_gradient hg h]
  rw [windowCarré, h, ofTuple_toMeasure, Ginibre.Finite.conf, integral_finsetSum_measure]
  · simp only [integral_dirac]
  · intro i _
    exact integrable_dirac (by simp)

private theorem ofReal_windowCarré {f : Conf → ℝ} (hf : f ∈ unmarkedCore)
    (ξ : Conf) (R : ℕ) :
    ENNReal.ofReal (windowCarré R f f ξ) =
      ∫⁻ z in ball R, ENNReal.ofReal
        ((1 / 2 : ℝ) * inner ℝ (particleGrad f (ξ, z)) (particleGrad f (ξ, z))) ∂ξ.toMeasure := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_particlePair_at hf hf ξ).const_mul (1 / 2)).restrict
    (.of_forall fun _ => mul_nonneg (by norm_num) real_inner_self_nonneg)]
  simp only [windowCarré, integral_const_mul]

/-- The diagonal window energies are nondecreasing as in (2.4). -/
theorem monotone_windowCarré {f : Conf → ℝ} (hf : f ∈ vanLocalCore) (ξ : Conf) :
    Monotone (fun R => ENNReal.ofReal (windowCarré R f f ξ)) := by
  have hS : f ∈ unmarkedCore := by simpa only [vanLocalCore_eq_Csector] using hf
  intro R S h
  dsimp only
  rw [ofReal_windowCarré hS, ofReal_windowCarré hS]
  exact lintegral_mono_set (ball_subset_ball (Nat.cast_le.mpr h))

/-- The full diagonal carré (2.4) is the supremum of the window carres,
equivalently their increasing limit. -/
theorem iSup_windowCarré_eq {f : Conf → ℝ} (hf : f ∈ vanLocalCore) (ξ : Conf) :
    (⨆ R : ℕ, ENNReal.ofReal (windowCarré R f f ξ)) = ENNReal.ofReal (carré f f ξ) := by
  have hS : f ∈ unmarkedCore := by simpa only [vanLocalCore_eq_Csector] using hf
  simp_rw [ofReal_windowCarré hS]
  rw [← setLIntegral_iUnion_of_directed _
    (show Directed (· ⊆ ·) ball from
      (show Monotone ball from fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h)).directed_le)]
  have hU : (⋃ R : ℕ, ball R) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true, ball, mem_ball, dist_zero_right]
    exact exists_nat_gt ‖z‖
  rw [hU, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_particlePair_at hS hS ξ).const_mul (1 / 2))
    (.of_forall fun _ => mul_nonneg (by norm_num) real_inner_self_nonneg)]
  simp only [carré, integral_const_mul]

/-- The source finite-energy local core in Lemma 2.2. Finiteness is checked in
the extended nonnegative integral. -/
def vanEnergyCore : Set (Conf → ℝ) :=
  {f | f ∈ vanLocalCore ∧ MemLp f 2 mu ∧
    (∫⁻ ξ, ⨆ R : ℕ, ENNReal.ofReal (windowCarré R f f ξ) ∂mu) < ⊤}

/-- The filters in Lemma 2.2 give exactly the raw graph domain. -/
theorem vanEnergyCore_eq_D0 : vanEnergyCore = D0 mu := by
  ext f
  rw [mem_D0_iff_finite_energy]
  constructor
  · rintro ⟨hf, hp, he⟩
    have hS : f ∈ unmarkedCore := by simpa only [vanLocalCore_eq_Csector] using hf
    exact ⟨hS, hp, by simpa only [iSup_windowCarré_eq hf] using he⟩
  · rintro ⟨hf, hp, he⟩
    have hV : f ∈ vanLocalCore := by rwa [vanLocalCore_eq_Csector]
    exact ⟨hV, hp, by simpa only [iSup_windowCarré_eq hV]⟩

/-- The graph of the upper preform as a set of concrete (L^2) value and
particle-gradient classes, using the domain from Lemma 2.2. -/
def vanPreGraph : Set (Lp ℝ 2 mu × Lp ℂ 2 (particleMeasure mu)) :=
  {p | ∃ f : ↥vanEnergyCore,
    graphMap mu ⟨f.val, show f.val ∈ D0 mu by rw [← vanEnergyCore_eq_D0]; exact f.property⟩ = p}

theorem vanPreGraph_eq_coreGraph : vanPreGraph = (coreGraph mu : Set _) := by
  ext p
  change (∃ f : ↥vanEnergyCore, graphMap mu ⟨f.val, show f.val ∈ D0 mu by rw [← vanEnergyCore_eq_D0]; exact f.property⟩ = p)
    ↔ p ∈ LinearMap.range (graphMap mu)
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨f, h⟩ => ⟨⟨f.val, show f.val ∈ D0 mu by rw [← vanEnergyCore_eq_D0]; exact f.property⟩, h⟩,
    fun ⟨f, h⟩ => ⟨⟨f.val, show f.val ∈ vanEnergyCore by rw [vanEnergyCore_eq_D0]; exact f.property⟩, h⟩⟩

/-- The closure of the graph of the finite-energy local core `D◦^μ` in [Van]
Lemma 2.2 is the pinned gradient graph. Its identification with the upper form
in [Van] (2.11) is the cited [Van] Lemma 2.2 under (A1)–(A3). -/
theorem vanUpper_graph_eq :
    closure vanPreGraph = (UnmarkedForm.T.graph : Set _) := by
  rw [vanPreGraph_eq_coreGraph, UnmarkedDiffusion.ginInf_unmarked_graph_closure]
  rfl

/-- The pinned closed form extends the source's one-half particle pairing on
the finite-energy core. -/
theorem vanUpper_energy_on_core (f g : D0Subtype mu) :
    GinForm.ginForm.energy (UnmarkedForm.coreEmbed f) (UnmarkedForm.coreEmbed g) =
      ∫ ξ, carré f.val g.val ξ ∂mu :=
  (UnmarkedForm.E_coreEmbed f g).trans (E0_eq_integral_carré f g)

end Ginibre.Dyn.VanUpperForm
