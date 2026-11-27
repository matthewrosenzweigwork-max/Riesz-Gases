import Ginibre.OsadaMatch.LowerWindowsClosable

/-! The increasing-window lower form of Osada (2025), (2.7), and its relation to the upper form. -/

noncomputable section

namespace Ginibre.OsadaMatch

open Filter MeasureTheory Set Topology Metric
open Ginibre.ConfSpace Ginibre.Dyn Ginibre.Dyn.UnmarkedCore
open scoped ENNReal NNReal

open private eLpNorm_sq from Ginibre.Dyn.CutoffClose

private theorem windowPoints_mono : Monotone windowPoints := by
  intro R S h
  exact preimage_mono (ball_subset_ball (by exact_mod_cast (show (R : ℕ) ≤ (S : ℕ) from h)))

private theorem windowMeasure_mono : Monotone windowMeasure := fun _ _ h =>
  Measure.restrict_mono_set _ (windowPoints_mono h)

private def restrictLpOfLE {α : Type*} [MeasurableSpace α] {a b : Measure α} (h : a ≤ b) :
    Lp ℂ 2 b →L[ℝ] Lp ℂ 2 a :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rwa [one_smul])

private theorem restrictLpOfLE_ae {α : Type*} [MeasurableSpace α]
    {a b : Measure α} (h : a ≤ b) (g : Lp ℂ 2 b) :
    ⇑(restrictLpOfLE h g) =ᵐ[a] g :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ g

private theorem restrictLpOfLE_toLp {α : Type*} [MeasurableSpace α]
    {a b : Measure α} (h : a ≤ b) {g : α → ℂ} (ha : MemLp g 2 a) (hb : MemLp g 2 b) :
    restrictLpOfLE h (hb.toLp g) = ha.toLp g := by
  apply Lp.ext
  exact (restrictLpOfLE_ae h (hb.toLp g)).trans
    (((MemLp.coeFn_toLp hb).filter_mono (ae_mono h)).trans (MemLp.coeFn_toLp ha).symm)

private theorem norm_restrictLpOfLE_le {α : Type*} [MeasurableSpace α]
    {a b : Measure α} (h : a ≤ b) (g : Lp ℂ 2 b) : ‖restrictLpOfLE h g‖ ≤ ‖g‖ := by
  have hnorm : ‖restrictLpOfLE h‖ ≤ 1 := by
    simpa only [restrictLpOfLE, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) ENNReal.one_ne_top
        (show a ≤ (1 : ℝ≥0∞) • b by rwa [one_smul]))
  exact (ContinuousLinearMap.le_opNorm _ g).trans (by nlinarith [norm_nonneg g])

/-- Restrict a full gradient to the indicated open window. -/
def restrictWindow (R : ℕ+) : K →L[ℝ] K_R R :=
  restrictLpOfLE Measure.restrict_le_self

/-- Restrict a larger window gradient to a smaller window. -/
def restrictBetween {R S : ℕ+} (h : R ≤ S) : K_R S →L[ℝ] K_R R :=
  restrictLpOfLE (windowMeasure_mono h)

theorem restrictWindow_ae (R : ℕ+) (g : K) :
    ⇑(restrictWindow R g) =ᵐ[windowMeasure R] g :=
  restrictLpOfLE_ae _ g

theorem restrictBetween_ae {R S : ℕ+} (h : R ≤ S) (g : K_R S) :
    ⇑(restrictBetween h g) =ᵐ[windowMeasure R] g :=
  restrictLpOfLE_ae _ g

theorem norm_restrictWindow_le (R : ℕ+) (g : K) : ‖restrictWindow R g‖ ≤ ‖g‖ :=
  norm_restrictLpOfLE_le _ g

theorem norm_restrictBetween_le {R S : ℕ+} (h : R ≤ S) (g : K_R S) :
    ‖restrictBetween h g‖ ≤ ‖g‖ :=
  norm_restrictLpOfLE_le _ g

theorem restrictBetween_restrictWindow {R S : ℕ+} (h : R ≤ S) (g : K) :
    restrictBetween h (restrictWindow S g) = restrictWindow R g := by
  apply Lp.ext
  exact (restrictBetween_ae h _).trans
    (((restrictWindow_ae S _).filter_mono (ae_mono (windowMeasure_mono h))).trans
      (restrictWindow_ae R _).symm)

private theorem mem_rawLowerWindowGraph (R : ℕ+) {f : Conf → ℝ}
    (hf : f ∈ dotSmooth) (hv : MemLp f 2 mu) (hg : MemLp (dotGrad f) 2 (windowMeasure R)) :
    (hv.toLp f, hg.toLp (dotGrad f)) ∈ rawLowerWindowGraph R :=
  ⟨⟨f, hf, hv, hg⟩, rfl⟩

private theorem rawLowerWindowGraph_restrict {R S : ℕ+} (h : R ≤ S) :
    MapsTo (fun p : H × K_R S => (p.1, restrictBetween h p.2))
      (rawLowerWindowGraph S) (rawLowerWindowGraph R) := by
  rintro _ ⟨f, rfl⟩
  have hg : MemLp (dotGrad f.1) 2 (windowMeasure R) :=
    f.2.2.2.mono_measure (windowMeasure_mono h)
  change (dotWindowValue f, restrictBetween h (dotWindowGradient f)) ∈ rawLowerWindowGraph R
  have he : restrictBetween h (dotWindowGradient f) = hg.toLp (dotGrad f.1) :=
    restrictLpOfLE_toLp (windowMeasure_mono h) hg f.2.2.2
  rw [he]
  exact mem_rawLowerWindowGraph R f.2.1 f.2.2.1 hg

theorem lowerWindowGraph_restrict {R S : ℕ+} (h : R ≤ S) {u : H} {g : K_R S}
    (hg : (u, g) ∈ lowerWindowGraph S) : (u, restrictBetween h g) ∈ lowerWindowGraph R := by
  exact ((rawLowerWindowGraph_restrict h).closure
    (continuous_fst.prodMk ((restrictBetween h).continuous.comp continuous_snd))) hg

private def radius (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

private theorem radius_mono : Monotone radius :=
  fun _ _ h => Nat.succ_le_succ h

private theorem exists_mem_radius (p : Conf × ℂ) : ∃ n, p ∈ windowPoints (radius n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖p.2‖
  exact ⟨n, mem_ball_zero_iff.mpr (hn.trans_le (by change (n : ℝ) ≤ (↑(n + 1) : ℝ); exact_mod_cast Nat.le_succ n))⟩

private theorem iUnion_windowPoints : (⋃ n, windowPoints (radius n)) = Set.univ := by
  ext p
  simp [exists_mem_radius p]

private def windowIndex (p : Conf × ℂ) : ℕ := by
  classical
  exact Nat.find (exists_mem_radius p)

private theorem windowIndex_spec (p : Conf × ℂ) : p ∈ windowPoints (radius (windowIndex p)) := by
  classical
  exact Nat.find_spec (exists_mem_radius p)

private theorem measurable_windowIndex : Measurable windowIndex := by
  classical
  apply measurable_to_countable'
  intro n
  have he : windowIndex ⁻¹' {n} = windowPoints (radius n) ∩
      ⋂ j : ℕ, ⋂ (_ : j < n), (windowPoints (radius j))ᶜ := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
      windowIndex, Nat.find_eq_iff]
  rw [he]
  exact (measurableSet_windowPoints _).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_windowPoints _).compl)

private theorem window_norm_integral (R : ℕ+) (g : K_R R) :
    ‖g‖ₑ ^ (2 : ℕ) = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂windowMeasure R := by
  rw [Lp.enorm_def, eLpNorm_sq (Lp.aestronglyMeasurable g)]

theorem enorm_sq_eq_iSup_window (g : K) :
    ‖g‖ₑ ^ (2 : ℕ) = ⨆ (R : ℕ+), ‖restrictWindow R g‖ₑ ^ (2 : ℕ) := by
  have he (R : ℕ+) :
      ‖restrictWindow R g‖ₑ ^ (2 : ℕ) = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂windowMeasure R := by
    rw [window_norm_integral]
    exact lintegral_congr_ae ((restrictWindow_ae R g).mono fun p hp =>
      congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hp)
  rw [Lp.enorm_def, eLpNorm_sq (Lp.aestronglyMeasurable g)]
  simp_rw [he]
  let F : Conf × ℂ → ℝ≥0∞ := fun p => ‖g p‖ₑ ^ (2 : ℕ)
  have hex : (∫⁻ p, F p ∂particleMeasure mu) =
      ⨆ n, ∫⁻ p, F p ∂windowMeasure (radius n) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := particleMeasure mu), ← iUnion_windowPoints]
    exact setLIntegral_iUnion_of_directed F (windowPoints_mono.comp radius_mono).directed_le
  change (∫⁻ p, F p ∂particleMeasure mu) = ⨆ R, ∫⁻ p, F p ∂windowMeasure R
  apply le_antisymm
  · rw [hex]
    exact iSup_le fun n => le_iSup (fun R => ∫⁻ p, F p ∂windowMeasure R) (radius n)
  · exact iSup_le fun R => lintegral_mono' Measure.restrict_le_self le_rfl

private theorem glueWindowGradients (g : ∀ R : ℕ+, K_R R)
    (hcomp : ∀ {R S : ℕ+} (h : R ≤ S), restrictBetween h (g S) = g R)
    (hfin : (⨆ (R : ℕ+), ‖g R‖ₑ ^ (2 : ℕ)) < ⊤) :
    ∃ G : K, ∀ R, restrictWindow R G = g R := by
  let F : Conf × ℂ → ℂ := fun p => g (radius (windowIndex p)) p
  have hm : Measurable F :=
    (measurable_from_prod_countable_left (β := ℕ)
      (f := fun y : (Conf × ℂ) × ℕ => g (radius y.2) y.1)
      (fun n => (Lp.stronglyMeasurable (g (radius n))).measurable)).comp
        (measurable_id.prodMk measurable_windowIndex)
  have hpair (R S : ℕ+) : ∀ᵐ p ∂particleMeasure mu,
      p ∈ windowPoints R → p ∈ windowPoints S → g R p = g S p := by
    rcases le_total R S with hrs | hsr
    · have he := restrictBetween_ae hrs (g S)
      rw [hcomp hrs] at he
      exact ((ae_restrict_iff' (measurableSet_windowPoints R)).1 he).mono
        (fun _ h hp _ => h hp)
    · have he := restrictBetween_ae hsr (g R)
      rw [hcomp hsr] at he
      exact ((ae_restrict_iff' (measurableSet_windowPoints S)).1 he).mono
        (fun _ h _ hp => (h hp).symm)
  have he (R : ℕ+) : F =ᵐ[windowMeasure R] ⇑(g R) := by
    apply (ae_restrict_iff' (measurableSet_windowPoints R)).2
    filter_upwards [ae_all_iff.2 (fun n : ℕ => hpair (radius n) R)] with p hp hR
    exact hp (windowIndex p) (windowIndex_spec p) hR
  have hfinF : (∫⁻ p, ‖F p‖ₑ ^ (2 : ℕ) ∂particleMeasure mu) < ⊤ := by
    have hlim : (∫⁻ p, ‖F p‖ₑ ^ (2 : ℕ) ∂particleMeasure mu) =
        ⨆ n, ∫⁻ p, ‖F p‖ₑ ^ (2 : ℕ) ∂windowMeasure (radius n) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := particleMeasure mu), ← iUnion_windowPoints]
      exact setLIntegral_iUnion_of_directed _ (windowPoints_mono.comp radius_mono).directed_le
    rw [hlim]
    apply lt_of_le_of_lt (iSup_le fun n => ?_) hfin
    rw [lintegral_congr_ae ((he (radius n)).mono fun p hp =>
      congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hp), ← window_norm_integral]
    exact le_iSup (fun R => ‖g R‖ₑ ^ (2 : ℕ)) (radius n)
  have hLp : MemLp F 2 (particleMeasure mu) := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    rw [← eLpNorm_sq hm.aestronglyMeasurable, ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hfinF
    exact (lt_irrefl _ hfinF)
  refine ⟨hLp.toLp F, fun R => Lp.ext ?_⟩
  exact (restrictWindow_ae R _).trans
    (((MemLp.coeFn_toLp hLp).filter_mono (ae_mono Measure.restrict_le_self)).trans (he R))

/-- The lower graph is the intersection of the pulled-back closed window graphs. -/
def lowerGraph : Set (H × K) :=
  ⋂ R : ℕ+, (fun p : H × K => (p.1, restrictWindow R p.2)) ⁻¹' lowerWindowGraph R

theorem mem_lowerGraph_iff {u : H} {g : K} :
    (u, g) ∈ lowerGraph ↔ ∀ R, (u, restrictWindow R g) ∈ lowerWindowGraph R :=
  mem_iInter

theorem isClosed_lowerGraph : IsClosed lowerGraph :=
  isClosed_iInter fun R => (isClosed_lowerWindowGraph R).preimage
    (continuous_fst.prodMk ((restrictWindow R).continuous.comp continuous_snd))

theorem lowerGraph_singleValued {u : H} {g h : K}
    (hg : (u, g) ∈ lowerGraph) (hh : (u, h) ∈ lowerGraph) : g = h := by
  have hR (R : ℕ+) : restrictWindow R (g - h) = 0 := by
    rw [map_sub, lowerWindowGraph_singleValued (mem_lowerGraph_iff.1 hg R) (mem_lowerGraph_iff.1 hh R),
      sub_self]
  have h0 := enorm_sq_eq_iSup_window (g - h)
  simp only [hR, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ciSup_const,
    pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), enorm_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- A value is in the (2.7) domain exactly when it belongs to every lower window
domain and the window energies are bounded. The square norms below are twice
the energies, and use ENNReal solely to express finiteness of the supremum. -/
theorem exists_lowerGraph_iff (u : H) :
    (∃ G : K, (u, G) ∈ lowerGraph) ↔
      ∃ g : ∀ R : ℕ+, K_R R, (∀ R, (u, g R) ∈ lowerWindowGraph R) ∧
        (⨆ R, ‖g R‖ₑ ^ (2 : ℕ)) < ⊤ := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨fun R => restrictWindow R G, mem_lowerGraph_iff.1 hG, by
      rw [← enorm_sq_eq_iSup_window]
      exact ENNReal.pow_lt_top (enorm_lt_top)⟩
  · rintro ⟨g, hg, hfin⟩
    have hcomp {R S : ℕ+} (h : R ≤ S) : restrictBetween h (g S) = g R :=
      lowerWindowGraph_singleValued (lowerWindowGraph_restrict h (hg S)) (hg R)
    obtain ⟨G, hG⟩ := glueWindowGradients g hcomp hfin
    exact ⟨G, mem_lowerGraph_iff.2 fun R => hG R ▸ hg R⟩

/-- Norm-square limit in (2.7), with the source Brownian factor. -/
theorem lower_energy_eq_iSup (g : K) :
    (1 / 2 : ℝ≥0∞) * ‖g‖ₑ ^ (2 : ℕ) =
      ⨆ R : ℕ+, (1 / 2 : ℝ≥0∞) * ‖restrictWindow R g‖ₑ ^ (2 : ℕ) := by
  rw [enorm_sq_eq_iSup_window, ENNReal.mul_iSup]

private theorem rawFull_restrict {R : ℕ+} {p : H × K} (hp : p ∈ VanUpperForm.vanPreGraph) :
    (p.1, restrictWindow R p.2) ∈ rawLowerWindowGraph R := by
  rw [VanUpperForm.vanPreGraph_eq_coreGraph] at hp
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hp
  let fR : ↥(dotWindowCore R) :=
    ⟨f.1, vanLocalCore_subset_dotSmooth (VanUpperForm.vanLocalCore_eq_Csector.symm ▸ f.2.1),
      f.2.2.1, (f.2.2.2.restrict _).ae_eq
        ((dotGrad_ae_particleGrad f.1).filter_mono (ae_mono Measure.restrict_le_self)).symm⟩
  refine ⟨fR, Prod.ext rfl ?_⟩
  apply Lp.ext
  exact (MemLp.coeFn_toLp fR.2.2.2).trans
    (((dotGrad_ae_particleGrad f.1).filter_mono (ae_mono Measure.restrict_le_self)).trans
      (((MemLp.coeFn_toLp f.2.2.2).filter_mono (ae_mono Measure.restrict_le_self)).symm.trans
        (restrictWindow_ae R _).symm))

theorem upperGraph_subset_lowerGraph : upperGraph ⊆ lowerGraph := by
  rw [upperGraph_eq_closure_vanPreGraph]
  exact closure_minimal (fun p hp => mem_lowerGraph_iff.2 fun R =>
    subset_closure (rawFull_restrict (R := R) hp)) isClosed_lowerGraph

/-- The lower energy on graph vectors uses the glued gradient from (2.7). -/
def lowerEnergy (p q : lowerGraph) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ p.1.2 q.1.2

/-- The printed order in (2.12) is lower ≤ upper: the upper domain embeds into
the lower domain and both polarized energies agree on the upper domain. -/
theorem ginInf_van_lemma22 :
    (coreGraph mu).toLinearPMap.IsClosable ∧
    closure VanUpperForm.vanPreGraph = upperGraph ∧
    ((coreGraph mu).toLinearPMap.closure.graph : Set (H × K)) = upperGraph ∧
    upperGraph ⊆ lowerGraph ∧
    ∀ u v : UpperFormSpace,
      ∃ (p q : lowerGraph), p.1 = upperPair u ∧ q.1 = upperPair v ∧
        lowerEnergy p q = upperForm.energy u v := by
  refine ⟨UnmarkedClosableGin.ginInf_unmarked_closable.2.1, upperGraph_eq_closure_vanPreGraph.symm,
    ?_, upperGraph_subset_lowerGraph, fun u v => ?_⟩
  · rw [show (coreGraph mu).toLinearPMap.closure.graph = (coreGraph mu).topologicalClosure
      from UnmarkedClosableGin.ginInf_unmarked_closure_graph.2]
    rw [upperGraph_eq_closure_vanPreGraph, VanUpperForm.vanPreGraph_eq_coreGraph]
    rfl
  · have hu : upperPair u ∈ upperGraph := range_upperPair ▸ mem_range_self u
    have hv : upperPair v ∈ upperGraph := range_upperPair ▸ mem_range_self v
    exact ⟨⟨_, upperGraph_subset_lowerGraph hu⟩, ⟨_, upperGraph_subset_lowerGraph hv⟩, rfl, rfl,
      (upperForm_energy_eq u v).symm⟩


private theorem tendsto_window_norm_sq (g : K) :
    Tendsto (fun R : ℕ+ => ‖restrictWindow R g‖ ^ (2 : ℕ)) atTop (𝓝 (‖g‖ ^ (2 : ℕ))) := by
  have hmono : Monotone (fun R : ℕ+ => ‖restrictWindow R g‖ₑ ^ (2 : ℕ)) := by
    intro R S h
    have hnorm : ‖restrictWindow R g‖ ≤ ‖restrictWindow S g‖ := by
      rw [← restrictBetween_restrictWindow h g]
      exact norm_restrictBetween_le h _
    simp only [← ofReal_norm]
    gcongr
  have ht := tendsto_atTop_iSup hmono
  rw [← enorm_sq_eq_iSup_window] at ht
  simpa only [Function.comp_def, ENNReal.toReal_pow, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.tendsto_toReal (a := ‖g‖ₑ ^ (2 : ℕ)) (by finiteness)).comp ht

/-- In (2.7) the real polarized energies converge to the full pairing. -/
theorem tendsto_lowerWindow_pairing (g h : K) :
    Tendsto (fun R : ℕ+ =>
      (1 / 2 : ℝ) * inner ℝ (restrictWindow R g) (restrictWindow R h))
      atTop (𝓝 ((1 / 2 : ℝ) * inner ℝ g h)) := by
  have he (R : ℕ+) := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (restrictWindow R g) (restrictWindow R h)
  have ht := (((tendsto_window_norm_sq (g + h)).sub (tendsto_window_norm_sq g)).sub
    (tendsto_window_norm_sq h)).div_const 2
  have hf :
      Tendsto (fun R : ℕ+ => inner ℝ (restrictWindow R g) (restrictWindow R h)) atTop
        (𝓝 (inner ℝ g h)) := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    simpa only [he, map_add, pow_two] using ht
  exact hf.const_mul (1 / 2 : ℝ)

/-- The upper window domain embeds in the lower window domain with identical polarization. -/
theorem upperWindow_form_le {R : ℕ+} (p q : upperWindowGraph R) :
    ∃ (p' q' : lowerWindowGraph R), p'.1 = p.1 ∧ q'.1 = q.1 ∧
      (1 / 2 : ℝ) * inner ℝ p'.1.2 q'.1.2 = (1 / 2 : ℝ) * inner ℝ p.1.2 q.1.2 :=
  ⟨⟨_, upperWindowGraph_subset_lowerWindowGraph R p.2⟩,
    ⟨_, upperWindowGraph_subset_lowerWindowGraph R q.2⟩, rfl, rfl, rfl⟩

/-- Every lower window has dense value domain because it contains all full local-core values. -/
theorem denseRange_dotWindowValue (R : ℕ+) : DenseRange (@dotWindowValue R) := by
  refine UnmarkedDense.denseRange_value_mu.mono ?_
  rintro u ⟨f, rfl⟩
  have hp : graphMap mu f ∈ VanUpperForm.vanPreGraph := by
    rw [VanUpperForm.vanPreGraph_eq_coreGraph]
    exact LinearMap.mem_range_self _ f
  obtain ⟨w, hw⟩ := rawFull_restrict (R := R) hp
  exact ⟨w, congrArg Prod.fst hw⟩

/-- The lower full form has a dense value domain, through the original local finite-energy core. -/
theorem dense_lowerGraph_domain : Dense (Prod.fst '' lowerGraph) := by
  refine UnmarkedDense.denseRange_value_mu.mono ?_
  rintro u ⟨f, rfl⟩
  have hp : graphMap mu f ∈ VanUpperForm.vanPreGraph := by
    rw [VanUpperForm.vanPreGraph_eq_coreGraph]
    exact LinearMap.mem_range_self _ f
  exact ⟨graphMap mu f, upperGraph_subset_lowerGraph (upperGraph_eq_closure_vanPreGraph ▸
    subset_closure hp), rfl⟩

end Ginibre.OsadaMatch
