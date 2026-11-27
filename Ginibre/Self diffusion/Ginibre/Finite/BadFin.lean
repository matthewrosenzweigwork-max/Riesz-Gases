import Ginibre.Finite.Void
import Ginibre.Finite.Ratio
import Ginibre.Finite.FactExp
import Ginibre.Finite.GaudinGeneral
import Ginibre.Graph.BadComb

namespace Ginibre.Finite.BadFin

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

/-! ## F1: occupancy (abstract disks) -/

lemma integrableOn_Kfin_re (N : ℕ) (S : Set ℂ) :
    IntegrableOn (fun z : ℂ => (Kfin N z z).re) S := by
  have : Integrable (fun z : ℂ => ∑ j : Fin N, ‖phi j z‖ ^ 2) :=
    integrable_finsetSum _ fun (j : Fin N) _ => Void.integrable_normsq_phi (j : ℕ)
  simp_rw [Void.Kfin_diag_re_eq]
  exact this.integrableOn

/-- Lower bound for the void integral: if `κ ≤ K_N(z,z)` on `U` then `∫_U K_N ≥ κ · vol U`. -/
lemma setIntegral_Kfin_ge (N : ℕ) {U : Set ℂ} (hU : MeasurableSet U) (hfin : volume U < ⊤) {κ : ℝ}
    (hκ : ∀ z ∈ U, κ ≤ (Kfin N z z).re) :
    κ * (volume U).toReal ≤ ∫ z in U, (Kfin N z z).re := by
  have h1 : ∫ z in U, κ = κ * (volume U).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  rw [← h1]
  exact setIntegral_mono_on (integrableOn_const hfin.ne) (integrableOn_Kfin_re N U) hU hκ

/-- **Occupancy failure bound, abstract disks.**  For pairwise disjoint measurable sets `D i t`
(`i ∈ A`, `t < 3`) of area `a`, all contained in a region `R` where `K_N(z,z) ≥ κ`:
`μ_N{∀ i ∈ A, one of the three sets `D i t` contains no point} ≤ (3 e^{-κ a})^{|A|}`. -/
theorem occupancy_abstract {ι : Type*} [DecidableEq ι] (N : ℕ) (A : Finset ι)
    (D : ι → Fin 3 → Set ℂ) (hmeas : ∀ i t, MeasurableSet (D i t))
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ s t, Disjoint (D i s) (D j t))
    (a : ℝ) (ha : 0 ≤ a) (harea : ∀ i t, volume (D i t) = ENNReal.ofReal a)
    (R : Set ℂ) (hR : ∀ i ∈ A, ∀ t, D i t ⊆ R) (κ : ℝ)
    (hκ : ∀ z ∈ R, κ ≤ (Kfin N z z).re) :
    finLaw N {x | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ D i t} ≤
      ENNReal.ofReal ((3 * Real.exp (-(κ * a))) ^ A.card) := by
  classical
  set U : (↥A → Fin 3) → Set ℂ := fun τ => ⋃ i : ↥A, D i.1 (τ i) with hU
  have hsub : {x : Fin N → ℂ | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ D i t} ⊆
      ⋃ τ : ↥A → Fin 3, Void.voidSet N (U τ) := by
    intro x hx
    have h : ∀ i : ↥A, ∃ t, ∀ j, x j ∉ D i.1 t := fun i => hx i.1 i.2
    choose τ hτ using h
    refine Set.mem_iUnion.2 ⟨τ, ?_⟩
    simp only [Void.voidSet, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_compl_iff, hU,
      Set.mem_iUnion, not_exists]
    exact fun j i => hτ i j
  have hmeasU : ∀ τ, MeasurableSet (U τ) := fun τ => MeasurableSet.iUnion fun i => hmeas _ _
  have hvolU : ∀ τ, volume (U τ) = ENNReal.ofReal (a * A.card) := by
    intro τ
    have hd : Pairwise (Function.onFun Disjoint fun i : ↥A => D i.1 (τ i)) := by
      intro i j hij
      exact hdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) _ _
    rw [hU]
    simp only
    rw [measure_iUnion hd (fun i => hmeas _ _)]
    simp only [harea]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.ofReal_mul ha, ENNReal.ofReal_natCast, mul_comm]
  have hbound : ∀ τ, finLaw N (Void.voidSet N (U τ)) ≤
      ENNReal.ofReal (Real.exp (-(κ * a)) ^ A.card) := by
    intro τ
    refine (Void.finLaw_voidSet_le N (hmeasU τ)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hfin : volume (U τ) < ⊤ := by rw [hvolU]; exact ENNReal.ofReal_lt_top
    have hRU : ∀ z ∈ U τ, κ ≤ (Kfin N z z).re := by
      intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      exact hκ z (hR i.1 i.2 _ hi)
    have h1 := setIntegral_Kfin_ge N (hmeasU τ) hfin hRU
    rw [hvolU, ENNReal.toReal_ofReal (by positivity)] at h1
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith [h1]
  calc finLaw N {x | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ D i t}
      ≤ finLaw N (⋃ τ : ↥A → Fin 3, Void.voidSet N (U τ)) := measure_mono hsub
    _ ≤ ∑ τ : ↥A → Fin 3, finLaw N (Void.voidSet N (U τ)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ↥A → Fin 3, ENNReal.ofReal (Real.exp (-(κ * a)) ^ A.card) :=
        Finset.sum_le_sum fun τ _ => hbound τ
    _ = ENNReal.ofReal ((3 * Real.exp (-(κ * a))) ^ A.card) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow]
        push_cast; rfl

/-! ## Concrete geometry: sites `i ∈ ℤ²`, centres `a_i = L i`, disks `B(L(i + e_t), L/5)` -/

/-- Centre `a_i = L (i₁ + i₂ √-1)` of site `i`. -/
def siteC (L : ℝ) (i : ℤ × ℤ) : ℂ := ((L * i.1 : ℝ) : ℂ) + ((L * i.2 : ℝ) : ℂ) * Complex.I

/-- Centre of the `t`-th disk of site `i`: `L i`, `L (i + e₁)`, `L (i + e₂)`. -/
def diskC (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) : ℂ :=
  siteC L i + (if t = 1 then (L : ℂ) else 0) + (if t = 2 then (L : ℂ) * Complex.I else 0)

/-- The three occupancy disks `D_i, D_{i+e₁}, D_{i+e₂}` of radius `L/5`. -/
def disk (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) : Set ℂ := Metric.ball (diskC L i t) (L / 5)

lemma measurableSet_disk (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) : MeasurableSet (disk L i t) :=
  Metric.isOpen_ball.measurableSet

lemma volume_disk (L : ℝ) (hL : 0 < L) (i : ℤ × ℤ) (t : Fin 3) :
    volume (disk L i t) = ENNReal.ofReal (Real.pi * L ^ 2 / 25) := by
  unfold disk
  rw [Complex.volume_ball]
  have h1 : ENNReal.ofReal (L / 5) ^ 2 = ENNReal.ofReal ((L / 5) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity)]
  rw [h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_real_pi]
  ring

lemma diskC_re (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) :
    (diskC L i t).re = L * i.1 + (if t = 1 then L else 0) := by
  unfold diskC siteC
  split_ifs <;> simp

lemma diskC_im (L : ℝ) (i : ℤ × ℤ) (t : Fin 3) :
    (diskC L i t).im = L * i.2 + (if t = 2 then L else 0) := by
  unfold diskC siteC
  split_ifs <;> simp

/-- Disks of distinct sites at grid distance `≥ 26` in some coordinate are disjoint. -/
lemma disk_disjoint (L : ℝ) (hL : 0 < L) {i j : ℤ × ℤ}
    (h : 26 ≤ |i.1 - j.1| ∨ 26 ≤ |i.2 - j.2|) (s t : Fin 3) :
    Disjoint (disk L i s) (disk L j t) := by
  unfold disk
  apply Metric.ball_disjoint_ball
  have hre : |(diskC L i s).re - (diskC L j t).re| ≤ dist (diskC L i s) (diskC L j t) := by
    rw [Complex.dist_eq]; simpa using Complex.abs_re_le_norm (diskC L i s - diskC L j t)
  have him : |(diskC L i s).im - (diskC L j t).im| ≤ dist (diskC L i s) (diskC L j t) := by
    rw [Complex.dist_eq]; simpa using Complex.abs_im_le_norm (diskC L i s - diskC L j t)
  rcases h with h | h
  · have h' : (26 : ℝ) ≤ |((i.1 : ℤ) : ℝ) - (j.1 : ℝ)| := by exact_mod_cast h
    rw [diskC_re, diskC_re] at hre
    have e : L * ((i.1 : ℤ) : ℝ) + (if s = 1 then L else 0) - (L * ((j.1 : ℤ) : ℝ) + (if t = 1 then L else 0))
        = L * (((i.1 : ℤ) : ℝ) - (j.1 : ℝ)) + ((if s = 1 then L else 0) - (if t = 1 then L else 0)) := by ring
    rw [e] at hre
    have hb : |(if s = 1 then L else 0) - (if t = 1 then L else 0)| ≤ L := by
      split_ifs <;> simp [abs_of_pos hL, hL.le]
    have h2 : L * 26 ≤ |L * (((i.1 : ℤ) : ℝ) - (j.1 : ℝ))| := by
      rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left h' hL.le
    have h3 := abs_sub_abs_le_abs_sub (L * (((i.1 : ℤ) : ℝ) - (j.1 : ℝ)))
      (-((if s = 1 then L else 0) - (if t = 1 then L else 0)))
    rw [abs_neg, sub_neg_eq_add] at h3
    linarith
  · have h' : (26 : ℝ) ≤ |((i.2 : ℤ) : ℝ) - (j.2 : ℝ)| := by exact_mod_cast h
    rw [diskC_im, diskC_im] at him
    have e : L * ((i.2 : ℤ) : ℝ) + (if s = 2 then L else 0) - (L * ((j.2 : ℤ) : ℝ) + (if t = 2 then L else 0))
        = L * (((i.2 : ℤ) : ℝ) - (j.2 : ℝ)) + ((if s = 2 then L else 0) - (if t = 2 then L else 0)) := by ring
    rw [e] at him
    have hb : |(if s = 2 then L else 0) - (if t = 2 then L else 0)| ≤ L := by
      split_ifs <;> simp [abs_of_pos hL, hL.le]
    have h2 : L * 26 ≤ |L * (((i.2 : ℤ) : ℝ) - (j.2 : ℝ))| := by
      rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left h' hL.le
    have h3 := abs_sub_abs_le_abs_sub (L * (((i.2 : ℤ) : ℝ) - (j.2 : ℝ)))
      (-((if s = 2 then L else 0) - (if t = 2 then L else 0)))
    rw [abs_neg, sub_neg_eq_add] at h3
    linarith

/-- **Occupancy failure (F1), concrete disks.**  For a finite set `A` of sites with pairwise grid
distance `≥ 26` (so the `12L`-disks are disjoint), disks contained in a region `R` where
`K_N(z,z) ≥ κ`: `μ_N{every site of A has an empty occupancy disk} ≤ (3 e^{-κπL²/25})^{|A|}`. -/
theorem occupancy (N : ℕ) (L : ℝ) (hL : 0 < L) (A : Finset (ℤ × ℤ)) (hA : Ginibre.Graph.SepGrid A)
    (R : Set ℂ) (hR : ∀ i ∈ A, ∀ t, disk L i t ⊆ R) (κ : ℝ)
    (hκ : ∀ z ∈ R, κ ≤ (Kfin N z z).re) :
    finLaw N {x | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ disk L i t} ≤
      ENNReal.ofReal ((3 * Real.exp (-(κ * (Real.pi * L ^ 2 / 25)))) ^ A.card) :=
  occupancy_abstract N A (fun i t => disk L i t) (measurableSet_disk L)
    (fun i hi j hj hij s t => disk_disjoint L hL (hA i hi j hj hij) s t)
    (Real.pi * L ^ 2 / 25) (by positivity) (volume_disk L hL) R hR κ hκ

/-! ## F2: the weight -/

/-- Radial integral `∫_0^∞ r (1 + r/L)^{-3} dr = L²/2`. -/
lemma radial_wa (L : ℝ) (hL : 0 < L) :
    IntegrableOn (fun r : ℝ => r * ((1 + r / L) ^ 3)⁻¹) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r * ((1 + r / L) ^ 3)⁻¹ = L ^ 2 / 2 := by
  set F : ℝ → ℝ := fun r => -L ^ 2 * (1 + r / L)⁻¹ + (L ^ 2 / 2) * ((1 + r / L) ^ 2)⁻¹ with hF
  have hderiv0 : ∀ r : ℝ, 0 ≤ r → HasDerivAt F (r * ((1 + r / L) ^ 3)⁻¹) r := by
    intro r hr'
    have hne : (1 + r / L) ≠ 0 := by positivity
    have hu : HasDerivAt (fun r : ℝ => 1 + r / L) (1 / L) r := by
      simpa using (hasDerivAt_id r).div_const L |>.const_add 1
    have h1 : HasDerivAt (fun r : ℝ => (1 + r / L)⁻¹) (-(1 / L) / (1 + r / L) ^ 2) r := hu.inv hne
    have hp : HasDerivAt (fun r : ℝ => (1 + r / L) ^ 2) (2 * (1 + r / L) * (1 / L)) r := by
      have h0 := hu.mul hu
      convert h0 using 1
      · funext y; simp only [Pi.mul_apply]; ring
      · ring
    have h2 : HasDerivAt (fun r : ℝ => ((1 + r / L) ^ 2)⁻¹)
        (-(2 * (1 + r / L) * (1 / L)) / ((1 + r / L) ^ 2) ^ 2) r := hp.inv (pow_ne_zero 2 hne)
    have h3 := (h1.const_mul (-L ^ 2)).add (h2.const_mul (L ^ 2 / 2))
    convert h3 using 1
    field_simp
    ring
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (r * ((1 + r / L) ^ 3)⁻¹) r :=
    fun r hr => hderiv0 r (le_of_lt hr)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hderiv0 0 le_rfl).continuousAt.continuousWithinAt
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hu : Filter.Tendsto (fun r : ℝ => 1 + r / L) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.atTop_div_const hL Filter.tendsto_id)
    have h1 : Filter.Tendsto (fun r : ℝ => (1 + r / L)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hu
    have h2 : Filter.Tendsto (fun r : ℝ => ((1 + r / L) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num) |>.comp hu)
    have := (h1.const_mul (-L ^ 2)).add (h2.const_mul (L ^ 2 / 2))
    have h0 : (-L ^ 2 * 0 + L ^ 2 / 2 * 0 : ℝ) = 0 := by ring
    rw [h0] at this
    exact this
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * ((1 + r / L) ^ 3)⁻¹ := fun r hr => by
    have : (0 : ℝ) < r := hr
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp only [hF]
  field_simp
  ring

/-- A single planar weight has mass \(\pi L^2\). -/
lemma lintegral_wa (L : ℝ) (hL : 0 < L) (a : ℂ) :
    ∫⁻ z, ENNReal.ofReal (wa L a z) = ENNReal.ofReal (Real.pi * L ^ 2) := by
  have ht : (∫⁻ z, ENNReal.ofReal (wa L a z)) = ∫⁻ z, ENNReal.ofReal (wa L 0 z) := by
    simpa [wa, sub_eq_add_neg] using
      (lintegral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun z => ENNReal.ofReal (((1 + ‖z‖ / L) ^ 3)⁻¹)) (-a))
  rw [ht, ← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal (wa L 0 (Complex.polarCoord.symm p))) = _
  let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r * ((1 + r / L) ^ 3)⁻¹)
  have hf : Measurable f := by unfold f; fun_prop
  have he : ∀ p ∈ (Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal (wa L 0 (Complex.polarCoord.symm p)) = f p.1 := by
    intro p hp
    have hr : 0 ≤ p.1 := le_of_lt hp.1
    simp only [f, smul_eq_mul, wa, sub_zero, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
    rw [ENNReal.ofReal_mul hr]
  have he' : (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal (wa L 0 (Complex.polarCoord.symm p))) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, f p.1 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact he p hp
  rw [he', Measure.volume_eq_prod, ← Measure.prod_restrict]
  have eprod : (fun p : ℝ × ℝ => f p.1) = fun p => f p.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
    ext p
    simp
  rw [eprod, lintegral_prod_mul hf.aemeasurable measurable_const.aemeasurable, lintegral_const,
    one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  have hr : (∫⁻ r in Set.Ioi (0 : ℝ), f r) = ENNReal.ofReal (L ^ 2 / 2) := by
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (radial_wa L hL).1, (radial_wa L hL).2]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    positivity
  rw [hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma integrable_wa (L : ℝ) (hL : 0 < L) (a : ℂ) : Integrable (wa L a) := by
  refine ⟨(show Measurable (wa L a) by unfold wa; fun_prop).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (wa_pos L hL a _).le]
  rw [lintegral_wa L hL a]
  exact ENNReal.ofReal_lt_top

lemma integral_wa (L : ℝ) (hL : 0 < L) (a : ℂ) :
    ∫ z, wa L a z = Real.pi * L ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => (wa_pos L hL a z).le)
    (integrable_wa L hL a).aestronglyMeasurable, lintegral_wa L hL a,
    ENNReal.toReal_ofReal (by positivity)]

/-- Distinct lattice sites are separated by at least one mesh length. -/
lemma siteC_dist_ge (L : ℝ) (hL : 0 < L) {i j : ℤ × ℤ} (hij : i ≠ j) :
    L ≤ dist (siteC L i) (siteC L j) := by
  have hr : (siteC L i - siteC L j).re = L * ((i.1 : ℝ) - (j.1 : ℝ)) := by
    simp [siteC, Complex.sub_re]; ring
  have hm : (siteC L i - siteC L j).im = L * ((i.2 : ℝ) - (j.2 : ℝ)) := by
    simp [siteC, Complex.sub_im]; ring
  rw [Complex.dist_eq]
  by_cases h : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h' => hij (Prod.ext h h')
    have hI : (1 : ℤ) ≤ |i.2 - j.2| := by rw [abs_eq_max_neg]; omega
    have hR : (1 : ℝ) ≤ |(i.2 : ℝ) - (j.2 : ℝ)| := by exact_mod_cast hI
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hm, abs_mul, abs_of_pos hL]
    simpa using mul_le_mul_of_nonneg_left hR hL.le
  · have hI : (1 : ℤ) ≤ |i.1 - j.1| := by rw [abs_eq_max_neg]; omega
    have hR : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by exact_mod_cast hI
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hr, abs_mul, abs_of_pos hL]
    simpa using mul_le_mul_of_nonneg_left hR hL.le

/-- Packing disjoint radius-\(L/2\) balls gives a uniform bound on the weight sum. -/
lemma sum_wa_le (L : ℝ) (hL : 0 < L) (A : Finset (ℤ × ℤ)) (z : ℂ) :
    ∑ i ∈ A, wa L (siteC L i) z ≤ 17 := by
  let B : ℤ × ℤ → Set ℂ := fun i => Metric.ball (siteC L i) (L / 2)
  have hB : ∀ i, MeasurableSet (B i) := fun _ => Metric.isOpen_ball.measurableSet
  have hd : Set.Pairwise (↑A : Set (ℤ × ℤ)) (Function.onFun Disjoint B) := by
    intro i _ j _ hij
    apply Metric.ball_disjoint_ball
    convert siteC_dist_ge L hL hij using 1; ring
  let c : ℝ := Real.pi * L ^ 2 / 4
  have hc : 0 < c := by unfold c; positivity
  have hv : ∀ i, volume (B i) = ENNReal.ofReal c := by
    intro i
    unfold B c
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [NNReal.coe_real_pi]
    ring
  have hloc : ∀ i, (8 / 27 : ℝ) * wa L (siteC L i) z * c ≤ ∫ y in B i, wa L z y := by
    intro i
    have hi := (integrable_wa L hL z).integrableOn (s := B i)
    have hfin : volume (B i) < ⊤ := by rw [hv]; exact ENNReal.ofReal_lt_top
    have hmono := setIntegral_mono_on
      (integrableOn_const (C := (8 / 27 : ℝ) * wa L (siteC L i) z) hfin.ne) hi (hB i)
    have hpoint : ∀ y ∈ B i, (8 / 27 : ℝ) * wa L (siteC L i) z ≤ wa L z y := by
      intro y hy
      have hy' : ‖y - siteC L i‖ ≤ L / 2 := by
        exact le_of_lt (by simpa [B, Complex.dist_eq] using hy)
      have ht : ‖y - z‖ ≤ L / 2 + ‖z - siteC L i‖ := by
        calc ‖y - z‖ ≤ ‖y - siteC L i‖ + ‖siteC L i - z‖ := by
               simpa only [Complex.dist_eq] using dist_triangle y (siteC L i) z
          _ ≤ _ := by rw [norm_sub_rev (siteC L i)]; gcongr
      have hex : 1 + ‖y - z‖ / L ≤ (3 / 2 : ℝ) * (1 + ‖z - siteC L i‖ / L) := by
        have h := div_le_div_of_nonneg_right ht hL.le
        have hhalf : L / 2 / L = (1 / 2 : ℝ) := by field_simp
        rw [add_div, hhalf] at h
        nlinarith [div_nonneg (norm_nonneg (z - siteC L i)) hL.le]
      unfold wa
      have ha : 0 < (1 + ‖z - siteC L i‖ / L) ^ 3 := by positivity
      have hb : 0 < (1 + ‖y - z‖ / L) ^ 3 := by positivity
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖y - z‖ / L) hex 3
      rw [mul_pow] at hpow
      rw [← one_div ((1 + ‖y - z‖ / L) ^ 3), le_div_iff₀ hb]
      calc (8 / 27 : ℝ) * ((1 + ‖z - siteC L i‖ / L) ^ 3)⁻¹ * (1 + ‖y - z‖ / L) ^ 3
          ≤ (8 / 27 : ℝ) * ((1 + ‖z - siteC L i‖ / L) ^ 3)⁻¹ *
            ((3 / 2 : ℝ) ^ 3 * (1 + ‖z - siteC L i‖ / L) ^ 3) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 := by rw [mul_left_comm ((8 / 27 : ℝ) * _) ((3 / 2 : ℝ) ^ 3)]
                    field_simp; norm_num
    have he := hmono hpoint
    rw [setIntegral_const, smul_eq_mul] at he
    simpa [measureReal_def, hv i, ENNReal.toReal_ofReal hc.le, mul_comm c] using he
  have hsum :
      (8 / 27 : ℝ) * (∑ i ∈ A, wa L (siteC L i) z) * c ≤ Real.pi * L ^ 2 := by
    calc (8 / 27 : ℝ) * (∑ i ∈ A, wa L (siteC L i) z) * c =
      ∑ i ∈ A, (8 / 27 : ℝ) * wa L (siteC L i) z * c := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ i ∈ A, ∫ y in B i, wa L z y := Finset.sum_le_sum fun i _ => hloc i
    _ = ∫ y in ⋃ i ∈ A, B i, wa L z y :=
      (integral_biUnion_finset A (fun i _ => hB i) hd
        (fun _ _ => (integrable_wa L hL z).integrableOn)).symm
    _ ≤ ∫ y, wa L z y := setIntegral_le_integral (integrable_wa L hL z)
      (Filter.Eventually.of_forall fun y => (wa_pos L hL z y).le)
    _ = _ := integral_wa L hL z
  have he : Real.pi * L ^ 2 = 4 * c := by unfold c; ring
  rw [he] at hsum
  have h := le_of_mul_le_mul_right hsum hc
  linarith

/-- **Weight failure (F2).** The nonlocal weights need no separation of the sites. -/
theorem weight_failure (N : ℕ) (L : ℝ) (hL : 0 < L) (A : Finset (ℤ × ℤ)) (M : ℝ) :
    finLaw N {x | ∀ i ∈ A, M < ∑ j : Fin N, wa L (siteC L i) (x j)} ≤
      ENNReal.ofReal (Real.exp (Real.exp 17 * L ^ 2 - M) ^ A.card) := by
  let h : ℂ → ℝ := fun z => ∑ i ∈ A, wa L (siteC L i) z
  have hma : ∀ i : ℤ × ℤ, Measurable (wa L (siteC L i)) := by
    intro i
    unfold wa
    fun_prop
  have hm : Measurable h := Finset.measurable_sum _ fun i _ => hma i
  have hh : Integrable h := integrable_finsetSum _ fun i _ => integrable_wa L hL (siteC L i)
  have h0 : ∀ z, 0 ≤ h z := fun z => Finset.sum_nonneg fun i _ => (wa_pos L hL _ _).le
  have hE0 : ∀ z, 0 ≤ Real.exp (h z) - 1 := fun z => sub_nonneg.mpr (Real.one_le_exp (h0 z))
  have hE : ∀ z, Real.exp (h z) - 1 ≤ Real.exp 17 * h z := by
    intro z
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h z)) (Real.exp_pos (h z)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (sum_wa_le L hL A z)) (h0 z)
    nlinarith only [h1, h2]
  have hMajor : Integrable (fun z => Real.exp 17 * h z) := hh.const_mul _
  have hint : Integrable (fun z => Real.exp (h z) - 1) := by
    refine hMajor.mono' ((Real.measurable_exp.comp hm).sub_const 1).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hE0 z)]; exact hE z
  have hI : (∫⁻ z, expm1 h z) ≠ ⊤ := by
    have he := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at he
    simp_rw [Real.norm_of_nonneg (hE0 _)] at he
    exact he.ne
  have hInt : ∫ z, h z = (A.card : ℝ) * (Real.pi * L ^ 2) := by
    unfold h
    rw [integral_finsetSum _ (fun i _ => integrable_wa L hL (siteC L i))]
    simp_rw [integral_wa L hL]
    simp
  have hRate : Real.pi⁻¹ * (∫⁻ z, expm1 h z).toReal ≤ (Real.exp 17 * L ^ 2) * A.card := by
    rw [toReal_lintegral_expm1 h0 hint]
    calc Real.pi⁻¹ * (∫ z, (Real.exp (h z) - 1)) ≤ Real.pi⁻¹ * (∫ z, Real.exp 17 * h z) :=
      mul_le_mul_of_nonneg_left (integral_mono hint hMajor hE) (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by rw [integral_const_mul, hInt]; field_simp
  have hsub : {x : Fin N → ℂ | ∀ i ∈ A, M < ∑ j : Fin N, wa L (siteC L i) (x j)} ⊆
      {x | ∀ i ∈ A, M ≤ ∑ j : Fin N, wa L (siteC L i) (x j)} :=
    fun _ hx i hi => (hx i hi).le
  exact (measure_mono hsub).trans
    (count_product_bound (inv_nonneg.mpr Real.pi_pos.le) GaudinGeneral.hrho_pi
      A (fun i => wa L (siteC L i)) hma (fun i z => (wa_pos L hL _ _).le)
      hI M (Real.exp 17 * L ^ 2) hRate N)

/-! ## Finite HBad with an explicit F3 premise -/

/-- The occupancy, weight and separation failure events, in BadComb's order. -/
def failure (N : ℕ) (L M : ℝ) (F3 : ℤ × ℤ → Set (Fin N → ℂ))
    (t : Fin 3) (i : ℤ × ℤ) : Set (Fin N → ℂ) :=
  ![{x | ∃ s, ∀ j, x j ∉ disk L i s},
    {x | M < ∑ j : Fin N, wa L (siteC L i) (x j)}, F3 i] t

/-- Finite bad-site estimate on a placed square whose occupancy disks lie in R.
The lower intensity on R and the separated-site F3 estimate are explicit inputs. -/
theorem hbad_finite {n : ℕ} (ι : Ginibre.Graph.Box n → ℤ × ℤ) (hι : Function.Injective ι)
    (N : ℕ) (L M κ ε q : ℝ) (hL : 0 < L) (R : Set ℂ)
    (hplace : ∀ v t, disk L (ι v) t ⊆ R)
    (hκ : ∀ z ∈ R, κ ≤ (Kfin N z z).re)
    (F3 : ℤ × ℤ → Set (Fin N → ℂ))
    (hF3 : ∀ A : Finset (ℤ × ℤ), Ginibre.Graph.SepGrid A →
      (∀ i ∈ A, ∀ t, disk L i t ⊆ R) →
      finLaw N (⋂ i ∈ A, F3 i) ≤ ENNReal.ofReal (ε ^ A.card))
    (hO : 3 * Real.exp (-(κ * (Real.pi * L ^ 2 / 25))) ≤ ε)
    (hW : Real.exp (Real.exp 17 * L ^ 2 - M) ≤ ε)
    (hε : 0 ≤ ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcube : 3 * ε ^ ((1 : ℝ) / 3) ≤ q ^ 676) :
    Ginibre.Graph.HBad (finLaw N) (fun v => ⋃ t, failure N L M F3 t (ι v)) q := by
  classical
  let S : Set (ℤ × ℤ) := {i | ∀ t, disk L i t ⊆ R}
  let F : Fin 3 → ℤ × ℤ → Set (Fin N → ℂ) :=
    fun t i => if i ∈ S then failure N L M F3 t i else ∅
  have hF : ∀ t A, Ginibre.Graph.SepGrid A →
      finLaw N (⋂ i ∈ A, F t i) ≤ ENNReal.ofReal (ε ^ A.card) := by
    intro t A hA
    by_cases hAS : ∀ i ∈ A, i ∈ S
    · have he : (⋂ i ∈ A, F t i) = ⋂ i ∈ A, failure N L M F3 t i := by
        ext x
        simp only [Set.mem_iInter]
        constructor <;> intro h i hi <;> simpa only [F, ite_eq_left (hAS i hi)] using h i hi
      rw [he]
      fin_cases t
      · have h := occupancy N L hL A hA R hAS κ hκ
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hO _))
        convert h using 1
        congr 1
        ext x
        simp [failure]
      · have h := weight_failure N L hL A M
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hW _))
        convert h using 1
        congr 1
        ext x
        simp [failure]
      · simpa [failure] using hF3 A hA hAS
    · push Not at hAS
      obtain ⟨i, hi, hiS⟩ := hAS
      have he : (⋂ j ∈ A, F t j) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have := Set.mem_iInter₂.1 hx i hi
        simp only [F, ite_eq_right hiS, Set.mem_empty_iff_false] at this
      rw [he, measure_empty]
      exact zero_le
  have hH : Ginibre.Graph.CombHyp (finLaw N) (fun i => ⋃ t, F t i) F Ginibre.Graph.SepGrid ε :=
    ⟨fun _ => Set.Subset.rfl, Ginibre.Graph.sameRes_sepGrid, hF⟩
  have h := Ginibre.Graph.hbad_of_comb ι hι (finLaw N) (fun i => ⋃ t, F t i) F
    Ginibre.Graph.SepGrid ε q hH hε hq0 hq1 hcube
  have hs : ∀ v, ι v ∈ S := hplace
  simpa only [F, ite_eq_left (hs _)] using h

/-! ## Central intensity and the bulk occupancy specialization -/

lemma exp_tail_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x - (∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)) ≤
      (x / (n + 1 : ℕ)) * Real.exp x := by
  let f : ℕ → ℝ := fun j => x ^ j / (j.factorial : ℝ)
  have hf : HasSum f (Real.exp x) := by
    simpa [f, ← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hfn : Summable (fun j => f (j + n)) := (summable_nat_add_iff n).2 hf.summable
  have hfs : Summable (fun j => f (j + (n + 1))) := (summable_nat_add_iff (n + 1)).2 hf.summable
  have hprev : (∑' j, f (j + n)) ≤ Real.exp x := by
    have he := hf.summable.sum_add_tsum_nat_add n
    rw [hf.tsum_eq] at he
    have hn : 0 ≤ ∑ j ∈ Finset.range n, f j := Finset.sum_nonneg fun j _ => by unfold f; positivity
    linarith
  have htail : (∑' j, f (j + (n + 1))) ≤ (x / (n + 1 : ℕ)) * (∑' j, f (j + n)) := by
    rw [← tsum_mul_left]
    refine hfs.tsum_le_tsum (fun j => ?_) (hfn.mul_left _)
    have hden : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hden' : 0 < ((j + n + 1 : ℕ) : ℝ) := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((j + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ j + n + 1)
    rw [← Nat.add_assoc]
    calc f (j + n + 1) = (x / (j + n + 1 : ℕ)) * f (j + n) := by
          unfold f
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          have hfpos : (0 : ℝ) < ((j + n).factorial : ℝ) := by positivity
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx hden hle)
        (by unfold f; positivity)
  have he := hf.summable.sum_add_tsum_nat_add (n + 1)
  rw [hf.tsum_eq] at he
  change Real.exp x - (∑ j ∈ Finset.range (n + 1), f j) ≤ _
  conv_lhs => rw [← he, add_sub_cancel_left]
  calc (∑' j, f (j + (n + 1))) ≤ (x / (n + 1 : ℕ)) * (∑' j, f (j + n)) := htail
    _ ≤ (x / (n + 1 : ℕ)) * Real.exp x := mul_le_mul_of_nonneg_left hprev (by positivity)

/-- The bulk diagonal exceeds the required intensity \(\rho/2\). -/
theorem bulk_intensity (n : ℕ) (z : ℂ)
    (hz : z ∈ Metric.ball 0 (Real.sqrt (n + 1 : ℕ) / 2)) :
    (2 * Real.pi)⁻¹ ≤ (Kfin (n + 1) z z).re := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hb : ‖z‖ < Real.sqrt (n + 1 : ℕ) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hsq : ‖z‖ ^ 2 ≤ (n + 1 : ℕ) / (4 : ℝ) := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hb.le 2
    rw [div_pow, Real.sq_sqrt hn.le] at h
    norm_num at h ⊢
    exact h
  have hrate : ‖z‖ ^ 2 / (n + 1 : ℕ) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hn).2
    linarith only [hsq]
  have h := exp_tail_le n (‖z‖ ^ 2) (sq_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right hrate (Real.exp_pos _).le)
  have he := mul_le_mul_of_nonneg_left h' (Real.exp_pos (-‖z‖ ^ 2)).le
  have hcancel : Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hdiag : (1 / 2 : ℝ) ≤ Real.exp (-‖z‖ ^ 2) *
      (∑ j ∈ Finset.range (n + 1), (‖z‖ ^ 2) ^ j / (j.factorial : ℝ)) := by
    nlinarith only [he, hcancel]
  rw [Kfin_diag, Complex.ofReal_re, mul_assoc]
  convert mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr Real.pi_pos.le) using 1
  rw [mul_inv]
  ring

lemma disk_subset_site_ball (L : ℝ) (hL : 0 < L) (i : ℤ × ℤ) (t : Fin 3) :
    disk L i t ⊆ Metric.ball (siteC L i) (12 * L) := by
  have hc : dist (diskC L i t) (siteC L i) ≤ L := by
    fin_cases t <;>
      simp [diskC, Complex.norm_real, abs_of_pos hL, hL.le]
  intro z hz
  have h := Metric.mem_ball.1 hz
  apply Metric.mem_ball.2
  have hd := dist_triangle z (diskC L i t) (siteC L i)
  linarith

/-- F1 for disjoint radius-12L site balls in the finite bulk with intensity at least rho/2. -/
theorem occupancy_bulk (n : ℕ) (L : ℝ) (hL : 0 < L) (A : Finset (ℤ × ℤ))
    (hA : Set.Pairwise (↑A : Set (ℤ × ℤ))
      (Function.onFun Disjoint fun i => Metric.ball (siteC L i) (12 * L)))
    (hR : ∀ i ∈ A, ∀ t, disk L i t ⊆ Metric.ball 0 (Real.sqrt (n + 1 : ℕ) / 2)) :
    finLaw (n + 1) {x | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ disk L i t} ≤
      ENNReal.ofReal ((3 * Real.exp (-((2 * Real.pi)⁻¹ * (Real.pi * L ^ 2 / 25)))) ^ A.card) :=
  occupancy_abstract (n + 1) A (disk L) (measurableSet_disk L)
    (fun i hi j hj hij s t =>
      (hA hi hj hij).mono (disk_subset_site_ball L hL i s) (disk_subset_site_ball L hL j t))
    (Real.pi * L ^ 2 / 25) (by positivity) (volume_disk L hL) _ hR _ (bulk_intensity n)

end
end Ginibre.Finite.BadFin
