import Ginibre.Dyn.QGDischarge
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.GroupTheory.Perm.DomMulAct

/-! The unlabelled pair-weighted Poisson reference on the bounded window. -/

namespace Ginibre.Dyn.VanQG

open MeasureTheory Set Metric Filter ProbabilityTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Dyn.SectorLift
open Ginibre.Dyn.QGAssemble Ginibre.Finite
open scoped ENNReal

noncomputable section

def E (R : ℕ+) (ξ : Conf) : Conf :=
  exterior (qgBall R) isOpen_ball.measurableSet ξ

def I (R : ℕ+) (ξ : Conf) : Conf :=
  CompactCaps.restrict ξ (qgBall R) isOpen_ball.measurableSet

def M (R : ℕ+) (P : Measure Conf) : Measure (Conf × Conf) :=
  P.map (fun ξ => (E R ξ, I R ξ))

theorem measurable_E (R : ℕ+) : Measurable (E R) :=
  measurable_exterior isOpen_ball.measurableSet

theorem measurable_I (R : ℕ+) : Measurable (I R) := by
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  change Measurable fun ξ : Conf => ξ.toMeasure.restrict (qgBall R) S
  simp only [Measure.restrict_apply hS]
  exact measurable_count (hS.inter isOpen_ball.measurableSet)

def volLabels (R : ℕ+) (m : ℕ) : Measure (Fin m → ℂ) :=
  volume.restrict (windowLabels (qgBall R) m)

def q (R : ℕ+) (m : ℕ) : ℝ :=
  Real.exp (-((volume : Measure ℂ) (qgBall R)).toReal) / (m.factorial : ℝ)

theorem q_pos (R : ℕ+) (m : ℕ) : 0 < q R m :=
  div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos m))

def pairWindowReference (R : ℕ+) (m : ℕ) : Measure (Fin m → ℂ) :=
  (volLabels R m).withDensity fun x => ENNReal.ofReal (vdm2 x)

def vanReference (R : ℕ+) (m : ℕ) : Measure Conf :=
  ENNReal.ofReal (q R m) • (pairWindowReference R m).map ofTuple

/-- Unit-rate Poisson on the bounded window, in ordered sector coordinates. -/
def windowPoisson (R : ℕ+) : Measure Conf :=
  Measure.sum fun m : ℕ => ENNReal.ofReal (q R m) • (volLabels R m).map ofTuple

def pairBoltzmann (R : ℕ+) (m : ℕ) (ξ : Conf) : ℝ≥0∞ :=
  (m.factorial : ℝ≥0∞)⁻¹ * ∑' ι : Fin m ↪ Occ ξ,
    (windowSet (qgBall R) m).indicator (fun p => ENNReal.ofReal (vdm2 p.1))
      (tuple ξ ι, erase ξ ι)

private theorem measurable_pairDensity (m : ℕ) :
    Measurable fun x : Fin m → ℂ => ENNReal.ofReal (vdm2 x) :=
  (continuous_vdm2 m).measurable.ennreal_ofReal

theorem measurable_pairBoltzmann (R : ℕ+) (m : ℕ) : Measurable (pairBoltzmann R m) :=
  measurable_const.mul (measurable_occSum m (((measurable_pairDensity m).comp measurable_fst).indicator
    (measurableSet_windowSet isOpen_ball.measurableSet m)))

private theorem ofTuple_count_eq {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {x : Fin m → ℂ} (hx : ∀ j, x j ∈ B) :
    (ofTuple x).toMeasure B = m := by
  classical
  rw [ofTuple_toMeasure, conf_apply_eq_card x hB]
  simp [hx]

private theorem vdm2_permAct_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → ℂ) :
    vdm2 (permAct σ x) = vdm2 x := by
  have h := wt_permAct σ x
  unfold wt at h
  have he : ∑ j, ‖permAct σ x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 :=
    Equiv.sum_comp σ (fun j => ‖x j‖ ^ 2)
  rw [he] at h
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h

theorem pairBoltzmann_ofTuple (R : ℕ+) (m : ℕ) {x : Fin m → ℂ}
    (hx : x ∈ windowLabels (qgBall R) m) :
    pairBoltzmann R m (ofTuple x) = ENNReal.ofReal (vdm2 x) := by
  classical
  have hB : MeasurableSet (qgBall R) := isOpen_ball.measurableSet
  have hc := ofTuple_count_eq hB hx
  let S := windowSet (qgBall R) m
  have hterm (ι : Fin m ↪ Occ (ofTuple x)) :
      S.indicator (fun p => ENNReal.ofReal (vdm2 p.1))
        (tuple (ofTuple x) ι, erase (ofTuple x) ι) =
      S.indicator 1 (tuple (ofTuple x) ι, erase (ofTuple x) ι) *
        ENNReal.ofReal (vdm2 x) := by
    by_cases h : (tuple (ofTuple x) ι, erase (ofTuple x) ι) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      let f : Fin m ↪ Fin m := ι.trans (GinibreLimit.RTrans.occEquiv x).symm.toEmbedding
      let σ := Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩
      have he : tuple (ofTuple x) ι = permAct σ x := by
        funext j
        change (ι j).1 = x ((GinibreLimit.RTrans.occEquiv x).symm (ι j))
        calc
          (ι j).1 = (GinibreLimit.RTrans.occEquiv x
              ((GinibreLimit.RTrans.occEquiv x).symm (ι j))).1 :=
            congrArg (fun o : Occ (ofTuple x) => o.1)
              ((GinibreLimit.RTrans.occEquiv x).apply_symm_apply (ι j)).symm
          _ = _ := GinibreLimit.RTrans.occEquiv_fst x _
      rw [he, vdm2_permAct_eq]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  change _ * (∑' ι : Fin m ↪ Occ (ofTuple x),
    S.indicator (fun p => ENNReal.ofReal (vdm2 p.1)) (tuple (ofTuple x) ι, erase (ofTuple x) ι)) = _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, tsum_windowSet_indicator _ hB hc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast m.factorial_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

private theorem ae_volLabels (R : ℕ+) (m : ℕ) :
    ∀ᵐ x ∂volLabels R m, x ∈ windowLabels (qgBall R) m :=
  ae_restrict_mem (measurableSet_windowLabels isOpen_ball.measurableSet m)

private theorem ae_sector_map_volLabels (R : ℕ+) (m : ℕ) :
    ∀ᵐ ξ ∂(volLabels R m).map ofTuple, ξ ∈ sectorSet (qgBall R) m := by
  rw [ae_map_iff (p := fun ξ => ξ ∈ sectorSet (qgBall R) m) (measurable_ofTuple m).aemeasurable
    (measurableSet_sectorSet isOpen_ball.measurableSet m)]
  exact (ae_volLabels R m).mono fun _ hx => ofTuple_count_eq isOpen_ball.measurableSet hx

theorem windowPoisson_sector (R : ℕ+) (m : ℕ) :
    (windowPoisson R).restrict (sectorSet (qgBall R) m) =
      ENNReal.ofReal (q R m) • (volLabels R m).map (ofTuple (N := m)) := by
  classical
  rw [windowPoisson, Measure.restrict_sum_of_countable]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single m]
  · rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem (ae_sector_map_volLabels R m)]
  · intro j h
    have hnull : ((volLabels R j).map ofTuple) (sectorSet (qgBall R) m) = 0 := by
      rw [← compl_compl (sectorSet (qgBall R) m), ← mem_ae_iff]
      filter_upwards [ae_sector_map_volLabels R j] with ξ hξ
      intro hm
      apply h
      change ξ.toMeasure (qgBall R) = (j : ℝ≥0∞) at hξ
      change ξ.toMeasure (qgBall R) = (m : ℝ≥0∞) at hm
      exact_mod_cast hξ.symm.trans hm
    rw [Measure.restrict_smul, Measure.restrict_eq_zero.mpr hnull, smul_zero]; rfl

theorem vanReference_eq_weighted_poisson (R : ℕ+) (m : ℕ) :
    vanReference R m =
      ((windowPoisson R).restrict (sectorSet (qgBall R) m)).withDensity (pairBoltzmann R m) := by
  rw [windowPoisson_sector, MeasureTheory.withDensity_smul_measure, vanReference]
  congr 1
  ext S hS
  unfold pairWindowReference
  rw [Measure.map_apply (measurable_ofTuple m) hS, withDensity_apply _ (measurable_ofTuple m hS),
    withDensity_apply _ hS, Measure.restrict_map (measurable_ofTuple m) hS,
    lintegral_map (measurable_pairBoltzmann R m) (measurable_ofTuple m)]
  apply lintegral_congr_ae
  filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le (ae_volLabels R m)] with x hx
  exact (pairBoltzmann_ofTuple R m hx).symm

theorem windowReference_gaussian_bounds (R : ℕ+) (m : ℕ) :
    ENNReal.ofReal (Real.exp (-(m : ℝ) * radiusReal R ^ 2)) • pairWindowReference R m ≤
      windowReference (qgBall R) m ∧
    windowReference (qgBall R) m ≤ pairWindowReference R m := by
  change _ • (volLabels R m).withDensity _ ≤ (volLabels R m).withDensity _ ∧
    (volLabels R m).withDensity _ ≤ (volLabels R m).withDensity _
  have hR : 0 < radiusReal R := by exact_mod_cast R.pos
  have hG (x : Fin m → ℂ) (hx : x ∈ windowLabels (qgBall R) m) :
      Real.exp (-(m : ℝ) * radiusReal R ^ 2) * vdm2 x ≤ wt x ∧ wt x ≤ vdm2 x := by
    have hs : ∑ j, ‖x j‖ ^ 2 ≤ (m : ℝ) * radiusReal R ^ 2 := by
      calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _ : Fin m, radiusReal R ^ 2 := by
            refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            have hxi : x i ∈ ball (0 : ℂ) (radiusReal R) := hx i
            exact (by simpa only [mem_ball, dist_zero_right] using hxi : ‖x i‖ < radiusReal R).le
        _ = _ := by simp
    unfold wt
    exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (vdm2_nonneg _),
      mul_le_of_le_one_left (vdm2_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)))⟩
  constructor
  · rw [← withDensity_smul _ (measurable_pairDensity m)]
    apply withDensity_mono
    filter_upwards [ae_volLabels R m] with x hx
    change ENNReal.ofReal (Real.exp (-(m : ℝ) * radiusReal R ^ 2)) * ENNReal.ofReal (vdm2 x) ≤
      ENNReal.ofReal (wt x)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hG x hx).1
  · apply withDensity_mono
    filter_upwards [ae_volLabels R m] with x hx
    exact ENNReal.ofReal_le_ofReal (hG x hx).2

/-! ## Independent window counts -/

private abbrev Slots {ι : Type*} (r : ι → ℕ) := Σ i : ι, Fin (r i)

private def slotFiber {ι : Type*} (r : ι → ℕ) (i : ι) :
    {p : Slots r // p.1 = i} ≃ Fin (r i) where
  toFun p := p.2 ▸ p.1.2
  invFun j := ⟨⟨i, j⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, h⟩, rfl⟩; rfl
  right_inv _ := rfl

private def countEvent {ι : Type*} (A : ι → Set ℂ) (r : ι → ℕ) : Set Conf :=
  {ξ | ∀ i, ξ.toMeasure (A i) = (r i : ℝ≥0∞)}

private theorem measurable_countEvent {ι : Type*} [Fintype ι] {A : ι → Set ℂ}
    (hA : ∀ i, MeasurableSet (A i)) (r : ι → ℕ) : MeasurableSet (countEvent A r) := by
  have he : countEvent A r = ⋂ i, {ξ : Conf | ξ.toMeasure (A i) = (r i : ℝ≥0∞)} := by
    ext ξ; simp [countEvent]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurable_count (hA i)) (measurableSet_singleton _)

private theorem count_ofTuple_eq_card {j : ℕ} {A : Set ℂ} (hA : MeasurableSet A)
    (x : Fin j → ℂ) :
    (ofTuple x).toMeasure A = (Nat.card {i : Fin j // x i ∈ A} : ℝ≥0∞) := by
  classical
  rw [ofTuple_toMeasure, conf_apply_eq_card x hA, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem iUnion_cells_eq {ι : Type*} {A : ι → Set ℂ} {B : Set ℂ}
    (hIn : ∀ i, A i ⊆ B) (hCov : B ⊆ ⋃ i, A i) : (⋃ i, A i) = B :=
  (iUnion_subset hIn).antisymm hCov

private theorem countEvent_total {ι : Type*} [Fintype ι] {A : ι → Set ℂ} {B : Set ℂ}
    (hA : ∀ i, MeasurableSet (A i)) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = B) {ξ : Conf} {r : ι → ℕ} (hξ : ξ ∈ countEvent A r) :
    ξ.toMeasure B = ((∑ i, r i : ℕ) : ℝ≥0∞) := by
  rw [← hCover, measure_iUnion hDis hA, tsum_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hξ i

private def labelBox {ι : Type*} {r : ι → ℕ} {j : ℕ}
    (A : ι → Set ℂ) (e : Slots r ≃ Fin j) : Set (Fin j → ℂ) :=
  Set.univ.pi fun t => A (e.symm t).1

private theorem mem_labelBox_iff {ι : Type*} {r : ι → ℕ} {j : ℕ}
    {A : ι → Set ℂ} {e : Slots r ≃ Fin j} {x : Fin j → ℂ} :
    x ∈ labelBox A e ↔ ∀ p : Slots r, x (e p) ∈ A p.1 := by
  simp only [labelBox, mem_univ_pi]
  constructor
  · intro h p
    simpa using h (e p)
  · intro h t
    simpa using h (e.symm t)

private theorem labelBox_countEvent {ι : Type*} [Fintype ι] {r : ι → ℕ} {j : ℕ}
    {A : ι → Set ℂ} (hA : ∀ i, MeasurableSet (A i))
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {e : Slots r ≃ Fin j} {x : Fin j → ℂ} (hx : x ∈ labelBox A e) :
    ofTuple x ∈ countEvent A r := by
  intro i
  have h (p : Slots r) : p.1 = i ↔ x (e p) ∈ A i := by
    have hm := mem_labelBox_iff.mp hx p
    refine ⟨fun he => he ▸ hm, fun hi => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hDis hne) hm hi
  rw [count_ofTuple_eq_card (hA i) x]
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞))
    ((Nat.card_congr (Equiv.subtypeEquiv e h).symm).trans
      ((Nat.card_congr (slotFiber r i)).trans (by simp)))

private theorem labelBox_count {ι : Type*} [Fintype ι] {r : ι → ℕ} {j : ℕ}
    {A : ι → Set ℂ} {B : Set ℂ} (hA : ∀ i, MeasurableSet (A i))
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (hCov : B ⊆ ⋃ i, A i)
    {x : Fin j → ℂ} (hx : ∀ t, x t ∈ B) (hc : ofTuple x ∈ countEvent A r) :
    Nat.card {e : Slots r ≃ Fin j // x ∈ labelBox A e} = ∏ i, (r i).factorial := by
  classical
  have hex (t : Fin j) : ∃ i, x t ∈ A i := mem_iUnion.mp (hCov (hx t))
  choose color hcolor using hex
  have hcolor_iff (t : Fin j) (i : ι) : color t = i ↔ x t ∈ A i := by
    refine ⟨fun h => h ▸ hcolor t, fun h => ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (hDis hn) (hcolor t) h
  have hcard (i : ι) : Nat.card {t : Fin j // color t = i} = r i := by
    have eq := count_ofTuple_eq_card (hA i) x
    rw [hc i] at eq
    exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun t => hcolor_iff t i))).trans
      (by exact_mod_cast eq.symm)
  let f : Slots r → ι := Sigma.fst
  let e₀ : Slots r ≃ Fin j := Equiv.ofFiberEquiv (f := f) (g := color) fun i =>
    (slotFiber r i).trans (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard i]))
  have he₀ (p : Slots r) : color (e₀ p) = f p := Equiv.ofFiberEquiv_map _ _
  have hEquiv : {e : Slots r ≃ Fin j // x ∈ labelBox A e} ≃
      {σ : Equiv.Perm (Slots r) // f ∘ σ = f} :=
    Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl (Slots r)) e₀.symm) (by
      intro e
      rw [mem_labelBox_iff]
      constructor
      · intro he
        funext p
        change f (e₀.symm (e p)) = f p
        rw [← he₀, Equiv.apply_symm_apply]
        exact (hcolor_iff _ _).mpr (he p)
      · intro h p
        apply (hcolor_iff _ _).mp
        have hp := congrFun h p
        change f (e₀.symm (e p)) = f p at hp
        rwa [← he₀, Equiv.apply_symm_apply] at hp)
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card f]
  refine Finset.prod_congr rfl fun i _ => congrArg Nat.factorial ?_
  simpa [f] using Fintype.card_congr (slotFiber r i)

private theorem labelBox_volume {ι : Type*} [Fintype ι] {r : ι → ℕ} {j : ℕ}
    (A : ι → Set ℂ) (e : Slots r ≃ Fin j) :
    (volume : Measure (Fin j → ℂ)) (labelBox A e) =
      ∏ i, ((volume : Measure ℂ) (A i)) ^ r i := by
  rw [labelBox, volume_pi_pi]
  calc
    (∏ t : Fin j, (volume : Measure ℂ) (A (e.symm t).1)) =
        ∏ p : Slots r, (volume : Measure ℂ) (A p.1) :=
      Equiv.prod_comp e.symm (fun p : Slots r => (volume : Measure ℂ) (A p.1))
    _ = _ := by rw [Fintype.prod_sigma]; simp


private theorem tuple_partition_volume {ι : Type*} [Fintype ι]
    (R : ℕ+) {A : ι → Set ℂ} (hA : ∀ i, MeasurableSet (A i))
    (hIn : ∀ i, A i ⊆ qgBall R) (hCov : qgBall R ⊆ ⋃ i, A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (r : ι → ℕ) :
    ((∑ i, r i).factorial : ℝ≥0∞) * (∏ i, ((volume : Measure ℂ) (A i)) ^ r i) =
      (∏ i, ((r i).factorial : ℝ≥0∞)) *
        ((volLabels R (∑ i, r i)).map ofTuple) (countEvent A r) := by
  classical
  let n := ∑ i, r i
  let T := Slots r ≃ Fin n
  let V := volLabels R n
  let H := (ofTuple (N := n)) ⁻¹' countEvent A r
  let b := ∏ i, ((volume : Measure ℂ) (A i)) ^ r i
  let f := ∏ i, ((r i).factorial : ℝ≥0∞)
  have hH : MeasurableSet H := measurable_ofTuple n (measurable_countEvent hA r)
  have hbox (e : T) : MeasurableSet (labelBox A e) :=
    MeasurableSet.univ_pi fun _ => hA _
  have hsub (e : T) : labelBox A e ⊆ windowLabels (qgBall R) n := by
    intro x hx t
    exact hIn _ (mem_univ_pi.mp hx t)
  have hV (e : T) : V (labelBox A e) = b := by
    unfold V volLabels
    rw [Measure.restrict_apply (hbox e), inter_eq_left.mpr (hsub e)]
    exact labelBox_volume A e
  have hsum :
      (∫⁻ x, ∑ e : T, (labelBox A e).indicator (1 : (Fin n → ℂ) → ℝ≥0∞) x ∂V) =
        (n.factorial : ℝ≥0∞) * b := by
    rw [lintegral_finsetSum _ (fun e _ => measurable_one.indicator (hbox e))]
    simp_rw [lintegral_indicator_one (hbox _), hV]
    have ec : Fintype.card (Slots r) = n := by simp [n, Fintype.card_sigma]
    have hT : Fintype.card T = n.factorial := by
      change Fintype.card (Slots r ≃ Fin n) = n.factorial
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (ec.trans (Fintype.card_fin n).symm)), ec]
    simp [hT, nsmul_eq_mul]
  have hpoint : ∀ᵐ x ∂V, (∑ e : T, (labelBox A e).indicator (1 : (Fin n → ℂ) → ℝ≥0∞) x) =
      H.indicator (fun _ => f) x := by
    filter_upwards [ae_volLabels R n] with x hx
    by_cases hc : ofTuple x ∈ countEvent A r
    · have hcount := labelBox_count hA hDis hCov hx hc
      have he : (∑ e : T, (labelBox A e).indicator (1 : (Fin n → ℂ) → ℝ≥0∞) x) =
          (Nat.card {e : T // x ∈ labelBox A e} : ℝ≥0∞) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum]
        simp [Set.indicator]
      rw [he, hcount, Nat.cast_prod, indicator_of_mem (show x ∈ H from hc)]
    · rw [indicator_of_notMem (show x ∉ H from hc)]
      exact Finset.sum_eq_zero fun e _ =>
        indicator_of_notMem (fun he => hc (labelBox_countEvent hA hDis he)) _
  change (n.factorial : ℝ≥0∞) * b = f * (V.map ofTuple) (countEvent A r)
  rw [Measure.map_apply (measurable_ofTuple n) (measurable_countEvent hA r), ← hsum,
    lintegral_congr_ae hpoint, lintegral_indicator hH, setLIntegral_const]

private def poissonAtom (v : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-v.toReal) * v.toReal ^ n / (n.factorial : ℝ))

private theorem poissonAtom_sum (v : ℝ≥0∞) : ∑' n, poissonAtom v n = 1 := by
  have h := hasSum_one_poissonMeasure v.toNNReal
  change HasSum (fun n : ℕ => Real.exp (-v.toReal) * v.toReal ^ n / (n.factorial : ℝ)) 1 at h
  unfold poissonAtom
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable,
    h.tsum_eq, ENNReal.ofReal_one]

private theorem windowPoisson_partition {ι : Type*} [Fintype ι]
    (R : ℕ+) {A : ι → Set ℂ} (hA : ∀ i, MeasurableSet (A i))
    (hIn : ∀ i, A i ⊆ qgBall R) (hCov : qgBall R ⊆ ⋃ i, A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (r : ι → ℕ) :
    windowPoisson R (countEvent A r) = ∏ i, poissonAtom ((volume : Measure ℂ) (A i)) (r i) := by
  classical
  let n := ∑ i, r i
  let b := (volume : Measure ℂ) (qgBall R)
  let v (i : ι) := (volume : Measure ℂ) (A i)
  let F : ℝ≥0∞ := ∏ i, ((r i).factorial : ℝ≥0∞)
  let U : ℝ≥0∞ := ∏ i, v i ^ r i
  have hU : ((n.factorial : ℕ) : ℝ≥0∞) * U =
      F * ((volLabels R n).map ofTuple) (countEvent A r) :=
    tuple_partition_volume R hA hIn hCov hDis r
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    by exact_mod_cast (r i).factorial_ne_zero
  have hFtop : F ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.natCast_ne_top _
  have hn0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hntop : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hvol (i : ι) : v i ≠ ⊤ :=
    ne_top_of_le_ne_top isBounded_ball.measure_lt_top.ne (measure_mono (hIn i))
  have hbs : b = ∑ i, v i := by
    unfold b v
    rw [← iUnion_cells_eq hIn hCov, measure_iUnion hDis hA, tsum_fintype]
  have hq : ENNReal.ofReal (q R n) =
      ENNReal.ofReal (Real.exp (-b.toReal)) / (n.factorial : ℝ≥0∞) := by
    unfold q
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hmass (j : ℕ) (hj : j ≠ n) : ((volLabels R j).map ofTuple) (countEvent A r) = 0 := by
    rw [← compl_compl (countEvent A r), ← mem_ae_iff]
    filter_upwards [ae_sector_map_volLabels R j] with ξ hξ hcount
    have ht := countEvent_total hA hDis (iUnion_cells_eq hIn hCov) hcount
    change ξ.toMeasure (qgBall R) = (j : ℝ≥0∞) at hξ
    exact hj (by exact_mod_cast hξ.symm.trans ht)
  rw [windowPoisson, Measure.sum_apply _ (measurable_countEvent hA r), tsum_eq_single n]
  · rw [Measure.smul_apply, smul_eq_mul, hq]
    have hm : ((volLabels R n).map ofTuple) (countEvent A r) =
        (n.factorial : ℝ≥0∞) * U / F := by
      rw [hU, mul_comm F, ENNReal.mul_div_cancel_right hF0 hFtop]
    rw [hm]
    have hprod :
        (∏ i, poissonAtom (v i) (r i)) =
          ENNReal.ofReal (Real.exp (-b.toReal)) * U / F := by
      unfold poissonAtom U F
      simp_rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hvol _)]
      rw [ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.natCast_ne_top _),
        Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum, Finset.sum_neg_distrib,
        hbs, ENNReal.toReal_sum (fun i _ => hvol i)]
    rw [hprod]
    simp only [div_eq_mul_inv]
    calc
      _ = ENNReal.ofReal (Real.exp (-b.toReal)) *
          ((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) * U * F⁻¹ := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hn0 hntop, mul_one]
  · intro j hj
    rw [Measure.smul_apply, hmass j hj, smul_zero]

/-- Independent Poisson count laws on disjoint measurable subwindows. -/
theorem windowPoisson_counts (R : ℕ+) {n : ℕ} (A : Fin n → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i)) (hIn : ∀ i, A i ⊆ qgBall R)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (r : Fin n → ℕ) :
    windowPoisson R {ξ | ∀ i, ξ.toMeasure (A i) = (r i : ℝ≥0∞)} =
      ∏ i, ENNReal.ofReal
        (Real.exp (-((volume : Measure ℂ) (A i)).toReal) *
         ((volume : Measure ℂ) (A i)).toReal ^ r i / (Nat.factorial (r i) : ℝ)) := by
  classical
  let D := qgBall R \ ⋃ i, A i
  let C := Option.elim' D A
  let S (j : ℕ) := countEvent C (Option.elim' j r)
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet.diff (MeasurableSet.iUnion hA)
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    cases i with
    | none => exact hD
    | some j => exact hA j
  have hCI : ∀ i, C i ⊆ qgBall R := by
    intro i
    cases i with
    | none => exact sdiff_subset
    | some j => exact hIn j
  have hCC : qgBall R ⊆ ⋃ i, C i := by
    intro z hz
    by_cases h : z ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hz, h⟩
  have hCD : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun z hz h => hz.2 (mem_iUnion.mpr ⟨_, h⟩)
    · exact Set.disjoint_left.mpr fun z h hz => hz.2 (mem_iUnion.mpr ⟨_, h⟩)
    · exact hDis (fun h => hij (congrArg some h))
  have hSD : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ξ hi hj => hij ?_
    exact_mod_cast (hi none).symm.trans (hj none)
  have hSM : ∀ j, MeasurableSet (S j) := fun j => measurable_countEvent hC _
  have hSU : countEvent A r = ⋃ j, S j := by
    ext ξ
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := ξ.count_nat D hD (isBounded_ball.subset sdiff_subset)
      exact mem_iUnion.mpr ⟨j, fun i => by cases i with
        | none => exact hj
        | some i => exact hx i⟩
    · intro hx i
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj (some i)
  change windowPoisson R (countEvent A r) = ∏ i, poissonAtom ((volume : Measure ℂ) (A i)) (r i)
  rw [hSU, measure_iUnion hSD hSM]
  have he (j : ℕ) : windowPoisson R (S j) =
      poissonAtom ((volume : Measure ℂ) D) j * ∏ i, poissonAtom ((volume : Measure ℂ) (A i)) (r i) := by
    dsimp only [S]
    rw [windowPoisson_partition R hC hCI hCC hCD, Fintype.prod_option]
    rfl
  simp_rw [he]
  rw [ENNReal.tsum_mul_right, poissonAtom_sum, one_mul]


theorem isProbabilityMeasure_windowPoisson (R : ℕ+) :
    IsProbabilityMeasure (windowPoisson R) := by
  have h := windowPoisson_counts R (n := 0) (Fin.elim0 : Fin 0 → Set ℂ)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (Fin.elim0 : Fin 0 → ℕ)
  have hset : {ξ : Conf | ∀ i : Fin 0, ξ.toMeasure (Fin.elim0 i) =
      ((Fin.elim0 i : ℕ) : ℝ≥0∞)} = univ := by simp
  rw [hset, Finset.prod_of_isEmpty] at h
  exact ⟨h⟩

theorem windowPoisson_ae_exterior_zero (R : ℕ+) :
    ∀ᵐ ξ ∂windowPoisson R, ξ.toMeasure (qgBall R)ᶜ = 0 := by
  rw [windowPoisson, Measure.ae_sum_iff]
  intro m
  refine Measure.ae_smul_measure ?_ _
  have hB : MeasurableSet (qgBall R) := isOpen_ball.measurableSet
  rw [ae_map_iff (p := fun ξ : Conf => ξ.toMeasure (qgBall R)ᶜ = 0)
    (measurable_ofTuple m).aemeasurable
    ((measurable_count hB.compl) (measurableSet_singleton 0))]
  filter_upwards [ae_volLabels R m] with x hx
  classical
  rw [ofTuple_toMeasure, conf_apply_eq_card _ hB.compl]
  simp [show ∀ j, x j ∈ qgBall R from hx]


end

end Ginibre.Dyn.VanQG

