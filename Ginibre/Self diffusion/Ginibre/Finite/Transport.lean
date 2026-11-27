import Ginibre.Finite.Campbell
import Ginibre.Finite.Ratio


























namespace Ginibre.Finite

open MeasureTheory Finset Ginibre.Rotation
open scoped ENNReal

noncomputable section

/-- The labelled Campbell product space. -/
abbrev P3 (n : ℕ) : Type := (Fin 3 → ℂ) × (Fin n → ℂ)

/-- The labelled third Campbell measure of `μ_{3+n}`. -/
def campbell3 (n : ℕ) : Measure (P3 n) := volume.withDensity (campbellDensity 3 n)

/-- The change of variables `Φ_s(p, ζ) = (O_s p, ζ)`. -/
def Phi (n : ℕ) (s : ℝ) (q : P3 n) : P3 n := (rot s q.1, q.2)

/-- Forgetting the remainder labels: `(p, ζ) ↦ (p, Σ_k δ_{ζ_k})`. -/
def toConf (n : ℕ) (q : P3 n) : (Fin 3 → ℂ) × Measure ℂ := (q.1, conf q.2)

lemma measurable_Phi (n : ℕ) (s : ℝ) : Measurable (Phi n s) :=
  (rotProd_measurePreserving n s).measurable

lemma measurable_toConf (n : ℕ) : Measurable (toConf n) :=
  measurable_fst.prodMk ((measurable_conf n).comp measurable_snd)

/-- `campbell3` is the third Campbell measure of `μ_{3+n}`. -/
theorem lintegral_campbell3 (n : ℕ) {F : (Fin 3 → ℂ) × Measure ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.map (toConf n) (campbell3 n)) = ∫⁻ x, orderedSum F x ∂finLaw (3 + n) := by
  rw [lintegral_map hF (measurable_toConf n), campbell 3 n hF, campbell3]
  change ∫⁻ q, (F ∘ toConf n) q ∂(volume.withDensity (campbellDensity 3 n)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_campbellDensity 3 n)
      (hF.comp (measurable_toConf n))]
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply, Function.comp_apply, toConf]
  ring

/-! ## The explicit sets -/

/-- The number of points of a labelled configuration in the open disk `B(a, r)`. -/
def countIn {m : ℕ} (x : Fin m → ℂ) (a : ℂ) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun j => ‖x j - a‖ < r).card

/-- `K₀ = ⌊13³ M⌋`. -/
def K0 (M : ℝ) : ℕ := ⌊(13 : ℝ) ^ 3 * M⌋₊

/-- `R₀ = (4L/δ)^6 (14L/δ)^{6K₀} e^{768M}`. -/
def R0 (L δ M : ℝ) : ℝ := (4 * L / δ) ^ 6 * (14 * L / δ) ^ (6 * K0 M) * Real.exp (768 * M)

/-- Marks in the open disk `B(a, r)`. -/
def posSet (n : ℕ) (a : ℂ) (r : ℝ) : Set (P3 n) := {q | ∀ j, ‖q.1 j - a‖ < r}

/-- Weighted count of the whole configuration: `W_a(Q(p,ζ)) ≤ M`. -/
def weightSet (n : ℕ) (L M : ℝ) (a : ℂ) : Set (P3 n) :=
  {q | ∑ j, wa L a (Fin.append q.1 q.2 j) ≤ M}

/-- Separation at the single angle `s`: the moved marks are more than `δ` apart, and more than
`δ` from every remainder atom in the open `B(a, 12L)`. -/
def sepAtSet (n : ℕ) (L δ : ℝ) (a : ℂ) (s : ℝ) : Set (P3 n) :=
  {q | (∀ j j' : Fin 3, j ≠ j' → δ < ‖rot s q.1 j - rot s q.1 j'‖) ∧
    ∀ (k : Fin n) (j : Fin 3), ‖q.2 k - a‖ < 12 * L → δ < ‖q.2 k - rot s q.1 j‖}

/-- Occupancy of the three disks `D_i, D_{i+e₁}, D_{i+e₂}` of radius `L/5`. -/
def occSet (n : ℕ) (L : ℝ) (a : ℂ) : Set (P3 n) :=
  {q | ∀ c ∈ ({a, a + L, a + L * Complex.I} : Set ℂ), ∃ j, ‖Fin.append q.1 q.2 j - c‖ < L / 5}




def sepAllSet (n : ℕ) (L δ : ℝ) (a : ℂ) : Set (P3 n) :=
  {q | ∀ ι : Fin 3 ↪ Fin (3 + n), (∀ j, ‖Fin.append q.1 q.2 (ι j) - a‖ < 2 * L) →
    ∀ t ∈ Set.Icc (0 : ℝ) alpha,
      (∀ j j' : Fin 3, j ≠ j' →
        δ < ‖rot t (Fin.append q.1 q.2 ∘ ι) j - rot t (Fin.append q.1 q.2 ∘ ι) j'‖) ∧
      ∀ m : Fin (3 + n), m ∉ Set.range ι → ‖Fin.append q.1 q.2 m - a‖ < 12 * L →
        ∀ j, δ < ‖Fin.append q.1 q.2 m - rot t (Fin.append q.1 q.2 ∘ ι) j‖}

/-- The single-angle good event (R-L10). -/
def goodAt (n : ℕ) (L δ M : ℝ) (a : ℂ) (s : ℝ) : Set (P3 n) :=
  posSet n a (2 * L) ∩ weightSet n L M a ∩ sepAtSet n L δ a s


def goodP0A (n : ℕ) (L δ M : ℝ) (a : ℂ) : Set (P3 n) :=
  posSet n a (2 * L) ∩ weightSet n L M a ∩ occSet n L a ∩ sepAllSet n L δ a

/-- The retained conditions: marks in `B(a, 4L)`, `Q(p,ζ)(B(a, 4L)) ≤ K₀ + 3`. -/
def retSet (n : ℕ) (L M : ℝ) (a : ℂ) : Set (P3 n) :=
  {q | (∀ j, ‖q.1 j - a‖ < 4 * L) ∧ countIn (Fin.append q.1 q.2) a (4 * L) ≤ K0 M + 3}

/-! ## Measurability -/

lemma measurable_append_apply (n : ℕ) (j : Fin (3 + n)) :
    Measurable fun q : P3 n => Fin.append q.1 q.2 j :=
  (measurable_pi_apply j).comp (measurable_append 3 n)

lemma measurable_rot_apply (n : ℕ) (s : ℝ) (j : Fin 3) :
    Measurable fun q : P3 n => rot s q.1 j :=
  (measurable_pi_apply j).comp ((rot_measurePreserving s).measurable.comp measurable_fst)

lemma measurable_lt_prop {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x < g x :=
  measurableSet_setOfPred.1 (measurableSet_lt hf hg)

lemma measurableSet_posSet (n : ℕ) (a : ℂ) (r : ℝ) : MeasurableSet (posSet n a r) :=
  measurableSet_setOfPred.2 (Measurable.forall fun j => measurable_lt_prop
    (by fun_prop : Measurable fun q : P3 n => ‖q.1 j - a‖) measurable_const)

lemma measurableSet_weightSet (n : ℕ) (L M : ℝ) (a : ℂ) : MeasurableSet (weightSet n L M a) := by
  refine measurableSet_le (Finset.measurable_sum _ fun j _ => ?_) measurable_const
  have hw : Measurable fun z : ℂ => wa L a z := by unfold wa; fun_prop
  exact hw.comp (measurable_append_apply n j)

lemma measurableSet_sepAtSet (n : ℕ) (L δ : ℝ) (a : ℂ) (s : ℝ) :
    MeasurableSet (sepAtSet n L δ a s) := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · refine Measurable.forall fun j => Measurable.forall fun j' => Measurable.imp measurable_const ?_
    exact measurable_lt_prop measurable_const
      ((measurable_rot_apply n s j).sub (measurable_rot_apply n s j')).norm
  · refine Measurable.forall fun k => Measurable.forall fun j => Measurable.imp ?_ ?_
    · exact measurable_lt_prop
        (by fun_prop : Measurable fun q : P3 n => ‖q.2 k - a‖) measurable_const
    · exact measurable_lt_prop measurable_const
        (((measurable_pi_apply k).comp measurable_snd).sub (measurable_rot_apply n s j)).norm

lemma measurableSet_goodAt (n : ℕ) (L δ M : ℝ) (a : ℂ) (s : ℝ) :
    MeasurableSet (goodAt n L δ M a s) :=
  ((measurableSet_posSet n a _).inter (measurableSet_weightSet n L M a)).inter
    (measurableSet_sepAtSet n L δ a s)

lemma measurable_countIn {m : ℕ} {β : Type*} [MeasurableSpace β] {x : β → Fin m → ℂ}
    (hx : ∀ j, Measurable fun b => x b j) (a : ℂ) (r : ℝ) :
    Measurable fun b => countIn (x b) a r := by
  unfold countIn
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt ((hx j).sub_const a).norm measurable_const

lemma measurableSet_retSet (n : ℕ) (L M : ℝ) (a : ℂ) : MeasurableSet (retSet n L M a) := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.forall fun j => measurable_lt_prop
      (by fun_prop : Measurable fun q : P3 n => ‖q.1 j - a‖) measurable_const
  · exact measurableSet_setOfPred.1
      ((measurable_countIn (measurable_append_apply n) a (4 * L)) measurableSet_Iic)

/-! ## Pointwise inputs -/

lemma sum_wa_append (n : ℕ) (L : ℝ) (a : ℂ) (q : P3 n) :
    ∑ j, wa L a (Fin.append q.1 q.2 j) = ∑ j, wa L a (q.1 j) + ∑ k, wa L a (q.2 k) := by
  rw [Fin.sum_univ_add]; simp

/-- The remainder weight is bounded by the full weight. -/
lemma remainder_weight_le {n : ℕ} {L M : ℝ} (hL : 0 < L) {a : ℂ} {q : P3 n}
    (hq : q ∈ weightSet n L M a) : ∑ k, wa L a (q.2 k) ≤ M := by
  have h := sum_wa_append n L a q
  have h0 : 0 ≤ ∑ j, wa L a (q.1 j) := Finset.sum_nonneg fun j _ => (wa_pos L hL a _).le
  simp only [weightSet, Set.mem_ofPred_eq] at hq
  linarith

/-- On the single-angle good event, `δ ≤ 8L ≤ 14L`. -/
lemma delta_le_of_goodAt {n : ℕ} {L δ M : ℝ} (hL : 0 < L) {a : ℂ} {s : ℝ} {q : P3 n}
    (hq : q ∈ goodAt n L δ M a s) : δ ≤ 14 * L := by
  obtain ⟨⟨hpos, -⟩, hsep, -⟩ := hq
  have hp : ∀ j, ‖q.1 j - a‖ ≤ 2 * L := fun j => (hpos j).le
  have h0 := rot_dist_le_four L hL.le a q.1 hp s 0
  have h1 := rot_dist_le_four L hL.le a q.1 hp s 1
  have h := hsep 0 1 (by decide)
  have htri : ‖rot s q.1 0 - rot s q.1 1‖ ≤ ‖rot s q.1 0 - a‖ + ‖rot s q.1 1 - a‖ := by
    have : rot s q.1 0 - rot s q.1 1 = (rot s q.1 0 - a) - (rot s q.1 1 - a) := by ring
    rw [this]; exact norm_sub_le _ _
  linarith

/-- **Pointwise density comparison** on the single-angle good event (from `wt_le_R0`). -/
theorem campbellDensity_le {n : ℕ} {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) {a : ℂ} {s : ℝ}
    {q : P3 n} (hq : q ∈ goodAt n L δ M a s) :
    campbellDensity 3 n q ≤ ENNReal.ofReal (R0 L δ M) * campbellDensity 3 n (Phi n s q) := by
  have hδL := delta_le_of_goodAt hL hq
  obtain ⟨⟨hpos, hW⟩, hsep, hfourth⟩ := hq
  have hw := wt_le_R0 L δ M hL hδ hδL a q.1 s q.2 (fun j => (hpos j).le)
    (fun j k hjk => (hsep j k hjk).le) (fun k j hk => (hfourth k j hk).le)
    (remainder_weight_le hL hW)
  have hR : 0 ≤ R0 L δ M := by unfold R0; positivity
  unfold campbellDensity Phi
  dsimp only
  rw [mul_left_comm, ← ENNReal.ofReal_mul hR]
  gcongr
  unfold R0 K0
  exact hw

/-- **The image of the good event lies in the retained set.** -/
theorem Phi_mem_retSet {n : ℕ} {L δ M : ℝ} (hL : 0 < L) {a : ℂ} {s : ℝ} {q : P3 n}
    (hq : q ∈ goodAt n L δ M a s) : Phi n s q ∈ retSet n L M a := by
  obtain ⟨⟨hpos, hW⟩, -, -⟩ := hq
  have hp : ∀ j, ‖q.1 j - a‖ ≤ 2 * L := fun j => (hpos j).le
  refine ⟨fun j => ?_, ?_⟩
  · exact (rot_dist_le L hL.le a q.1 hp s j).trans_lt (by nlinarith [two_sqrt3_lt_four])
  · -- count conservation: at most 3 marks, and remainder atoms in `B(a,4L)` are near atoms
    have hnear := nearSet_card_le L hL a q.2 M (remainder_weight_le hL hW)
    unfold countIn Phi
    dsimp only
    rw [Finset.card_filter, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have h1 : ∑ i : Fin 3, (if ‖rot s q.1 i - a‖ < 4 * L then 1 else 0) ≤ 3 := by
      calc ∑ i : Fin 3, (if ‖rot s q.1 i - a‖ < 4 * L then 1 else 0)
          ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
        _ = 3 := by simp
    have h2 : ∑ k : Fin n, (if ‖q.2 k - a‖ < 4 * L then 1 else 0) ≤ (nearSet L a q.2).card := by
      rw [nearSet, Finset.card_filter]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : ‖q.2 k - a‖ < 4 * L
      · have h' : ‖q.2 k - a‖ < 12 * L := by linarith
        simp [h, h']
      · simp [h]
    unfold K0
    omega

/-! ## The transport inequality -/

/-- **Finite-N restricted transport (B11), single-angle form, every `s ∈ ℝ`.**
`(Φ_s)_# (Γ₃|goodAt s) ≤ R₀ · Γ₃|retSet`. -/
theorem transport_le (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ) (s : ℝ) :
    Measure.map (Phi n s) ((campbell3 n).restrict (goodAt n L δ M a s)) ≤
      ENNReal.ofReal (R0 L δ M) • (campbell3 n).restrict (retSet n L M a) := by
  rw [Measure.le_iff]
  intro A hA
  have hG := measurableSet_goodAt n L δ M a s
  have hRet := measurableSet_retSet n L M a
  have hΦ := measurable_Phi n s
  have hmp : MeasurePreserving (Phi n s) volume volume := rotProd_measurePreserving n s
  rw [Measure.map_apply hΦ hA, Measure.restrict_apply (hΦ hA), Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul, campbell3,
    withDensity_apply _ ((hΦ hA).inter hG), withDensity_apply _ (hA.inter hRet)]
  have hd := measurable_campbellDensity 3 n
  calc ∫⁻ q in Phi n s ⁻¹' A ∩ goodAt n L δ M a s, campbellDensity 3 n q
      ≤ ∫⁻ q in Phi n s ⁻¹' A ∩ goodAt n L δ M a s,
          ENNReal.ofReal (R0 L δ M) * campbellDensity 3 n (Phi n s q) :=
        setLIntegral_mono' ((hΦ hA).inter hG) fun q hq => campbellDensity_le hL hδ hq.2
    _ ≤ ∫⁻ q in Phi n s ⁻¹' (A ∩ retSet n L M a),
          ENNReal.ofReal (R0 L δ M) * campbellDensity 3 n (Phi n s q) :=
        lintegral_mono_set fun q hq => ⟨hq.1, Phi_mem_retSet hL hq.2⟩
    _ = ENNReal.ofReal (R0 L δ M) *
          ∫⁻ q in Phi n s ⁻¹' (A ∩ retSet n L M a), campbellDensity 3 n (Phi n s q) :=
        lintegral_const_mul _ (hd.comp hΦ)
    _ = ENNReal.ofReal (R0 L δ M) * ∫⁻ q in A ∩ retSet n L M a, campbellDensity 3 n q := by
        rw [hmp.setLIntegral_comp_preimage (hA.inter hRet) hd]




theorem goodP0A_subset_goodAt (n : ℕ) (L δ M : ℝ) (a : ℂ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) alpha) : goodP0A n L δ M a ⊆ goodAt n L δ M a s := by
  rintro q ⟨⟨⟨hpos, hW⟩, -⟩, hsep⟩
  refine ⟨⟨hpos, hW⟩, ?_⟩
  set ι := Fin.castLEEmb (Nat.le_add_right 3 n)
  have hcomp : Fin.append q.1 q.2 ∘ ι = q.1 := append_comp_castLEEmb q.1 q.2
  have hι : ∀ j, ‖Fin.append q.1 q.2 (ι j) - a‖ < 2 * L := fun j => by
    have := congrFun hcomp j
    simp only [Function.comp_apply] at this
    rw [this]; exact hpos j
  obtain ⟨h1, h2⟩ := hsep ι hι s hs
  rw [hcomp] at h1 h2
  refine ⟨h1, fun k j hk => ?_⟩
  have hm : Fin.natAdd 3 k ∉ Set.range ι := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp [ι] at this
    omega
  have := h2 (Fin.natAdd 3 k) hm (by simpa using hk) j
  simpa using this


theorem transport_le_P0A (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) alpha) :
    Measure.map (Phi n s) ((campbell3 n).restrict (goodP0A n L δ M a)) ≤
      ENNReal.ofReal (R0 L δ M) • (campbell3 n).restrict (retSet n L M a) :=
  (Measure.map_mono (Measure.restrict_mono_set _ (goodP0A_subset_goodAt n L δ M a hs))
    (measurable_Phi n s)).trans (transport_le n hL hδ a s)

/-! ## Forgetting the remainder labels -/

/-- The transport inequality on `(Fin 3 → ℂ) × Measure ℂ`: with `Φ'_s(p, η) = (O_s p, η)`,
`(Φ'_s)_# σ ≤ R₀ τ` for `σ, τ` the images of the labelled restrictions. -/
theorem transport_le_conf (n : ℕ) {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (a : ℂ) (s : ℝ) :
    Measure.map (fun z : (Fin 3 → ℂ) × Measure ℂ => (rot s z.1, z.2))
        (Measure.map (toConf n) ((campbell3 n).restrict (goodAt n L δ M a s))) ≤
      ENNReal.ofReal (R0 L δ M) •
        Measure.map (toConf n) ((campbell3 n).restrict (retSet n L M a)) := by
  have hrot : Measurable fun z : (Fin 3 → ℂ) × Measure ℂ => (rot s z.1, z.2) :=
    ((rot_measurePreserving s).measurable.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map hrot (measurable_toConf n)]
  have hc : (fun z : (Fin 3 → ℂ) × Measure ℂ => (rot s z.1, z.2)) ∘ toConf n =
      toConf n ∘ Phi n s := rfl
  rw [hc, ← Measure.map_map (measurable_toConf n) (measurable_Phi n s),
    ← Measure.map_smul _ (measurable_toConf n).aemeasurable]
  exact Measure.map_mono (transport_le n hL hδ a s) (measurable_toConf n)

end

end Ginibre.Finite
