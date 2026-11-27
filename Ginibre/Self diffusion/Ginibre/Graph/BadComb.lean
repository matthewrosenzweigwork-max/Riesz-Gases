import Ginibre.Graph.Paths
import Mathlib.Data.ZMod.Basic


















open MeasureTheory

namespace Ginibre.Graph

section BadComb

/-- Residue class of a site modulo `26` in both coordinates (`26² = 676` classes). -/
def res (i : ℤ × ℤ) : ZMod 26 × ZMod 26 := ((i.1 : ZMod 26), (i.2 : ZMod 26))

/-- All sites of `A` lie in one residue class modulo `26`. -/
def SameRes (A : Finset (ℤ × ℤ)) : Prop := ∀ i ∈ A, ∀ j ∈ A, res i = res j

/-- Concrete separation: distinct sites are at least `26` apart in some coordinate (so for sites
with disk centres `L·i`, `L ≥ 0`, the open `12L`-disks are pairwise disjoint). -/
def SepGrid (A : Finset (ℤ × ℤ)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 26 ≤ |i.1 - j.1| ∨ 26 ≤ |i.2 - j.2|

theorem sameRes_sepGrid (A : Finset (ℤ × ℤ)) (h : SameRes A) : SepGrid A := by
  intro i hi j hj hij
  have h1 := h i hi j hj
  simp only [res, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b⟩ := h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1a h1b
  obtain ⟨a, ha⟩ := h1a
  obtain ⟨b, hb⟩ := h1b
  by_cases hx : i.1 = j.1
  · have hy : i.2 ≠ j.2 := fun hy => hij (Prod.ext hx hy)
    right
    have : b ≠ 0 := by rintro rfl; apply hy; simp at hb; omega
    rw [abs_sub_comm, abs_eq_max_neg]
    rcases lt_or_gt_of_ne this with h | h <;> simp <;> omega
  · left
    have : a ≠ 0 := by rintro rfl; apply hx; simp at ha; omega
    rw [abs_sub_comm, abs_eq_max_neg]
    rcases lt_or_gt_of_ne this with h | h <;> simp <;> omega

/-- Pigeonhole in the form needed twice: some fibre has at least a `1/|β|` share. -/
theorem exists_big_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β] (s : Finset α)
    (f : α → β) : ∃ b, s.card ≤ Fintype.card β * (s.filter (fun a => f a = b)).card := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ : Finset β)
    (fun b => (s.filter (fun a => f a = b)).card) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun a _ => Finset.mem_univ _)]
  calc ∑ y ∈ Finset.univ, (s.filter (fun a => f a = y)).card
      ≤ ∑ _y ∈ (Finset.univ : Finset β), (s.filter (fun a => f a = b)).card :=
        Finset.sum_le_sum (fun y hy => hb y hy)
    _ = _ := by simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Class-level bound: for a finite set `J` all of whose subsets are `Sep`, assign a failure type
to each site (`3^{|J|}` assignments), keep the most frequent type (`≥ |J|/3` sites), and use the
explicit hypothesis with base `ε = r³`. -/
theorem class_bound (P : Measure Ω) (Bad : ℤ × ℤ → Set Ω) (F : Fin 3 → ℤ × ℤ → Set Ω)
    (Sep : Finset (ℤ × ℤ) → Prop) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsub : ∀ i, Bad i ⊆ ⋃ t, F t i)
    (hF : ∀ t A, Sep A → P (⋂ i ∈ A, F t i) ≤ ENNReal.ofReal ((r ^ 3) ^ A.card))
    (J : Finset (ℤ × ℤ)) (hJ : ∀ A ⊆ J, Sep A) :
    P (⋂ i ∈ J, Bad i) ≤ ENNReal.ofReal ((3 * r) ^ J.card) := by
  classical
  have hcont : (⋂ i ∈ J, Bad i) ⊆ ⋃ τ : ↥J → Fin 3, ⋂ i : ↥J, F (τ i) i.1 := by
    intro ω hω
    have h : ∀ i : ↥J, ∃ t, ω ∈ F t i.1 := fun i =>
      Set.mem_iUnion.1 (hsub i.1 (Set.mem_iInter₂.1 hω i.1 i.2))
    choose τ hτ using h
    exact Set.mem_iUnion.2 ⟨τ, Set.mem_iInter.2 hτ⟩
  have hτ : ∀ τ : ↥J → Fin 3, P (⋂ i : ↥J, F (τ i) i.1) ≤ ENNReal.ofReal (r ^ J.card) := by
    intro τ
    obtain ⟨t, ht⟩ := exists_big_fiber (Finset.univ : Finset ↥J) τ
    let A : Finset (ℤ × ℤ) := ((Finset.univ : Finset ↥J).filter (fun a => τ a = t)).map
      (Function.Embedding.subtype _)
    have hA : A.card = ((Finset.univ : Finset ↥J).filter (fun a => τ a = t)).card :=
      Finset.card_map _
    have hAJ : A ⊆ J := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact a.2
    have hsubset : (⋂ i : ↥J, F (τ i) i.1) ⊆ ⋂ i ∈ A, F t i := by
      intro ω hω
      refine Set.mem_iInter₂.2 ?_
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      have := Set.mem_iInter.1 hω a
      rw [(Finset.mem_filter.1 ha).2] at this
      exact this
    refine (measure_mono hsubset).trans ((hF t A (hJ A hAJ)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← pow_mul]
    apply pow_le_pow_of_le_one hr0 hr1
    simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin] at ht
    rw [hA]
    omega
  calc P (⋂ i ∈ J, Bad i) ≤ P (⋃ τ : ↥J → Fin 3, ⋂ i : ↥J, F (τ i) i.1) := measure_mono hcont
    _ ≤ ∑ τ : ↥J → Fin 3, P (⋂ i : ↥J, F (τ i) i.1) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ↥J → Fin 3, ENNReal.ofReal (r ^ J.card) := Finset.sum_le_sum (fun τ _ => hτ τ)
    _ = ENNReal.ofReal (((Finset.univ : Finset (↥J → Fin 3)).card : ℝ) * r ^ J.card) :=
        sum_const_ofReal _ _
    _ = ENNReal.ofReal ((3 * r) ^ J.card) := by
        congr 1
        simp [mul_pow]

/-- **Abstract combinatorial reduction of `lem:bad`.** -/
theorem bad_comb (P : Measure Ω) (Bad : ℤ × ℤ → Set Ω) (F : Fin 3 → ℤ × ℤ → Set Ω)
    (Sep : Finset (ℤ × ℤ) → Prop) (ε q : ℝ)
    (hsub : ∀ i, Bad i ⊆ ⋃ t, F t i)
    (hSep : ∀ A, SameRes A → Sep A)
    (hF : ∀ t A, Sep A → P (⋂ i ∈ A, F t i) ≤ ENNReal.ofReal (ε ^ A.card))
    (hε : 0 ≤ ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hcube : 3 * ε ^ ((1 : ℝ) / 3) ≤ q ^ 676)
    (I : Finset (ℤ × ℤ)) :
    P (⋂ i ∈ I, Bad i) ≤ ENNReal.ofReal (q ^ I.card) := by
  classical
  set r : ℝ := ε ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hε _
  have hr3 : r ^ 3 = ε := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hε]
    norm_num
  have hq676 : q ^ 676 ≤ 1 := pow_le_one₀ hq0 hq1
  have hr1 : r ≤ 1 := by linarith
  obtain ⟨b, hb⟩ := exists_big_fiber I res
  have hcard : Fintype.card (ZMod 26 × ZMod 26) = 676 := by simp [ZMod.card]
  rw [hcard] at hb
  set J := I.filter (fun a => res a = b) with hJdef
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hJ : ∀ A ⊆ J, Sep A := by
    intro A hA
    apply hSep
    intro i hi j hj
    have h1 := (Finset.mem_filter.1 (hA hi)).2
    have h2 := (Finset.mem_filter.1 (hA hj)).2
    rw [h1, h2]
  have hFr : ∀ t A, Sep A → P (⋂ i ∈ A, F t i) ≤ ENNReal.ofReal ((r ^ 3) ^ A.card) := by
    intro t A hA
    rw [hr3]; exact hF t A hA
  have h1 := class_bound P Bad F Sep r hr0 hr1 hsub hFr J hJ
  calc P (⋂ i ∈ I, Bad i) ≤ P (⋂ i ∈ J, Bad i) := measure_mono (Set.biInter_subset_biInter_left hJI)
    _ ≤ ENNReal.ofReal ((3 * r) ^ J.card) := h1
    _ ≤ ENNReal.ofReal ((q ^ 676) ^ J.card) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (by positivity) hcube _
    _ = ENNReal.ofReal (q ^ (676 * J.card)) := by rw [← pow_mul]
    _ ≤ ENNReal.ofReal (q ^ I.card) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_of_le_one hq0 hq1 hb

/-- The explicit hypothesis, packaged. -/
def CombHyp (P : Measure Ω) (Bad : ℤ × ℤ → Set Ω) (F : Fin 3 → ℤ × ℤ → Set Ω)
    (Sep : Finset (ℤ × ℤ) → Prop) (ε : ℝ) : Prop :=
  (∀ i, Bad i ⊆ ⋃ t, F t i) ∧ (∀ A, SameRes A → Sep A) ∧
    ∀ t A, Sep A → P (⋂ i ∈ A, F t i) ≤ ENNReal.ofReal (ε ^ A.card)

/-- Connection to `Paths.lean`: for an injective placement `ι : Box n → ℤ²` of the `n × n` square,
the induced family `v ↦ Bad (ι v)` satisfies `HBad`. -/
theorem hbad_of_comb {n : ℕ} (ι : Box n → ℤ × ℤ) (hι : Function.Injective ι) (P : Measure Ω)
    (Bad : ℤ × ℤ → Set Ω) (F : Fin 3 → ℤ × ℤ → Set Ω) (Sep : Finset (ℤ × ℤ) → Prop) (ε q : ℝ)
    (hH : CombHyp P Bad F Sep ε) (hε : 0 ≤ ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcube : 3 * ε ^ ((1 : ℝ) / 3) ≤ q ^ 676) :
    HBad P (fun v : Box n => Bad (ι v)) q := by
  classical
  intro I
  have h := bad_comb P Bad F Sep ε q hH.1 hH.2.1 hH.2.2 hε hq0 hq1 hcube (I.image ι)
  have e1 : (⋂ v ∈ I, Bad (ι v)) = ⋂ i ∈ I.image ι, Bad i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_image]
    constructor
    · rintro h i ⟨v, hv, rfl⟩; exact h v hv
    · intro h v hv; exact h _ ⟨v, hv, rfl⟩
  rw [e1, ← Finset.card_image_of_injective I hι]
  exact h

end BadComb

end Ginibre.Graph
