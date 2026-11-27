import Ginibre.Limit.BadInf
import Ginibre.Graph.Endpoint
import Ginibre.Graph.Link

































namespace Ginibre.Limit.RepSel

open MeasureTheory Set ProbabilityTheory Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Finite Ginibre.Graph GinibreLimit Ginibre.Limit.BadEvents Ginibre.Limit.BadInf
open Ginibre.Static
open scoped ENNReal

noncomputable section

/-! ## Atoms in a set -/

/-- The atoms of `ξ` lying in `A`. -/
def atomsIn (ξ : Conf) (A : Set ℂ) : Set ℂ := {z | z ∈ A ∧ 0 < ξ.toMeasure {z}}

theorem atomsIn_subset (ξ : Conf) (A : Set ℂ) : atomsIn ξ A ⊆ A := fun _ h => h.1

/-- The atoms of `ξ` in a bounded set form a finite set. -/
theorem finite_atomsIn (ξ : Conf) {A : Set ℂ} (hA : Bornology.IsBounded A) :
    (atomsIn ξ A).Finite := by
  have hfin : ξ.toMeasure (⋃ z : A, ({(z : ℂ)} : Set ℂ)) ≠ ∞ := by
    rw [Set.iUnion_of_singleton_coe]
    exact (ξ.lt_top_of_bounded hA).ne
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion ξ.toMeasure (ε := 1) one_pos
    (As := fun z : A => ({(z : ℂ)} : Set ℂ)) (fun _ => measurableSet_singleton _)
    (fun a b hab => Set.disjoint_singleton.2 (fun h => hab (Subtype.ext h))) hfin
  refine (h.image Subtype.val).subset ?_
  rintro z ⟨hzA, hz⟩
  refine ⟨⟨z, hzA⟩, ?_, rfl⟩
  show 1 ≤ ξ.toMeasure {z}
  rw [← mult_cast] at hz ⊢
  have h0 : 0 < mult ξ z := by exact_mod_cast hz
  exact_mod_cast h0

/-- `ξ(A) = 0` iff `A` contains no atom of `ξ` (any set `A`). -/
theorem toMeasure_eq_zero_iff (ξ : Conf) (A : Set ℂ) :
    ξ.toMeasure A = 0 ↔ atomsIn ξ A = ∅ := by
  rw [measure_eq_tsum, ENNReal.tsum_eq_zero, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun z => ?_
  by_cases hz : z ∈ A
  · simp [atomsIn, hz, pos_iff_ne_zero]
  · simp [atomsIn, hz]

theorem toMeasure_ne_zero_iff (ξ : Conf) (A : Set ℂ) :
    ξ.toMeasure A ≠ 0 ↔ (atomsIn ξ A).Nonempty := by
  rw [Ne, toMeasure_eq_zero_iff, Set.nonempty_iff_ne_empty]

/-! ## Minimum of a real functional over the atoms -/

/-- `min {φ z | z atom of ξ in A}` (junk value `0` when there is no atom). -/
def minOn (φ : ℂ → ℝ) (ξ : Conf) (A : Set ℂ) : ℝ := sInf (φ '' atomsIn ξ A)

theorem exists_minOn (φ : ℂ → ℝ) (ξ : Conf) {A : Set ℂ} (hA : Bornology.IsBounded A)
    (hne : (atomsIn ξ A).Nonempty) :
    ∃ z ∈ atomsIn ξ A, φ z = minOn φ ξ A ∧ ∀ w ∈ atomsIn ξ A, minOn φ ξ A ≤ φ w := by
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ φ (finite_atomsIn ξ hA) hne
  have hl : IsLeast (φ '' atomsIn ξ A) (φ z) :=
    ⟨mem_image_of_mem φ hz, by rintro _ ⟨w, hw, rfl⟩; exact hmin w hw⟩
  have he : minOn φ ξ A = φ z := hl.csInf_eq
  exact ⟨z, hz, he.symm, fun w hw => he ▸ hmin w hw⟩

theorem minOn_lt_iff (φ : ℂ → ℝ) (ξ : Conf) {A : Set ℂ} (hA : Bornology.IsBounded A) (t : ℝ) :
    minOn φ ξ A < t ↔
      (atomsIn ξ A = ∅ ∧ 0 < t) ∨ (atomsIn ξ (A ∩ φ ⁻¹' Iio t)).Nonempty := by
  rcases Set.eq_empty_or_nonempty (atomsIn ξ A) with h | h
  · have h0 : minOn φ ξ A = 0 := by simp [minOn, h]
    have h2 : atomsIn ξ (A ∩ φ ⁻¹' Iio t) = ∅ :=
      Set.eq_empty_of_subset_empty fun z hz => h ▸ ⟨hz.1.1, hz.2⟩
    simp [h0, h, h2]
  · obtain ⟨z, hz, hz1, hz2⟩ := exists_minOn φ ξ hA h
    have hne : atomsIn ξ A ≠ ∅ := h.ne_empty
    simp only [hne, false_and, false_or]
    constructor
    · intro ht
      exact ⟨z, ⟨hz.1, show φ z < t from hz1 ▸ ht⟩, hz.2⟩
    · rintro ⟨w, ⟨hwA, hwt⟩, hw⟩
      exact (hz2 w ⟨hwA, hw⟩).trans_lt hwt

/-! ## Measurability through the configuration kernel -/

section Meas

variable {X : Type*} [MeasurableSpace X]

/-- `x ↦ ξ_x(𝒜_x)` is measurable for a measurable `x ↦ ξ_x` and a measurable `𝒜 ⊆ X × ℂ`. -/
theorem measurable_count_fiber {ξ : X → Conf} (hξ : Measurable ξ) {𝒜 : Set (X × ℂ)}
    (h𝒜 : MeasurableSet 𝒜) : Measurable fun x => (ξ x).toMeasure (Prod.mk x ⁻¹' 𝒜) :=
  Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap confKernel ξ hξ) h𝒜

/-- Measurability of the atom minimum over a measurable family of bounded fibres, for a
parameter-dependent jointly measurable functional `φ x`. -/
theorem measurable_minOn {ξ : X → Conf} (hξ : Measurable ξ) {φ : X → ℂ → ℝ}
    (hφ : Measurable fun q : X × ℂ => φ q.1 q.2)
    {𝒜 : Set (X × ℂ)} (h𝒜 : MeasurableSet 𝒜) (hb : ∀ x, Bornology.IsBounded (Prod.mk x ⁻¹' 𝒜)) :
    Measurable fun x => minOn (φ x) (ξ x) (Prod.mk x ⁻¹' 𝒜) := by
  refine measurable_of_Iio fun t => ?_
  have hset : (fun x => minOn (φ x) (ξ x) (Prod.mk x ⁻¹' 𝒜)) ⁻¹' Iio t =
      ((fun x => (ξ x).toMeasure (Prod.mk x ⁻¹' 𝒜)) ⁻¹' {0} ∩ {_x | 0 < t}) ∪
        (fun x => (ξ x).toMeasure (Prod.mk x ⁻¹' (𝒜 ∩ {q | φ q.1 q.2 < t}))) ⁻¹' {0}ᶜ := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_singleton_iff,
      mem_ofPred_eq, mem_compl_iff]
    rw [minOn_lt_iff (φ x) (ξ x) (hb x), toMeasure_eq_zero_iff, ← Ne, toMeasure_ne_zero_iff]
    rfl
  rw [hset]
  refine (((measurable_count_fiber hξ h𝒜) (measurableSet_singleton 0)).inter
    (MeasurableSet.const _)).union ?_
  exact (measurable_count_fiber hξ
    (h𝒜.inter (measurableSet_lt hφ measurable_const)))
    (measurableSet_singleton 0).compl

end Meas

/-! ## The nearest-atom representative of a ball, lexicographic tie-break

This is the manuscripts' selector (N/E, B7(d)): the atom of `ξ` in `B(c, r)` nearest to the
centre `c`; among equally near atoms, the least real part; among those, the least imaginary part.
Downstream edge work (P-EDGEINF / lem:edge) must use this same `rep`. -/

/-- Least distance to the centre of an atom of `ξ` in `B(c, r)`. -/
def repDist (ξ : Conf) (c : ℂ) (r : ℝ) : ℝ := minOn (fun z => dist z c) ξ (Metric.ball c r)

/-- The points of `B(c,r)` at distance `repDist` from the centre. -/
def repNear (ξ : Conf) (c : ℂ) (r : ℝ) : Set ℂ :=
  {z | z ∈ Metric.ball c r ∧ dist z c = repDist ξ c r}

/-- First coordinate: least real part among the nearest atoms. -/
def repRe (ξ : Conf) (c : ℂ) (r : ℝ) : ℝ := minOn Complex.re ξ (repNear ξ c r)

/-- The nearest points with real part `repRe`. -/
def repLine (ξ : Conf) (c : ℂ) (r : ℝ) : Set ℂ := {z | z ∈ repNear ξ c r ∧ z.re = repRe ξ c r}

/-- Second coordinate: least imaginary part among the nearest atoms with real part `repRe`. -/
def repIm (ξ : Conf) (c : ℂ) (r : ℝ) : ℝ := minOn Complex.im ξ (repLine ξ c r)

/-- **The representative**: the atom of `ξ` in `B(c, r)` nearest to `c`, ties broken
lexicographically (least `Re`, then least `Im`). -/
def rep (ξ : Conf) (c : ℂ) (r : ℝ) : ℂ := ⟨repRe ξ c r, repIm ξ c r⟩

/-- **Specification.** If `ξ(B(c,r)) ≠ 0`, `rep ξ c r` is an atom of `ξ` in `B(c,r)`, and for every
atom `w` of `ξ` in `B(c,r)`: either `rep` is strictly nearer to `c`, or equally near and
lexicographically `≤` `w` (first `Re`, then `Im`). -/
theorem rep_spec (ξ : Conf) (c : ℂ) (r : ℝ) (h : ξ.toMeasure (Metric.ball c r) ≠ 0) :
    rep ξ c r ∈ atomsIn ξ (Metric.ball c r) ∧
      ∀ w ∈ atomsIn ξ (Metric.ball c r), dist (rep ξ c r) c < dist w c ∨
        (dist (rep ξ c r) c = dist w c ∧ ((rep ξ c r).re < w.re ∨
          ((rep ξ c r).re = w.re ∧ (rep ξ c r).im ≤ w.im))) := by
  rw [toMeasure_ne_zero_iff] at h
  obtain ⟨z0, hz0, hd0, hmin0⟩ :=
    exists_minOn (fun z => dist z c) ξ Metric.isBounded_ball h
  have hb1 : Bornology.IsBounded (repNear ξ c r) :=
    Metric.isBounded_ball.subset fun z hz => hz.1
  have hne1 : (atomsIn ξ (repNear ξ c r)).Nonempty := ⟨z0, ⟨hz0.1, hd0⟩, hz0.2⟩
  obtain ⟨z1, hz1, hre1, hmin1⟩ := exists_minOn Complex.re ξ hb1 hne1
  have hb2 : Bornology.IsBounded (repLine ξ c r) :=
    hb1.subset fun z hz => hz.1
  have hne2 : (atomsIn ξ (repLine ξ c r)).Nonempty := ⟨z1, ⟨hz1.1, hre1⟩, hz1.2⟩
  obtain ⟨z2, hz2, him2, hmin2⟩ := exists_minOn Complex.im ξ hb2 hne2
  have hrep : rep ξ c r = z2 := Complex.ext hz2.1.2.symm him2.symm
  rw [hrep]
  refine ⟨⟨hz2.1.1.1, hz2.2⟩, fun w hw => ?_⟩
  have hdz : dist z2 c = repDist ξ c r := hz2.1.1.2
  have hrez : z2.re = repRe ξ c r := hz2.1.2
  have hle0 : repDist ξ c r ≤ dist w c := hmin0 w hw
  rcases hle0.lt_or_eq with hlt | heq
  · exact Or.inl (hdz ▸ hlt)
  · refine Or.inr ⟨hdz.trans heq, ?_⟩
    have hwN : w ∈ atomsIn ξ (repNear ξ c r) := ⟨⟨hw.1, heq.symm⟩, hw.2⟩
    have hle1 : repRe ξ c r ≤ w.re := hmin1 w hwN
    rcases hle1.lt_or_eq with hlt1 | heq1
    · exact Or.inl (hrez ▸ hlt1)
    · refine Or.inr ⟨hrez.trans heq1, ?_⟩
      have := hmin2 w ⟨⟨hwN.1, heq1.symm⟩, hw.2⟩
      rw [← him2] at this
      exact this

theorem rep_mem_ball {ξ : Conf} {c : ℂ} {r : ℝ} (h : ξ.toMeasure (Metric.ball c r) ≠ 0) :
    rep ξ c r ∈ Metric.ball c r :=
  (rep_spec ξ c r h).1.1

theorem rep_atom {ξ : Conf} {c : ℂ} {r : ℝ} (h : ξ.toMeasure (Metric.ball c r) ≠ 0) :
    0 < ξ.toMeasure {rep ξ c r} :=
  (rep_spec ξ c r h).1.2

/-- Nearest: no atom of `ξ` in `B(c,r)` is strictly nearer to `c` than `rep`. -/
theorem rep_nearest {ξ : Conf} {c : ℂ} {r : ℝ} (h : ξ.toMeasure (Metric.ball c r) ≠ 0)
    {w : ℂ} (hw : w ∈ atomsIn ξ (Metric.ball c r)) : dist (rep ξ c r) c ≤ dist w c := by
  rcases (rep_spec ξ c r h).2 w hw with h1 | h1
  · exact h1.le
  · exact h1.1.le

/-- The parameter fibre `{z | dist z c < r}` over `(ξ, c, r)`. -/
def ballSet : Set ((Conf × ℂ × ℝ) × ℂ) := {q | dist q.2 q.1.2.1 < q.1.2.2}

theorem measurable_distCentre : Measurable fun q : (Conf × ℂ × ℝ) × ℂ => dist q.2 q.1.2.1 :=
  measurable_snd.dist (measurable_fst.comp (measurable_snd.comp measurable_fst))

theorem measurableSet_ballSet : MeasurableSet ballSet :=
  measurableSet_lt measurable_distCentre (measurable_snd.comp (measurable_snd.comp measurable_fst))

theorem preimage_ballSet (p : Conf × ℂ × ℝ) :
    Prod.mk p ⁻¹' ballSet = Metric.ball p.2.1 p.2.2 := rfl

theorem measurable_repDist : Measurable fun p : Conf × ℂ × ℝ => repDist p.1 p.2.1 p.2.2 := by
  have h := measurable_minOn (X := Conf × ℂ × ℝ) (ξ := Prod.fst)
    (φ := fun p z => dist z p.2.1) measurable_fst measurable_distCentre measurableSet_ballSet
    (fun p => by rw [preimage_ballSet]; exact Metric.isBounded_ball)
  simp only [preimage_ballSet] at h
  exact h

/-- The parameter fibre of `repNear`. -/
def nearSet : Set ((Conf × ℂ × ℝ) × ℂ) :=
  ballSet ∩ {q | dist q.2 q.1.2.1 = repDist q.1.1 q.1.2.1 q.1.2.2}

theorem preimage_nearSet (p : Conf × ℂ × ℝ) :
    Prod.mk p ⁻¹' nearSet = repNear p.1 p.2.1 p.2.2 := rfl

theorem measurableSet_nearSet : MeasurableSet nearSet :=
  measurableSet_ballSet.inter
    (measurableSet_eq_fun measurable_distCentre (measurable_repDist.comp measurable_fst))

theorem measurable_repRe : Measurable fun p : Conf × ℂ × ℝ => repRe p.1 p.2.1 p.2.2 := by
  have h := measurable_minOn (X := Conf × ℂ × ℝ) (ξ := Prod.fst) (φ := fun _ z => z.re)
    measurable_fst (Complex.measurable_re.comp measurable_snd) measurableSet_nearSet
    (fun p => by rw [preimage_nearSet]; exact Metric.isBounded_ball.subset fun z hz => hz.1)
  simp only [preimage_nearSet] at h
  exact h

/-- The parameter fibre of `repLine`. -/
def lineSet : Set ((Conf × ℂ × ℝ) × ℂ) :=
  nearSet ∩ {q | q.2.re = repRe q.1.1 q.1.2.1 q.1.2.2}

theorem preimage_lineSet (p : Conf × ℂ × ℝ) :
    Prod.mk p ⁻¹' lineSet = repLine p.1 p.2.1 p.2.2 := rfl

theorem measurable_repIm : Measurable fun p : Conf × ℂ × ℝ => repIm p.1 p.2.1 p.2.2 := by
  have h𝒜 : MeasurableSet lineSet :=
    measurableSet_nearSet.inter
      (measurableSet_eq_fun (Complex.measurable_re.comp measurable_snd)
        (measurable_repRe.comp measurable_fst))
  have h := measurable_minOn (X := Conf × ℂ × ℝ) (ξ := Prod.fst) (φ := fun _ z => z.im)
    measurable_fst (Complex.measurable_im.comp measurable_snd) h𝒜
    (fun p => by rw [preimage_lineSet]; exact Metric.isBounded_ball.subset fun z hz => hz.1.1)
  simp only [preimage_lineSet] at h
  exact h

/-- **Joint measurability** of the representative in `(ξ, c, r)`. -/
theorem measurable_rep : Measurable fun p : Conf × ℂ × ℝ => rep p.1 p.2.1 p.2.2 := by
  have h : (fun p : Conf × ℂ × ℝ => rep p.1 p.2.1 p.2.2) = fun p =>
      ((repRe p.1 p.2.1 p.2.2 : ℝ) : ℂ) + ((repIm p.1 p.2.1 p.2.2 : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      simp [rep]
    · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      simp [rep]
  rw [h]
  exact (Complex.measurable_ofReal.comp measurable_repRe).add
    ((Complex.measurable_ofReal.comp measurable_repIm).mul_const _)

theorem measurable_rep_of {Y : Type*} [MeasurableSpace Y] {ξ : Y → Conf} {c : Y → ℂ}
    {r : Y → ℝ} (hξ : Measurable ξ) (hc : Measurable c) (hr : Measurable r) :
    Measurable fun y => rep (ξ y) (c y) (r y) := by
  exact measurable_rep.comp (f := fun y => ((ξ y, c y, r y) : Conf × ℂ × ℝ))
    (hξ.prodMk (hc.prodMk hr))

/-! ## Site representatives -/

/-- The representative of the occupancy disk `BadFin.disk L i 0 = B(L i, L/5)`. -/
def siteRep (L : ℝ) (i : ℤ × ℤ) (ξ : Conf) : ℂ := rep ξ (BadFin.diskC L i 0) (L / 5)

theorem measurable_siteRep (L : ℝ) (i : ℤ × ℤ) : Measurable (siteRep L i) :=
  measurable_rep_of measurable_id measurable_const measurable_const

/-- Joint measurability in the configuration and the (countable, discrete) site. -/
theorem measurable_siteRep_uncurry (L : ℝ) :
    Measurable fun p : Conf × (ℤ × ℤ) => siteRep L p.2 p.1 :=
  measurable_from_prod_countable_left fun i => measurable_siteRep L i

/-- For measurable `H : ℂ × Conf → β`, both `ξ ↦ H (rep, ξ)` and
`ξ ↦ H (rep, ξ − δ_rep)` are measurable (the latter via `eraseAt`). -/
theorem measurable_comp_siteRep {β : Type*} [MeasurableSpace β] {H : ℂ × Conf → β}
    (hH : Measurable H) (L : ℝ) (i : ℤ × ℤ) :
    Measurable (fun ξ => H (siteRep L i ξ, ξ)) ∧
      Measurable (fun ξ => H (siteRep L i ξ, eraseAt ξ (siteRep L i ξ))) := by
  have h1 : Measurable fun ξ : Conf => (siteRep L i ξ, ξ) :=
    (measurable_siteRep L i).prodMk measurable_id
  exact ⟨hH.comp h1, hH.comp ((measurable_fst.comp h1).prodMk (measurable_eraseAt.comp h1))⟩

theorem disk_zero_eq_ball (L : ℝ) (i : ℤ × ℤ) :
    BadFin.disk L i 0 = Metric.ball (BadFin.diskC L i 0) (L / 5) := rfl

/-- Not `occBad` ⇒ the representative is an atom in the disk `D_i = disk L i 0`. -/
theorem siteRep_mem_of_not_occBad {L : ℝ} {i : ℤ × ℤ} {ξ : Conf} (h : ξ ∉ occBad L i) :
    siteRep L i ξ ∈ BadFin.disk L i 0 ∧ 0 < ξ.toMeasure {siteRep L i ξ} := by
  have h0 : ξ.toMeasure (Metric.ball (BadFin.diskC L i 0) (L / 5)) ≠ 0 :=
    fun h0 => h ⟨0, h0⟩
  exact ⟨rep_mem_ball h0, rep_atom h0⟩

/-- Good site (not `bad`) ⇒ the representative is an atom in `D_i`. -/
theorem siteRep_mem_of_not_bad {L M d : ℝ} {i : ℤ × ℤ} {ξ : Conf} (h : ξ ∉ bad L M d i) :
    siteRep L i ξ ∈ BadFin.disk L i 0 ∧ 0 < ξ.toMeasure {siteRep L i ξ} :=
  siteRep_mem_of_not_occBad fun h' => h (Or.inl (Or.inl h'))

/-! ## The centred `q0` instance -/

/-- The representative of the good site `v` of the `n`-square (centred placement, `L = parL q0`). -/
def repQ0 (n : ℕ) (ξ : Conf) (v : Box n) : ℂ := siteRep (Place.parL q0) (Place.ιc n v) ξ

theorem parL_q0_pos : 0 < Place.parL q0 :=
  lt_of_lt_of_le one_pos (Place.par_spec q0_pos q0_lt_one).1

theorem mem_goodAt_iff {Ω : Type*} {n : ℕ} (B : Box n → Set Ω) (ω : Ω) (v : Box n) :
    v ∈ GoodAt B ω ↔ ω ∉ B v := by
  simp [GoodAt]

/-- **`hp` of `Endpoint.hend_of_placed`** for `Bad := badQ0` (every `n`, every `ω`). -/
theorem hp_q0 : ∀ n, ∀ ω, ∀ v ∈ GoodAt (badQ0 n) ω,
    repQ0 n ω v ∈ BadFin.disk (Place.parL q0) (Place.ιc n v) 0 :=
  fun _n ω v hv => (siteRep_mem_of_not_bad ((mem_goodAt_iff _ ω v).1 hv)).1

/-- The site functions `F = Re(rep) + G`. -/
def Fq0 (G : ∀ n, Conf → Box n → ℝ) (n : ℕ) (ω : Conf) (v : Box n) : ℝ :=
  (repQ0 n ω v).re + G n ω v

/-- **`hend` for the `q0` family**, threshold `endpointN0 (parL q0) M`. -/
theorem hend_q0 (M : ℝ) (hM : 0 ≤ M) (G : ∀ n, Conf → Box n → ℝ)
    (hG : ∀ n, Endpoint.endpointN0 (Place.parL q0) M ≤ n → ∀ ω, ∀ v ∈ GoodAt (badQ0 n) ω,
      |G n ω v| ≤ M) :
    ∀ n, Endpoint.endpointN0 (Place.parL q0) M ≤ n → ∀ ω (Q : DisjointPaths
      ((grid4 n).induce (↑(GoodAt (badQ0 n) ω) : Set (Box n)))
      (colL (GoodAt (badQ0 n) ω)) (colR (GoodAt (badQ0 n) ω)) (n / 4)), ∀ i,
      (n : ℝ) * Place.parL q0 / 2 ≤ |Fq0 G n ω (Q.t i).1 - Fq0 G n ω (Q.s i).1| :=
  Endpoint.hend_of_placed badQ0 (Place.parL q0) M parL_q0_pos hM repQ0 G (Fq0 G)
    (fun n _ => hp_q0 n) hG (fun _ _ _ _ _ => rfl)

/-- The good base: both endpoints of the edge are good. -/
def GBq0 (n : ℕ) (ω : Conf) (ed : Box n × Box n) : Prop :=
  ed.1 ∈ GoodAt (badQ0 n) ω ∧ ed.2 ∈ GoodAt (badQ0 n) ω

/-- **`hGB`** (any threshold). -/
theorem hGB_q0 (n0 : ℕ) : ∀ n, n0 ≤ n → ∀ ω, ∀ ed ∈ EN n, ed.1 ∈ GoodAt (badQ0 n) ω →
    ed.2 ∈ GoodAt (badQ0 n) ω → GBq0 n ω ed :=
  fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩

theorem measurableSet_GBq0 (n : ℕ) (ed : Box n × Box n) : MeasurableSet {ω | GBq0 n ω ed} := by
  have h : {ω | GBq0 n ω ed} = (badQ0 n ed.1)ᶜ ∩ (badQ0 n ed.2)ᶜ := by
    ext ω
    simp [GBq0, mem_goodAt_iff]
  rw [h]
  exact (measurableSet_bad _ _ _ _).compl.inter (measurableSet_bad _ _ _ _).compl

theorem measurable_Fq0 (G : ∀ n, Conf → Box n → ℝ) (hGm : ∀ n v, Measurable fun ω => G n ω v)
    (n : ℕ) (v : Box n) : Measurable fun ω => Fq0 G n ω v :=
  (Complex.measurable_re.comp (measurable_siteRep _ _)).add (hGm n v)

open Classical in
/-- Generic: the edge integrand of `coercive_link` is measurable. -/
theorem measurable_edgeTerm {Ω : Type*} [MeasurableSpace Ω] (GB : Ω → Prop)
    (hGB : MeasurableSet {ω | GB ω}) (F1 F2 : Ω → ℝ) (h1 : Measurable F1) (h2 : Measurable F2) :
    Measurable fun ω => ENNReal.ofReal (if GB ω then (F2 ω - F1 ω) ^ 2 else 0) :=
  ENNReal.measurable_ofReal.comp (Measurable.ite hGB ((h2.sub h1).pow_const 2) measurable_const)

open Classical in
/-- **`hmeas`** for the `q0` family (any threshold), given measurability of each `G n · v`. -/
theorem hmeas_q0 (G : ∀ n, Conf → Box n → ℝ) (hGm : ∀ n v, Measurable fun ω => G n ω v)
    (n0 : ℕ) : ∀ n, n0 ≤ n → ∀ ed ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GBq0 n ω ed then (Fq0 G n ω ed.2 - Fq0 G n ω ed.1) ^ 2 else 0) :=
  fun n _ ed _ => measurable_edgeTerm _ (measurableSet_GBq0 n ed) _ _
    (measurable_Fq0 G hGm n ed.1) (measurable_Fq0 G hGm n ed.2)

open Classical in
/-- **`coercive_link` at the Ginibre `q0` family with `hB, hFail, hGB, hend, hmeas` discharged.**
Remaining: the normalisation data and guard, `|G| ≤ M` on good sites, measurability of `G`, and
the per-edge Campbell bound `hcamp`.  No lower bound is asserted unconditionally. -/
theorem coercive_link_q0 (M : ℝ) (hM : 0 ≤ M) (G : ∀ n, Conf → Box n → ℝ)
    (hGm : ∀ n v, Measurable fun ω => G n ω v)
    (hG : ∀ n, Endpoint.endpointN0 (Place.parL q0) M ≤ n → ∀ ω, ∀ v ∈ GoodAt (badQ0 n) ω,
      |G n ω v| ≤ M)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {κ : Kinematics Ω Ωs} {psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞}
    {ν : Measure Ω} {νs : Measure Ωs} [SFinite ν]
    (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    {Γ : Measure (ℂ × Ω)} (hmap : Measurable (shiftMap κ))
    (hprod : ProductFormula κ Γ (ENNReal.ofReal (1 / Real.pi)) ν) (hmark : MarkingId ν νs psum)
    (hmD : Measurable (κ.D g)) (hmg : Measurable fun p => ‖κ.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖κ.grad g p‖ₑ ^ 2))
    (e a : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hQ : action ν νs e (κ.trialOf g) ≠ ⊤)
    (hcamp : ∀ n, Endpoint.endpointN0 (Place.parL q0) M ≤ n → ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GBq0 n ω ed then (Fq0 G n ω ed.2 - Fq0 G n ω ed.1) ^ 2 else 0)
        ∂(ginInf : Measure Conf) ≤
        ENNReal.ofReal C * ∫⁻ q in Metric.ball a (4 * Place.parL q0) ×ˢ (Set.univ : Set Ω),
          labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ) :
    1 ≤ 8192 * C * (action ν νs e (κ.trialOf g)).toReal :=
  coercive_link (Ωn := fun _ => Conf) (fun _ => (ginInf : Measure Conf)) badQ0 hB_q0 hFail_q0
    (Fq0 G) GBq0 H hg hmap hprod hmark hmD hmg hmP e a (Place.parL q0) C parL_q0_pos hC hQ
    (Endpoint.endpointN0 (Place.parL q0) M) (Endpoint.endpointN0_ge _ _)
    (hGB_q0 _) (hend_q0 M hM G hG) (hmeas_q0 G hGm _) hcamp

end

end Ginibre.Limit.RepSel
