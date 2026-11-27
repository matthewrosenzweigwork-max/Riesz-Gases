import Ginibre.Graph.Menger
import Ginibre.Graph.Grid
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
















open SimpleGraph Relation

namespace Ginibre.Graph

section Core

/-- A chain inside `S` along `G` lifts to a walk of `G.induce T` (`S ⊆ T`) all of whose support
vertices lie in `S`. -/
theorem walk_of_conn {V : Type*} (G : SimpleGraph V) (S T : Set V) (hST : S ⊆ T) (p : V)
    (hp : p ∈ S) (q : V) (h : ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) p q) :
    ∀ hq : q ∈ S, ∃ w : (G.induce T).Walk ⟨p, hST hp⟩ ⟨q, hST hq⟩, ∀ x ∈ w.support, x.1 ∈ S := by
  induction h with
  | refl => intro hq; exact ⟨Walk.nil, by simpa using hp⟩
  | tail hab hbc ih =>
    rename_i b c
    intro hc
    obtain ⟨w, hw⟩ := ih hbc.1
    refine ⟨w.concat (show (G.induce T).Adj ⟨b, hST hbc.1⟩ ⟨c, hST hc⟩ from hbc.2.2), ?_⟩
    intro x hx
    rw [Walk.support_concat, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hw x hx
    · rw [List.mem_singleton] at hx; rw [hx]; exact hc


open Classical in
/-- Good sites of the left column, as vertices of the induced graph. -/
noncomputable def colL {n : ℕ} (Good : Finset (Box n)) : Finset ↥(↑Good : Set (Box n)) :=
  Finset.univ.filter (fun v => v.1.1.val = 0)

open Classical in
/-- Good sites of the right column, as vertices of the induced graph. -/
noncomputable def colR {n : ℕ} (Good : Finset (Box n)) : Finset ↥(↑Good : Set (Box n)) :=
  Finset.univ.filter (fun v => v.1.1.val = n - 1)

theorem mem_colL {n : ℕ} (Good : Finset (Box n)) (v : ↥(↑Good : Set (Box n))) :
    v ∈ colL Good ↔ v.1.1.val = 0 := by
  classical
  simp [colL]

theorem mem_colR {n : ℕ} (Good : Finset (Box n)) (v : ↥(↑Good : Set (Box n))) :
    v ∈ colR Good ↔ v.1.1.val = n - 1 := by
  classical
  simp [colR]

/-- A top-bottom king path (barrier) with at most `k - 1` good vertices: `l` distinct sites,
consecutive ones king-adjacent, from row `0` to row `n - 1`, with `l + 1 ≤ #bad + k`
(no subtraction). -/
structure Barrier (n : ℕ) (Good : Finset (Box n)) (k : ℕ) where
  l : ℕ
  hl : 0 < l
  f : Fin l → Box n
  inj : Function.Injective f
  adj : ∀ (i : ℕ) (h : i + 1 < l), (grid8 n).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩)
  start : (f ⟨0, hl⟩).2.val = 0
  stop : (f ⟨l - 1, by omega⟩).2.val = n - 1
  len : n ≤ l
  bad : l + 1 ≤ (Finset.univ.filter (fun i => f i ∉ Good)).card + k

/-- **Deterministic core of `lem:paths`** (spec `paths_core`). If there are no `k` pairwise
vertex-disjoint left-right nearest-neighbour paths of good sites, there is a top-bottom king path
all of whose vertices except at most `k - 1` good ones are bad. -/
theorem paths_core (n k : ℕ) (hn : 0 < n) (_hk : 1 ≤ k) (Good : Finset (Box n)) :
    Nonempty (DisjointPaths ((grid4 n).induce (↑Good : Set (Box n))) (colL Good) (colR Good) k)
      ∨ Nonempty (Barrier n Good k) := by
  classical
  by_cases hP : Nonempty (DisjointPaths ((grid4 n).induce (↑Good : Set (Box n)))
      (colL Good) (colR Good) k)
  · exact Or.inl hP
  right
  have hsep : ∃ X : Finset ↥(↑Good : Set (Box n)),
      Separates ((grid4 n).induce (↑Good : Set (Box n))) (colL Good) (colR Good) X ∧ X.card < k := by
    by_contra hcon
    apply hP
    refine menger_hard _ _ _ k (fun X hX => ?_)
    by_contra hlt
    exact hcon ⟨X, hX, not_le.1 hlt⟩
  obtain ⟨X, hXsep, hXcard⟩ := hsep
  let Xv : Finset (Box n) := X.map (Function.Embedding.subtype _)
  have hXv : Xv.card = X.card := Finset.card_map _
  let O : Set (Box n) := {p | p ∈ Good ∧ p ∉ Xv}
  have hOG : O ⊆ ↑Good := fun p hp => hp.1
  have hnoLR : ¬ LR n O := by
    rintro ⟨p, q, hp, hq, hp0, hq0, hconn⟩
    obtain ⟨w, hw⟩ := walk_of_conn (grid4 n) O ↑Good hOG p hp q hconn hq
    obtain ⟨x, hxs, hxX⟩ := hXsep ⟨p, hOG hp⟩ ⟨q, hOG hq⟩ w ((mem_colL Good _).2 hp0)
      ((mem_colR Good _).2 hq0)
    have h1 := hw x hxs
    apply h1.2
    exact Finset.mem_map.2 ⟨x, hxX, rfl⟩
  have hTB : TB8 n Oᶜ := (hex_dual n hn O).resolve_left hnoLR
  obtain ⟨p, q, hp, hq, hp0, hq0, hconn⟩ := hTB
  obtain ⟨w, -⟩ := walk_of_conn (grid8 n) Oᶜ Oᶜ (subset_refl _) p hp q hconn hq
  let P := w.bypass
  have hPpath : P.IsPath := w.bypass_isPath
  let l := P.length + 1
  let f : Fin l → Box n := fun i => (P.getVert i.1).1
  have hrow : ∀ i, i ≤ P.length → ((P.getVert i).1.2 : ℕ) ≤ i := by
    intro i
    induction i with
    | zero => intro _; simp [P, hp0]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hadj : (grid8 n).Adj (P.getVert i).1 (P.getVert (i + 1)).1 :=
        P.adj_getVert_succ (by omega)
      obtain ⟨-, -, h3⟩ := hadj
      rw [abs_le] at h3
      omega
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : P.getVert i.1 = P.getVert j.1 := Subtype.ext hij
    have hi := i.2
    have hj := j.2
    exact Fin.ext (hPpath.getVert_injOn (show i.1 ≤ P.length by change i.1 < P.length + 1 at hi; omega)
      (show j.1 ≤ P.length by change j.1 < P.length + 1 at hj; omega) h1)
  have hlen : n ≤ l := by
    have h1 := hrow P.length le_rfl
    have h2 : (P.getVert P.length).1 = q := by simp [P]
    rw [h2] at h1
    omega
  have hgood : (Finset.univ.filter (fun i : Fin l => f i ∈ Good)).card ≤ X.card := by
    rw [← hXv, ← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [Finset.mem_filter] at hi
    have h2 : f i ∈ Oᶜ := (P.getVert i.1).2
    by_contra hnot
    exact h2 ⟨hi.2, hnot⟩
  refine ⟨{ l := l, hl := by omega, f := f, inj := hinj, adj := ?_, start := ?_, stop := ?_,
            len := hlen, bad := ?_ }⟩
  · intro i h
    change i + 1 < P.length + 1 at h
    have hi : i < P.length := by omega
    exact P.adj_getVert_succ hi
  · simp [f, P, hp0]
  · have : l - 1 = P.length := by omega
    simp [f, P, this, hq0]
  · have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
      (fun i => f i ∈ Good)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

end Core

section Count

open Classical in
/-- Top-bottom king paths with `l` vertices: injective, consecutive sites king-adjacent, start in
row `0`, end in row `n - 1`. -/
noncomputable def Paths8 (n l : ℕ) : Finset (Fin l → Box n) :=
  Finset.univ.filter (fun f => Function.Injective f ∧
    (∀ (i : ℕ) (h : i + 1 < l), (grid8 n).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩)) ∧
    (∀ h : 0 < l, (f ⟨0, h⟩).2.val = 0) ∧
    (∀ h : 0 < l, (f ⟨l - 1, by omega⟩).2.val = n - 1))

/-- The eight king steps. -/
def dirs : Fin 8 → ℤ × ℤ := ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

/-- Index of a king step (junk value `0` outside the table). -/
def dirIdx (v : ℤ × ℤ) : Fin 8 :=
  if v = (1, 0) then 0 else if v = (1, 1) then 1 else if v = (0, 1) then 2
  else if v = (-1, 1) then 3 else if v = (-1, 0) then 4 else if v = (-1, -1) then 5
  else if v = (0, -1) then 6 else 7

theorem dirs_dirIdx (v : ℤ × ℤ) (h1 : -1 ≤ v.1 ∧ v.1 ≤ 1) (h2 : -1 ≤ v.2 ∧ v.2 ≤ 1)
    (h0 : v ≠ (0, 0)) : dirs (dirIdx v) = v := by
  obtain ⟨a, b⟩ := v
  simp only at h1 h2
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl h0 | decide

theorem emb_injective {n : ℕ} : Function.Injective (emb (n := n)) := by
  intro a b h
  simp only [emb, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by exact_mod_cast h.1)) (Fin.ext (by exact_mod_cast h.2))

/-- Position of the `i`-th vertex in `ℤ²` (junk for `i ≥ l`). -/
def pos {n l : ℕ} (f : Fin l → Box n) (i : ℕ) : ℤ × ℤ :=
  if h : i < l then emb (f ⟨i, h⟩) else (0, 0)

theorem pos_of_lt {n l : ℕ} (f : Fin l → Box n) {i : ℕ} (h : i < l) : pos f i = emb (f ⟨i, h⟩) := by
  simp [pos, h]

theorem step_dirs {n l : ℕ} (f : Fin l → Box n)
    (hadj : ∀ (i : ℕ) (h : i + 1 < l), (grid8 n).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩))
    {i : ℕ} (h : i + 1 < l) : dirs (dirIdx (pos f (i + 1) - pos f i)) = pos f (i + 1) - pos f i := by
  have hl : i < l := by omega
  obtain ⟨hne, hx, hy⟩ := hadj i h
  rw [pos_of_lt f h, pos_of_lt f hl]
  apply dirs_dirIdx
  · simp only [emb, Prod.fst_sub]; rw [abs_le] at hx; omega
  · simp only [emb, Prod.snd_sub]; rw [abs_le] at hy; omega
  · intro h0
    apply hne
    apply emb_injective
    have : emb (f ⟨i + 1, h⟩) = emb (f ⟨i, hl⟩) := sub_eq_zero.1 h0
    exact this.symm

/-- **Counting**: there are at most `n · 8^(l-1)` top-bottom king paths with `l` vertices. -/
theorem card_paths8_le (n l : ℕ) (hl : 0 < l) : (Paths8 n l).card ≤ n * 8 ^ (l - 1) := by
  classical
  let Φ : (Fin l → Box n) → Fin n × (Fin (l - 1) → Fin 8) := fun f =>
    ((f ⟨0, hl⟩).1, fun i => dirIdx (pos f (i.1 + 1) - pos f i.1))
  have hinj : Set.InjOn Φ ↑(Paths8 n l) := by
    intro f hf g hg hfg
    simp only [Paths8, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
    obtain ⟨-, hfa, hfs, -⟩ := hf
    obtain ⟨-, hga, hgs, -⟩ := hg
    have hc : (f ⟨0, hl⟩).1 = (g ⟨0, hl⟩).1 := by
      have := congrArg Prod.fst hfg
      simpa [Φ] using this
    have hr : (f ⟨0, hl⟩).2 = (g ⟨0, hl⟩).2 := Fin.ext (by rw [hfs hl, hgs hl])
    have h0 : f ⟨0, hl⟩ = g ⟨0, hl⟩ := Prod.ext hc hr
    have hstep : ∀ i, i + 1 < l → pos f (i + 1) - pos f i = pos g (i + 1) - pos g i := by
      intro i hi
      have h1 := step_dirs f hfa hi
      have h2 := step_dirs g hga hi
      have h3 : dirIdx (pos f (i + 1) - pos f i) = dirIdx (pos g (i + 1) - pos g i) :=
        by
          have := congrFun (congrArg Prod.snd hfg) ⟨i, by omega⟩
          simpa [Φ] using this
      rw [← h1, ← h2, h3]
    have hall : ∀ i, i < l → pos f i = pos g i := by
      intro i
      induction i with
      | zero => intro _; rw [pos_of_lt f hl, pos_of_lt g hl, h0]
      | succ i ih =>
        intro hi
        have := hstep i hi
        have h4 := ih (by omega)
        have h5 : pos f (i + 1) = pos f i + (pos f (i + 1) - pos f i) := by abel
        have h6 : pos g (i + 1) = pos g i + (pos g (i + 1) - pos g i) := by abel
        rw [h5, h6, this, h4]
    funext i
    have := hall i.1 i.2
    rw [pos_of_lt f i.2, pos_of_lt g i.2] at this
    exact emb_injective this
  calc (Paths8 n l).card ≤ (Finset.univ : Finset (Fin n × (Fin (l - 1) → Fin 8))).card :=
        Finset.card_le_card_of_injOn Φ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = n * 8 ^ (l - 1) := by simp

end Count

section Union

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The good sites at the sample point `ω`: those `v` with `ω ∉ Bad v`. -/
noncomputable def GoodAt {n : ℕ} (Bad : Box n → Set Ω) (ω : Ω) : Finset (Box n) :=
  Finset.univ.filter (fun v => ω ∉ Bad v)

/-- The failure event: fewer than `k` vertex-disjoint left-right good nearest-neighbour paths. -/
def Fail {n : ℕ} (k : ℕ) (Bad : Box n → Set Ω) : Set Ω :=
  {ω | ¬ Nonempty (DisjointPaths ((grid4 n).induce (↑(GoodAt Bad ω) : Set (Box n)))
      (colL (GoodAt Bad ω)) (colR (GoodAt Bad ω)) k)}

/-- The explicit hypothesis on the measure: `P(all sites of I bad) ≤ q^|I|` for every finite `I`. -/
def HBad {n : ℕ} (P : Measure Ω) (Bad : Box n → Set Ω) (q : ℝ) : Prop :=
  ∀ I : Finset (Box n), P (⋂ v ∈ I, Bad v) ≤ ENNReal.ofReal (q ^ I.card)

/-- Index sets of originally bad sites of a barrier with `l` vertices. -/
noncomputable def idxSet {n : ℕ} (k l : ℕ) (f : Fin l → Box n) : Finset (Finset (Box n)) := by
  classical
  exact (Finset.univ.image f).powerset.filter (fun I => l + 1 ≤ I.card + k)

theorem card_idxSet_le {n : ℕ} (k l : ℕ) (f : Fin l → Box n) : (idxSet k l f).card ≤ 2 ^ l := by
  classical
  unfold idxSet
  calc _ ≤ ((Finset.univ.image f).powerset).card := Finset.card_filter_le _ _
    _ = 2 ^ (Finset.univ.image f).card := Finset.card_powerset _
    _ ≤ 2 ^ l := by
      apply Nat.pow_le_pow_right (by norm_num)
      calc _ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_image_le
        _ = l := by simp

omit [MeasurableSpace Ω] in
/-- Containment (deterministic): failure forces a barrier path `f` and a set `I` of at least
`l + 1 - k` of its sites, all bad. -/
theorem fail_subset {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (Bad : Box n → Set Ω) :
    Fail k Bad ⊆ ⋃ l ∈ Finset.Ico n (n ^ 2 + 1), ⋃ f ∈ Paths8 n l,
      ⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v := by
  classical
  intro ω hω
  rcases paths_core n k hn hk (GoodAt Bad ω) with h | ⟨⟨b⟩⟩
  · exact absurd h hω
  have hl : b.l ∈ Finset.Ico n (n ^ 2 + 1) := by
    rw [Finset.mem_Ico]
    refine ⟨b.len, ?_⟩
    have := Fintype.card_le_of_injective b.f b.inj
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    nlinarith
  have hf : b.f ∈ Paths8 n b.l := by
    simp only [Paths8, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b.inj, b.adj, fun _ => b.start, fun _ => b.stop⟩
  refine Set.mem_iUnion₂.2 ⟨b.l, hl, Set.mem_iUnion₂.2 ⟨b.f, hf, Set.mem_iUnion₂.2
    ⟨(Finset.univ.filter (fun i => b.f i ∉ GoodAt Bad ω)).image b.f, ?_, ?_⟩⟩⟩
  · unfold idxSet
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.image_subset_image (Finset.filter_subset _ _), ?_⟩
    rw [Finset.card_image_of_injective _ b.inj]
    exact b.bad
  · refine Set.mem_iInter₂.2 ?_
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_filter] at hi
    by_contra hω'
    apply hi.2
    unfold GoodAt
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hω'⟩

theorem sum_const_ofReal {α : Type*} (s : Finset α) (c : ℝ) :
    ∑ _ ∈ s, ENNReal.ofReal c = ENNReal.ofReal (s.card * c) := by
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Finite union bound, with the exponent `(ℓ + 1) - k` (truncated subtraction) and the subset
condition `ℓ + 1 ≤ |I| + k`. -/
theorem fail_measure_le {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (Bad : Box n → Set Ω)
    (P : Measure Ω) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : HBad P Bad q) :
    P (Fail k Bad) ≤ ENNReal.ofReal
      (∑ l ∈ Finset.Ico n (n ^ 2 + 1), (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k)) := by
  classical
  have hlevel : ∀ l ∈ Finset.Ico n (n ^ 2 + 1),
      P (⋃ f ∈ Paths8 n l, ⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v) ≤
        ENNReal.ofReal ((n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k)) := by
    intro l hl
    have hl1 : 0 < l := by have := (Finset.mem_Ico.1 hl).1; omega
    have hI : ∀ f ∈ Paths8 n l, P (⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v) ≤
        ENNReal.ofReal ((2 ^ l : ℝ) * q ^ ((l + 1) - k)) := by
      intro f _
      calc P (⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v)
          ≤ ∑ I ∈ idxSet k l f, P (⋂ v ∈ I, Bad v) := measure_biUnion_finset_le _ _
        _ ≤ ∑ I ∈ idxSet k l f, ENNReal.ofReal (q ^ ((l + 1) - k)) := by
            apply Finset.sum_le_sum
            intro I hI
            refine (hB I).trans (ENNReal.ofReal_le_ofReal ?_)
            have : l + 1 ≤ I.card + k := by
              unfold idxSet at hI; exact (Finset.mem_filter.1 hI).2
            exact pow_le_pow_of_le_one hq0 hq1 (by omega)
        _ = ENNReal.ofReal ((idxSet k l f).card * q ^ ((l + 1) - k)) := sum_const_ofReal _ _
        _ ≤ ENNReal.ofReal ((2 ^ l : ℝ) * q ^ ((l + 1) - k)) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : ((idxSet k l f).card : ℝ) ≤ 2 ^ l := by exact_mod_cast card_idxSet_le k l f
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 _)
    calc P (⋃ f ∈ Paths8 n l, ⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v)
        ≤ ∑ f ∈ Paths8 n l, P (⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v) := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Paths8 n l, ENNReal.ofReal ((2 ^ l : ℝ) * q ^ ((l + 1) - k)) :=
          Finset.sum_le_sum hI
      _ = ENNReal.ofReal ((Paths8 n l).card * ((2 ^ l : ℝ) * q ^ ((l + 1) - k))) :=
          sum_const_ofReal _ _
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : ((Paths8 n l).card : ℝ) ≤ n * 8 ^ (l - 1) := by
            exact_mod_cast card_paths8_le n l hl1
          calc _ ≤ (n * 8 ^ (l - 1) : ℝ) * ((2 ^ l : ℝ) * q ^ ((l + 1) - k)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
  calc P (Fail k Bad)
      ≤ P (⋃ l ∈ Finset.Ico n (n ^ 2 + 1), ⋃ f ∈ Paths8 n l, ⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v) :=
        measure_mono (fail_subset hn k hk Bad)
    _ ≤ ∑ l ∈ Finset.Ico n (n ^ 2 + 1),
          P (⋃ f ∈ Paths8 n l, ⋃ I ∈ idxSet k l f, ⋂ v ∈ I, Bad v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.Ico n (n ^ 2 + 1),
          ENNReal.ofReal ((n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k)) :=
        Finset.sum_le_sum hlevel
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro l _
        positivity

end Union

section Real

theorem geom_Ico_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m N : ℕ) :
    ∑ i ∈ Finset.Ico m N, x ^ i ≤ x ^ m / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1]
  by_cases hmN : m ≤ N
  · have := geom_sum_Ico (x := x) (ne_of_lt hx1) hmN
    rw [this]
    have h2 : x - 1 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
    have : 0 ≤ x ^ N := pow_nonneg hx0 _
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp
    exact pow_nonneg hx0 _

theorem real_bound (n k : ℕ) (hn : 0 < n) (hkn : (k : ℝ) ≤ n / 4) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : 16 * q < 1) :
    ∑ l ∈ Finset.Ico n (n ^ 2 + 1), (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k) ≤
      n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q) := by
  have hk' : k ≤ n := by
    have : (k : ℝ) ≤ n := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact_mod_cast this
  have h1q : 0 < 1 - 16 * q := by linarith
  rcases hq0.eq_or_lt with h0 | hq
  · subst h0
    have : ∀ l ∈ Finset.Ico n (n ^ 2 + 1), (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * (0 : ℝ) ^ ((l + 1) - k) = 0 := by
      intro l hl
      have := (Finset.mem_Ico.1 hl).1
      rw [zero_pow (by omega)]; simp
    rw [Finset.sum_congr rfl this]
    simp [Real.zero_rpow, hn.ne']
  have hq1' : q ≤ 1 := by linarith
  have hterm : ∀ l ∈ Finset.Ico n (n ^ 2 + 1),
      (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k) ≤ (n / q ^ ((n : ℝ) / 4)) * (16 * q) ^ l := by
    intro l hl
    have hln := (Finset.mem_Ico.1 hl).1
    have hqn : 0 < q ^ ((n : ℝ) / 4) := Real.rpow_pos_of_pos hq _
    have h8 : (8 : ℝ) ^ (l - 1) * 2 ^ l ≤ 16 ^ l := by
      calc (8 : ℝ) ^ (l - 1) * 2 ^ l ≤ 8 ^ l * 2 ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ = 16 ^ l := by rw [← mul_pow]; norm_num
    have hq_pow : q ^ ((l + 1) - k) * q ^ ((n : ℝ) / 4) ≤ q ^ l := by
      have e1 : q ^ ((l + 1) - k) = q ^ ((((l + 1) - k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      have e2 : q ^ l = q ^ ((l : ℝ)) := (Real.rpow_natCast _ _).symm
      rw [e1, e2, ← Real.rpow_add hq]
      apply Real.rpow_le_rpow_of_exponent_ge hq hq1'
      have : (((l + 1) - k : ℕ) : ℝ) = l + 1 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; linarith
    rw [← mul_div_right_comm, le_div_iff₀ hqn]
    calc (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k) * q ^ ((n : ℝ) / 4)
        = n * ((8 : ℝ) ^ (l - 1) * 2 ^ l) * (q ^ ((l + 1) - k) * q ^ ((n : ℝ) / 4)) := by ring
      _ ≤ n * 16 ^ l * q ^ l := by
          gcongr
      _ = n * (16 * q) ^ l := by rw [mul_pow]; ring
  have hsum : ∑ l ∈ Finset.Ico n (n ^ 2 + 1), (n * 8 ^ (l - 1) : ℝ) * 2 ^ l * q ^ ((l + 1) - k)
      ≤ ∑ l ∈ Finset.Ico n (n ^ 2 + 1), (n / q ^ ((n : ℝ) / 4)) * (16 * q) ^ l :=
    Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeom := geom_Ico_le (16 * q) (by positivity) hq1 n (n ^ 2 + 1)
  have hqn : 0 < q ^ ((n : ℝ) / 4) := Real.rpow_pos_of_pos hq _
  have key : (16 * q) ^ n = (16 * q ^ ((3 : ℝ) / 4)) ^ n * q ^ ((n : ℝ) / 4) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (q ^ ((3 : ℝ) / 4)) n, ← Real.rpow_mul hq.le,
      mul_assoc, ← Real.rpow_add hq, ← Real.rpow_natCast q n]
    congr 2
    ring
  calc _ ≤ (n / q ^ ((n : ℝ) / 4)) * ∑ l ∈ Finset.Ico n (n ^ 2 + 1), (16 * q) ^ l := hsum
    _ ≤ (n / q ^ ((n : ℝ) / 4)) * ((16 * q) ^ n / (1 - 16 * q)) := by
        gcongr
    _ = n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q) := by
        rw [key]
        field_simp

end Real

section Final

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- With `k = 0` there is always the empty family of paths, so the failure event is empty. -/
theorem fail_zero {n : ℕ} (Bad : Box n → Set Ω) : Fail 0 Bad = ∅ := by
  ext ω
  simp only [Fail, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact ⟨{ s := Fin.elim0, t := Fin.elim0, w := fun i => Fin.elim0 i,
           isPath := fun i => Fin.elim0 i, hs := fun i => Fin.elim0 i, ht := fun i => Fin.elim0 i,
           disj := fun i => Fin.elim0 i }⟩

/-- **Abstract union bound for `lem:paths`.** Let `P` be any measure on `Ω` and `Bad v ⊆ Ω` the
events "site `v` of the `n × n` square is bad", with the explicit hypothesis
`HBad P Bad q`: `P(⋂_{v ∈ I} Bad v) ≤ q^{|I|}` for every finite set `I` of sites. If `0 ≤ q` and
`16 q < 1`, then
`P(fewer than ⌊n/4⌋ vertex-disjoint left-right good paths) ≤ n (16 q^{3/4})^n / (1 - 16 q)`. -/
theorem paths_union_bound (n : ℕ) (Bad : Box n → Set Ω) (P : Measure Ω) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : 16 * q < 1) (hB : HBad P Bad q) :
    P (Fail (n / 4) Bad) ≤
      ENNReal.ofReal (n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q)) := by
  by_cases hk : 1 ≤ n / 4
  · have hn : 0 < n := by omega
    refine (fail_measure_le hn (n / 4) hk Bad P q hq0 (by linarith) hB).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact real_bound n (n / 4) hn (by exact_mod_cast Nat.cast_div_le) q hq0 hq
  · have h0 : n / 4 = 0 := by omega
    rw [h0, fail_zero]
    simp

/-- The constant `q = 2⁻¹⁶`. -/
noncomputable def q0 : ℝ := (2 : ℝ)⁻¹ ^ 16

theorem sixteen_q0_lt : 16 * q0 < 1 := by unfold q0; norm_num

theorem q0_rpow : q0 ^ ((3 : ℝ) / 4) = 1 / 4096 := by
  have h : q0 = (1 / 16 : ℝ) ^ (4 : ℕ) := by unfold q0; norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have : ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]
  norm_num

/-- For `q = 2⁻¹⁶` the bound tends to `0`. -/
theorem bound_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) * (16 * q0 ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q0)) atTop (𝓝 0) := by
  have h1 : (16 * q0 ^ ((3 : ℝ) / 4)) = 1 / 256 := by rw [q0_rpow]; norm_num
  rw [h1]
  have := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 256 : ℝ)) (by norm_num) (by norm_num)
  have h2 := this.div_const (1 - 16 * q0)
  simpa using h2

/-- **`lem:paths`, probabilistic form, `q = 2⁻¹⁶`.** For any family of measures satisfying
`HBad` with `q = 2⁻¹⁶` (uniformly in the position of the squares, which is built into the
hypothesis on all finite sets of sites), the failure probability tends to `0`. -/
theorem fail_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Bad : ∀ n, Box n → Set (Ω n)) (hB : ∀ n, HBad (P n) (Bad n) q0) :
    Tendsto (fun n : ℕ => P n (Fail (n / 4) (Bad n))) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * (16 * q0 ^ ((3 : ℝ) / 4)) ^ n /
      (1 - 16 * q0))) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal bound_tendsto_zero
  rw [ENNReal.ofReal_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) ?_
  intro n
  exact paths_union_bound n (Bad n) (P n) q0 (by unfold q0; positivity) sixteen_q0_lt (hB n)

/-- The same bound for a measure on the space `Set (Box n)` of good sets, where `Bad v` is the
event `v ∉ O`. -/
theorem paths_union_bound_set (n : ℕ) (P : Measure (Set (Box n))) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : 16 * q < 1) (hB : HBad P (fun v : Box n => {O : Set (Box n) | v ∉ O}) q) :
    P (Fail (n / 4) (fun v : Box n => {O : Set (Box n) | v ∉ O})) ≤
      ENNReal.ofReal (n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q)) :=
  paths_union_bound n _ P q hq0 hq hB

end Final

end Ginibre.Graph
