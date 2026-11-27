import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset


















open Relation SimpleGraph

namespace Ginibre.Graph

section Parity

variable {σ π : Type*} [DecidableEq σ] [DecidableEq π]

/-- Number of segments of `E` incident to the point `p`. -/
def incDeg (E : Finset σ) (e1 e2 : σ → π) (p : π) : ℕ :=
  (E.filter (fun s => e1 s = p ∨ e2 s = p)).card

/-- Adjacency of points joined by a segment of `E`. -/
def segAdj (E : Finset σ) (e1 e2 : σ → π) (p q : π) : Prop :=
  ∃ s ∈ E, (e1 s = p ∧ e2 s = q) ∨ (e1 s = q ∧ e2 s = p)

omit [DecidableEq σ] in
/-- Handshake over a union of components. -/
theorem sum_incDeg (E : Finset σ) (e1 e2 : σ → π) (hne : ∀ s, e1 s ≠ e2 s)
    (S : Finset π) (hcl : ∀ s ∈ E, (e1 s ∈ S ↔ e2 s ∈ S)) :
    ∑ p ∈ S, incDeg E e1 e2 p = 2 * (E.filter (fun s => e1 s ∈ S)).card := by
  classical
  unfold incDeg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ s ∈ E, (∑ p ∈ S, if (e1 s = p ∨ e2 s = p) then 1 else 0) =
      2 * (if e1 s ∈ S then 1 else 0) := by
    intro s hs
    by_cases h1 : e1 s ∈ S
    · have h2 : e2 s ∈ S := (hcl s hs).1 h1
      rw [← Finset.card_filter]
      simp only [h1, ↓reduceIte]
      have : S.filter (fun p => e1 s = p ∨ e2 s = p) = {e1 s, e2 s} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h | h⟩
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (h | h)
          · exact ⟨h ▸ h1, Or.inl h.symm⟩
          · exact ⟨h ▸ h2, Or.inr h.symm⟩
      rw [this, Finset.card_pair (hne s)]
    · have h2 : e2 s ∉ S := fun h => h1 ((hcl s hs).2 h)
      simp only [h1, ↓reduceIte, mul_zero]
      apply Finset.sum_eq_zero
      intro p hp
      have : ¬ (e1 s = p ∨ e2 s = p) := by
        rintro (h | h)
        · exact h1 (h ▸ hp)
        · exact h2 (h ▸ hp)
      simp only [this, ↓reduceIte]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]

/-- Parity of a sum equals parity of the number of odd summands. -/
theorem sum_mod_two (S : Finset π) (f : π → ℕ) :
    (∑ p ∈ S, f p) % 2 = (S.filter (fun p => Odd (f p))).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases h : Odd (f a)
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      have := Nat.odd_iff.mp h
      omega
    · simp only [h, ↓reduceIte]
      have : f a % 2 = 0 := by
        rcases Nat.even_or_odd (f a) with h' | h'
        · exact Nat.even_iff.mp h'
        · exact absurd h' h
      omega

omit [DecidableEq σ] in
/-- Abstract component parity: if the odd-degree points are exactly `T ∪ Bm` and `T` has an odd
number of points, some point of `T` is joined to some point of `Bm` by a chain of segments. -/
theorem exists_connected_odd (E : Finset σ) (e1 e2 : σ → π) (hne : ∀ s, e1 s ≠ e2 s)
    (T Bm : Finset π) (hodd : ∀ p, Odd (incDeg E e1 e2 p) ↔ p ∈ T ∨ p ∈ Bm)
    (hT : Odd T.card) :
    ∃ t ∈ T, ∃ b ∈ Bm, ReflTransGen (segAdj E e1 e2) t b := by
  classical
  set U : Finset π := T ∪ E.image e1 ∪ E.image e2 with hU
  set S : Finset π := U.filter (fun p => ∃ t ∈ T, ReflTransGen (segAdj E e1 e2) t p) with hS
  have hTS : T ⊆ S := by
    intro t ht
    rw [hS, Finset.mem_filter]
    refine ⟨?_, t, ht, ReflTransGen.refl⟩
    rw [hU]; simp [ht]
  have hcl : ∀ s ∈ E, (e1 s ∈ S ↔ e2 s ∈ S) := by
    intro s hs
    constructor
    · intro h
      rw [hS, Finset.mem_filter] at h ⊢
      obtain ⟨-, t, ht, hr⟩ := h
      refine ⟨?_, t, ht, hr.tail ⟨s, hs, Or.inl ⟨rfl, rfl⟩⟩⟩
      rw [hU]
      exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨s, hs, rfl⟩))
    · intro h
      rw [hS, Finset.mem_filter] at h ⊢
      obtain ⟨-, t, ht, hr⟩ := h
      refine ⟨?_, t, ht, hr.tail ⟨s, hs, Or.inr ⟨rfl, rfl⟩⟩⟩
      rw [hU]
      exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨s, hs, rfl⟩))))
  have hsum := sum_incDeg E e1 e2 hne S hcl
  have hmod := sum_mod_two S (incDeg E e1 e2)
  rw [hsum] at hmod
  by_contra hcon
  push Not at hcon
  have hOdd : S.filter (fun p => Odd (incDeg E e1 e2 p)) = T := by
    ext p
    simp only [Finset.mem_filter, hodd p]
    constructor
    · rintro ⟨hpS, hpT | hpB⟩
      · exact hpT
      · exfalso
        rw [hS, Finset.mem_filter] at hpS
        obtain ⟨-, t, ht, hr⟩ := hpS
        exact hcon t ht p hpB hr
    · intro hpT
      exact ⟨hTS hpT, Or.inl hpT⟩
  rw [hOdd] at hmod
  have := Nat.odd_iff.mp hT
  omega

end Parity


section Corner

/-- Segments of the corner graph: `(false,(i,j))` is the vertical segment from `(i,j)` to
`(i,j+1)`, and `(true,(i,j))` the horizontal segment from `(i,j)` to `(i+1,j)`. -/
abbrev Seg := Bool × (ℤ × ℤ)

/-- Presence of a segment: the two tiles on its sides have different colours. -/
def pres (n : ℕ) (bk : ℤ × ℤ → Bool) : Seg → Prop
  | (false, (i, j)) => 0 ≤ i ∧ i ≤ (n : ℤ) - 1 ∧ 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ bk (i - 1, j) ≠ bk (i, j)
  | (true, (i, j)) => -1 ≤ i ∧ i ≤ (n : ℤ) - 1 ∧ 1 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ bk (i, j - 1) ≠ bk (i, j)

instance (n : ℕ) (bk : ℤ × ℤ → Bool) : DecidablePred (pres n bk) := by
  intro s
  obtain ⟨b, i, j⟩ := s
  cases b <;> simp only [pres] <;> infer_instance

def e1 (s : Seg) : ℤ × ℤ := s.2

def e2 (s : Seg) : ℤ × ℤ := if s.1 then (s.2.1 + 1, s.2.2) else (s.2.1, s.2.2 + 1)

theorem e1_ne_e2 (s : Seg) : e1 s ≠ e2 s := by
  obtain ⟨b, i, j⟩ := s
  cases b <;> simp [e1, e2]

/-- The finite set of present segments. -/
def E (n : ℕ) (bk : ℤ × ℤ → Bool) : Finset Seg :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.Icc (-1 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) n)).filter (pres n bk)

theorem mem_E (n : ℕ) (bk : ℤ × ℤ → Bool) (s : Seg) : s ∈ E n bk ↔ pres n bk s := by
  obtain ⟨b, i, j⟩ := s
  simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    cases b <;> simp only [pres] at h <;> omega

theorem incDeg_formula (n : ℕ) (bk : ℤ × ℤ → Bool) (i j : ℤ) :
    incDeg (E n bk) e1 e2 (i, j) =
      (if pres n bk (false, (i, j)) then 1 else 0) + (if pres n bk (false, (i, j - 1)) then 1 else 0)
      + (if pres n bk (true, (i, j)) then 1 else 0) + (if pres n bk (true, (i - 1, j)) then 1 else 0) := by
  have key : (E n bk).filter (fun s => e1 s = (i, j) ∨ e2 s = (i, j)) =
      ({(false, (i, j)), (false, (i, j - 1)), (true, (i, j)), (true, (i - 1, j))} : Finset Seg).filter
        (pres n bk) := by
    ext s
    obtain ⟨b, a, c⟩ := s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, e1, e2]
    cases b <;> simp [mem_E, Prod.ext_iff]
    all_goals (constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨by omega, h1⟩ | exact ⟨h2, by omega⟩)
  unfold incDeg
  rw [key, Finset.card_filter]
  rw [Finset.sum_insert (by simp [Prod.ext_iff]; try omega), Finset.sum_insert (by simp [Prod.ext_iff]; try omega), Finset.sum_insert (by simp [Prod.ext_iff]; try omega),
    Finset.sum_singleton]
  omega


/-- Top odd points. -/
def Tset (n : ℕ) (bk : ℤ × ℤ → Bool) : Finset (ℤ × ℤ) :=
  ((Finset.range n).filter (fun i : ℕ => pres n bk (false, ((i : ℤ), (n : ℤ) - 1)))).image
    (fun i : ℕ => ((i : ℤ), (n : ℤ)))

/-- Bottom odd points. -/
def Bset (n : ℕ) (bk : ℤ × ℤ → Bool) : Finset (ℤ × ℤ) :=
  ((Finset.range n).filter (fun i : ℕ => pres n bk (false, ((i : ℤ), 0)))).image
    (fun i : ℕ => ((i : ℤ), (0 : ℤ)))

theorem mem_Tset (n : ℕ) (bk : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    p ∈ Tset n bk ↔ p.2 = n ∧ pres n bk (false, (p.1, (n : ℤ) - 1)) := by
  obtain ⟨i, j⟩ := p
  simp only [Tset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, rfl, rfl⟩
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, h⟩
    simp only [pres] at h
    refine ⟨i.toNat, ⟨by omega, ?_⟩, by omega, rfl⟩
    have : ((i.toNat : ℕ) : ℤ) = i := by omega
    rw [this]; exact h

theorem mem_Bset (n : ℕ) (bk : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    p ∈ Bset n bk ↔ p.2 = 0 ∧ pres n bk (false, (p.1, 0)) := by
  obtain ⟨i, j⟩ := p
  simp only [Bset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, rfl, rfl⟩
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, h⟩
    simp only [pres] at h
    refine ⟨i.toNat, ⟨by omega, ?_⟩, by omega, rfl⟩
    have : ((i.toNat : ℕ) : ℤ) = i := by omega
    rw [this]; exact h


theorem parity_core (n i j : ℤ) (b1 b2 b3 b4 : Bool) (hn : 1 ≤ n)
    (hI1 : i = -1 → b2 = true ∧ b4 = true) (hI2 : i = n → b1 = false ∧ b3 = false) :
    Odd ((if (0 ≤ i ∧ i ≤ n - 1 ∧ 0 ≤ j ∧ j ≤ n - 1) ∧ b3 ≠ b4 then 1 else 0) +
      (if (0 ≤ i ∧ i ≤ n - 1 ∧ 0 ≤ j - 1 ∧ j - 1 ≤ n - 1) ∧ b1 ≠ b2 then 1 else 0) +
      (if (-1 ≤ i ∧ i ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n - 1) ∧ b2 ≠ b4 then 1 else 0) +
      (if (-1 ≤ i - 1 ∧ i - 1 ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n - 1) ∧ b1 ≠ b3 then 1 else 0) : ℕ) ↔
    ((j = n ∧ 0 ≤ i ∧ i ≤ n - 1 ∧ b1 ≠ b2) ∨ (j = 0 ∧ 0 ≤ i ∧ i ≤ n - 1 ∧ b3 ≠ b4)) := by
  by_cases hA1 : (0 ≤ i ∧ i ≤ n - 1 ∧ 0 ≤ j ∧ j ≤ n - 1) <;>
  by_cases hA2 : (0 ≤ i ∧ i ≤ n - 1 ∧ 0 ≤ j - 1 ∧ j - 1 ≤ n - 1) <;>
  by_cases hA3 : (-1 ≤ i ∧ i ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n - 1) <;>
  by_cases hA4 : (-1 ≤ i - 1 ∧ i - 1 ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n - 1) <;>
  (try simp only [eq_true hA1]) <;> (try simp only [eq_false hA1]) <;>
  (try simp only [eq_true hA2]) <;> (try simp only [eq_false hA2]) <;>
  (try simp only [eq_true hA3]) <;> (try simp only [eq_false hA3]) <;>
  (try simp only [eq_true hA4]) <;> (try simp only [eq_false hA4]) <;>
  simp only [true_and, false_and, ite_false] <;>
  first
  | (exfalso; omega)
  | (by_cases hjn : j = n <;> by_cases hj0 : j = 0 <;> by_cases hi : (0 ≤ i ∧ i ≤ n - 1) <;>
      (try simp only [eq_true hjn]) <;> (try simp only [eq_false hjn]) <;>
      (try simp only [eq_true hj0]) <;> (try simp only [eq_false hj0]) <;>
      simp only [true_and, false_and, false_or, or_false] <;>
      first
      | (exfalso; omega)
      | (cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp (config := {decide := true}) at hI1 hI2 ⊢ <;> omega))

theorem deg_parity (n : ℕ) (hn : 0 < n) (bk : ℤ × ℤ → Bool)
    (h1 : ∀ y, bk (-1, y) = true) (h2 : ∀ y, bk ((n : ℤ) - 1, y) = false) (p : ℤ × ℤ) :
    Odd (incDeg (E n bk) e1 e2 p) ↔ p ∈ Tset n bk ∨ p ∈ Bset n bk := by
  obtain ⟨i, j⟩ := p
  rw [incDeg_formula, mem_Tset, mem_Bset]
  simp only [pres]
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hc := parity_core n i j (bk (i - 1, j - 1)) (bk (i, j - 1)) (bk (i - 1, j)) (bk (i, j)) hn'
    (fun h => by subst h; exact ⟨h1 _, h1 _⟩)
    (fun h => by subst h; exact ⟨h2 _, h2 _⟩)
  simp only [and_assoc] at hc
  refine hc.trans ?_
  have hn0 : n ≠ 0 := by omega
  have hn1 : (0 : ℤ) ≠ n := by omega
  by_cases hjn : j = n
  · subst hjn
    simp [hn0, show 1 ≤ n from hn]
  · by_cases hj0 : j = 0
    · subst hj0
      simp [hn1, show 1 ≤ n from hn]
    · simp [hjn, hj0]

theorem count_changes (g : ℤ → Bool) (m : ℕ) :
    ((Finset.range m).filter (fun i : ℕ => g ((i : ℤ) - 1) ≠ g (i : ℤ))).card % 2 =
      if g (-1) = g ((m : ℤ) - 1) then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm : m ∉ (Finset.range m).filter (fun i : ℕ => g ((i : ℤ) - 1) ≠ g (i : ℤ)) := by
      simp
    push_cast
    simp only [add_sub_cancel_right]
    by_cases h : g ((m : ℤ) - 1) ≠ g (m : ℤ)
    · rw [if_pos h, Finset.card_insert_of_notMem hm]
      cases h1 : g (-1) <;> cases h2 : g ((m : ℤ) - 1) <;> cases h3 : g (m : ℤ) <;>
        simp_all <;> omega
    · rw [if_neg h]
      have h' : g ((m : ℤ) - 1) = g (m : ℤ) := by simpa using h
      rw [← h']
      exact ih

theorem card_Tset_odd (n : ℕ) (hn : 0 < n) (bk : ℤ × ℤ → Bool)
    (h1 : ∀ y, bk (-1, y) = true) (h2 : ∀ y, bk ((n : ℤ) - 1, y) = false) :
    Odd (Tset n bk).card := by
  have hcard : (Tset n bk).card = ((Finset.range n).filter
      (fun i : ℕ => bk ((i : ℤ) - 1, (n : ℤ) - 1) ≠ bk ((i : ℤ), (n : ℤ) - 1))).card := by
    unfold Tset
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [pres]
    constructor
    · intro h; exact h.2.2.2.2
    · intro h
      refine ⟨by omega, by omega, by omega, by omega, h⟩
  rw [hcard, Nat.odd_iff, count_changes (fun x => bk (x, (n : ℤ) - 1)) n]
  simp [h1, h2]

/-- Tile `p` lies in the `n × n` box. -/
def inb (n : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1

/-- Rook adjacency of tiles. -/
def adj4 (a b : ℤ × ℤ) : Prop :=
  ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨ ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)

/-- King closeness of tiles (equal or king-adjacent). -/
def near (a b : ℤ × ℤ) : Prop :=
  a.1 - 1 ≤ b.1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 - 1 ≤ b.2 ∧ b.2 ≤ a.2 + 1

/-- The lattice point `p` is a corner of the tile `w`. -/
def cor (w p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 - w.1 ∧ p.1 - w.1 ≤ 1 ∧ 0 ≤ p.2 - w.2 ∧ p.2 - w.2 ≤ 1

/-- Boundary white tiles: white, in the box, and with a black rook neighbour. -/
def Wset (n : ℕ) (bk : ℤ × ℤ → Bool) : Set (ℤ × ℤ) :=
  {w | bk w = false ∧ inb n w ∧ ∃ v, bk v = true ∧ adj4 w v}

theorem exists_white (n : ℕ) (bk : ℤ × ℤ → Bool) (h1 : ∀ y, bk (-1, y) = true) (s : Seg)
    (hs : pres n bk s) : ∃ w ∈ Wset n bk, cor w (e1 s) ∧ cor w (e2 s) := by
  obtain ⟨b, i, j⟩ := s
  cases b
  · simp only [pres] at hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hs
    by_cases hb : bk (i, j) = false
    · have hv : bk (i - 1, j) = true := by
        cases h : bk (i - 1, j) <;> simp_all
      refine ⟨(i, j), ⟨hb, ⟨a1, a2, a3, a4⟩, (i - 1, j), hv, Or.inl ⟨Or.inr (by simp), rfl⟩⟩, ?_, ?_⟩
      · simp only [e1, cor]; omega
      · simp only [e2, cor]; simp
    · have hb' : bk (i, j) = true := by simpa using hb
      have hw : bk (i - 1, j) = false := by
        cases h : bk (i - 1, j) <;> simp_all
      have hi : i ≠ 0 := by
        rintro rfl
        have := h1 j
        simp at hw
        simp_all
      refine ⟨(i - 1, j), ⟨hw, ⟨by omega, by omega, a3, a4⟩, (i, j), hb', Or.inl ⟨Or.inl (by simp), rfl⟩⟩, ?_, ?_⟩
      · simp only [e1, cor]; omega
      · simp only [e2, cor]; simp
  · simp only [pres] at hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hs
    by_cases hb : bk (i, j) = false
    · have hv : bk (i, j - 1) = true := by
        cases h : bk (i, j - 1) <;> simp_all
      have hi : i ≠ -1 := by
        rintro rfl
        have := h1 j
        simp_all
      refine ⟨(i, j), ⟨hb, ⟨by omega, a2, by omega, a4⟩, (i, j - 1), hv, Or.inr ⟨Or.inr (by simp), rfl⟩⟩, ?_, ?_⟩
      · simp only [e1, cor]; omega
      · simp only [e2, cor]; simp
    · have hb' : bk (i, j) = true := by simpa using hb
      have hw : bk (i, j - 1) = false := by
        cases h : bk (i, j - 1) <;> simp_all
      have hi : i ≠ -1 := by
        rintro rfl
        have := h1 (j - 1)
        simp_all
      refine ⟨(i, j - 1), ⟨hw, ⟨by omega, a2, by omega, by omega⟩, (i, j), hb', Or.inr ⟨Or.inl (by simp), rfl⟩⟩, ?_, ?_⟩
      · simp only [e1, cor]; omega
      · simp only [e2, cor]; simp

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hs _ _ hbc) ih

/-- King-step relation on boundary white tiles. -/
def K (n : ℕ) (bk : ℤ × ℤ → Bool) (a b : ℤ × ℤ) : Prop :=
  a ∈ Wset n bk ∧ b ∈ Wset n bk ∧ near a b

theorem K_symm (n : ℕ) (bk : ℤ × ℤ → Bool) : ∀ a b, K n bk a b → K n bk b a := by
  intro a b ⟨ha, hb, h⟩
  exact ⟨hb, ha, by unfold near at *; omega⟩

theorem chain (n : ℕ) (bk : ℤ × ℤ → Bool) (h1 : ∀ y, bk (-1, y) = true) (t w0 : ℤ × ℤ)
    (hw0 : w0 ∈ Wset n bk) (hc0 : cor w0 t) {q : ℤ × ℤ}
    (h : ReflTransGen (segAdj (E n bk) e1 e2) t q) :
    ∃ w ∈ Wset n bk, cor w q ∧ ReflTransGen (K n bk) w0 w := by
  induction h with
  | refl => exact ⟨w0, hw0, hc0, ReflTransGen.refl⟩
  | tail _ hqr ih =>
    rename_i q r
    obtain ⟨w, hw, hcw, hrw⟩ := ih
    obtain ⟨s, hs, hsq⟩ := hqr
    obtain ⟨w', hw', hc1, hc2⟩ := exists_white n bk h1 s ((mem_E n bk s).1 hs)
    have hK : K n bk w w' := by
      refine ⟨hw, hw', ?_⟩
      rcases hsq with ⟨e, f⟩ | ⟨e, f⟩
      · rw [e] at hc1; unfold cor at hcw hc1; unfold near; omega
      · rw [f] at hc2; unfold cor at hcw hc2; unfold near; omega
    refine ⟨w', hw', ?_, hrw.tail hK⟩
    rcases hsq with ⟨e, f⟩ | ⟨e, f⟩
    · rw [← f]; exact hc2
    · rw [← e]; exact hc1

/-- Left-right crossing of tiles in `Q` by rook steps (generic in ℤ²). -/
def LRz (n : ℕ) (Q : Set (ℤ × ℤ)) : Prop :=
  ∃ p q, p ∈ Q ∧ q ∈ Q ∧ p.1 = 0 ∧ q.1 = (n : ℤ) - 1 ∧
    ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ adj4 a b) p q

/-- Bottom-top crossing of tiles in `C` by king steps (generic in ℤ²). -/
def TBz (n : ℕ) (C : Set (ℤ × ℤ)) : Prop :=
  ∃ p q, p ∈ C ∧ q ∈ C ∧ p.2 = 0 ∧ q.2 = (n : ℤ) - 1 ∧
    ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ near a b) p q

/-- Tiles of `Q` reachable by rook paths in `Q` from column `0`. -/
def Reach (Q : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | p ∈ Q ∧ ∃ q ∈ Q, q.1 = 0 ∧ ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ adj4 a b) q p}

theorem hexZ (n : ℕ) (hn : 0 < n) (Q : Set (ℤ × ℤ)) :
    LRz n Q ∨ TBz n {w | inb n w ∧ w ∉ Q} := by
  classical
  by_cases hLR : LRz n Q
  · exact Or.inl hLR
  right
  let bk : ℤ × ℤ → Bool := fun c => decide (c.1 = -1 ∨ c ∈ Reach Q)
  have hbk : ∀ c, bk c = true ↔ (c.1 = -1 ∨ c ∈ Reach Q) := fun c => by simp [bk]
  have hbk' : ∀ c, bk c = false ↔ ¬ (c.1 = -1 ∨ c ∈ Reach Q) := fun c => by simp [bk]
  have h1 : ∀ y, bk (-1, y) = true := fun y => (hbk _).2 (Or.inl rfl)
  have h2 : ∀ y, bk ((n : ℤ) - 1, y) = false := by
    intro y
    rw [hbk']
    rintro (h | ⟨hpQ, q, hqQ, hq0, hqp⟩)
    · simp at h; omega
    · exact hLR ⟨q, _, hqQ, hpQ, hq0, rfl, hqp⟩
  have hD5 : ∀ w ∈ Wset n bk, w ∉ Q := by
    rintro w ⟨hwb, hin, v, hv, hadj⟩ hwQ
    rw [hbk'] at hwb
    apply hwb
    right
    rw [hbk] at hv
    rcases hv with hv | ⟨hvQ, q, hqQ, hq0, hqv⟩
    · refine ⟨hwQ, w, hwQ, ?_, ReflTransGen.refl⟩
      unfold inb at hin; unfold adj4 at hadj; omega
    · refine ⟨hwQ, q, hqQ, hq0, hqv.tail ⟨hvQ, hwQ, ?_⟩⟩
      unfold adj4 at hadj ⊢; omega
  obtain ⟨t, ht, b, hb, hr⟩ := exists_connected_odd (E n bk) e1 e2 e1_ne_e2 (Tset n bk) (Bset n bk)
    (deg_parity n hn bk h1 h2) (card_Tset_odd n hn bk h1 h2)
  obtain ⟨i, j⟩ := t
  rw [mem_Tset] at ht
  obtain ⟨hj, hpres⟩ := ht
  simp only at hj
  obtain ⟨w0, hw0, hc01, hc02⟩ := exists_white n bk h1 _ hpres
  have hc0 : cor w0 (i, j) := by
    simp only [e2, cor, Bool.false_eq_true, ite_false] at hc02 ⊢
    omega
  obtain ⟨w1, hw1, hc1, hrw⟩ := chain n bk h1 (i, j) w0 hw0 hc0 hr
  rw [mem_Bset] at hb
  have hb0 : b.2 = 0 := hb.1
  have hw0r : w0.2 = (n : ℤ) - 1 := by
    obtain ⟨-, hin, -⟩ := hw0
    unfold inb at hin; unfold cor at hc0; simp only at hc0; omega
  have hw1r : w1.2 = 0 := by
    obtain ⟨-, hin, -⟩ := hw1
    unfold inb at hin; unfold cor at hc1; omega
  refine ⟨w1, w0, ⟨hw1.2.1, hD5 _ hw1⟩, ⟨hw0.2.1, hD5 _ hw0⟩, hw1r, hw0r, ?_⟩
  have hrev := rtg_symm (K_symm n bk) hrw
  refine ReflTransGen.mono ?_ _ _ hrev
  intro a b' hab
  exact ⟨⟨hab.1.2.1, hD5 _ hab.1⟩, ⟨hab.2.1.2.1, hD5 _ hab.2.1⟩, hab.2.2⟩

end Corner

section Box

/-- The `n × n` box of sites: `(x, y)`, `x` the column, `y` the row. -/
abbrev Box (n : ℕ) := Fin n × Fin n

/-- Nearest-neighbour grid. -/
def grid4 (n : ℕ) : SimpleGraph (Box n) := pathGraph n □ pathGraph n

/-- King ("star") adjacency on the box. -/
def grid8 (n : ℕ) : SimpleGraph (Box n) where
  Adj p q := p ≠ q ∧ |(p.1 : ℤ) - q.1| ≤ 1 ∧ |(p.2 : ℤ) - q.2| ≤ 1
  symm := ⟨fun p q ⟨h1, h2, h3⟩ =>
    ⟨h1.symm, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun p h => h.1 rfl⟩

/-- Connection inside a set `S` along the adjacency `R`. -/
def ConnIn {n : ℕ} (R : Box n → Box n → Prop) (S : Set (Box n)) (p q : Box n) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) p q

/-- Left-right crossing of `O` by nearest-neighbour steps. -/
def LR (n : ℕ) (O : Set (Box n)) : Prop :=
  ∃ p q, p ∈ O ∧ q ∈ O ∧ p.1.val = 0 ∧ q.1.val = n - 1 ∧ ConnIn (grid4 n).Adj O p q

/-- Bottom-top crossing of `C` by king steps. -/
def TB8 (n : ℕ) (C : Set (Box n)) : Prop :=
  ∃ p q, p ∈ C ∧ q ∈ C ∧ p.2.val = 0 ∧ q.2.val = n - 1 ∧ ConnIn (grid8 n).Adj C p q

/-- Embedding of the box in `ℤ × ℤ`. -/
def emb {n : ℕ} (p : Box n) : ℤ × ℤ := (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))

theorem grid4_adj_iff {n : ℕ} (a b : Box n) : (grid4 n).Adj a b ↔ adj4 (emb a) (emb b) := by
  simp only [grid4, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, adj4, emb, Fin.ext_iff]
  omega

theorem grid8_of_near {n : ℕ} (a b : Box n) (h : near (emb a) (emb b)) :
    a = b ∨ (grid8 n).Adj a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    unfold near emb at h
    refine ⟨hab, ?_, ?_⟩ <;> rw [abs_le] <;> omega

theorem exists_box {n : ℕ} (w : ℤ × ℤ) (h : inb n w) : ∃ b : Box n, emb b = w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(⟨w.1.toNat, by omega⟩, ⟨w.2.toNat, by omega⟩), ?_⟩
  simp only [emb]
  ext <;> simp <;> omega

theorem inb_emb {n : ℕ} (b : Box n) : inb n (emb b) := by
  have h1 := b.1.isLt
  have h2 := b.2.isLt
  unfold inb emb
  simp only
  omega

/-- Square-grid crossing duality: no nearest-neighbour left-right crossing of `O` forces a
king-connected bottom-top barrier in the complement. -/
theorem hex_dual (n : ℕ) (hn : 0 < n) (O : Set (Box n)) : LR n O ∨ TB8 n Oᶜ := by
  let Q : Set (ℤ × ℤ) := {c | ∃ p ∈ O, emb p = c}
  have hemb_inj : ∀ a b : Box n, emb a = emb b → a = b := by
    intro a b h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by exact_mod_cast h.1)) (Fin.ext (by exact_mod_cast h.2))
  rcases hexZ n hn Q with ⟨p, q, hp, hq, hp0, hqn, hr⟩ | ⟨p, q, hp, hq, hp0, hqn, hr⟩
  · left
    obtain ⟨p0, hp0O, hp0e⟩ := hp
    have lift : ∀ c, ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ adj4 a b) p c →
        ∃ b : Box n, b ∈ O ∧ emb b = c ∧ ConnIn (grid4 n).Adj O p0 b := by
      intro c hc
      induction hc with
      | refl => exact ⟨p0, hp0O, hp0e, ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨b0, hb0O, hb0e, hconn⟩ := ih
        obtain ⟨-, ⟨b', hb'O, hb'e⟩, hadj⟩ := hbc
        refine ⟨b', hb'O, hb'e, hconn.tail ⟨hb0O, hb'O, ?_⟩⟩
        rw [grid4_adj_iff, hb0e, hb'e]; exact hadj
    obtain ⟨b, hbO, hbe, hconn⟩ := lift q hr
    refine ⟨p0, b, hp0O, hbO, ?_, ?_, hconn⟩
    · rw [← hp0e] at hp0; simp only [emb] at hp0; exact_mod_cast hp0
    · rw [← hbe] at hqn; simp only [emb] at hqn; omega
  · right
    have hpt : ∀ c, c ∈ {w | inb n w ∧ w ∉ Q} → ∃ b : Box n, emb b = c ∧ b ∈ Oᶜ := by
      rintro c ⟨hc, hcQ⟩
      obtain ⟨b, hb⟩ := exists_box c hc
      exact ⟨b, hb, fun hbO => hcQ ⟨b, hbO, hb⟩⟩
    obtain ⟨p0, hp0e, hp0O⟩ := hpt p hp
    have lift : ∀ c, ReflTransGen (fun a b => a ∈ {w | inb n w ∧ w ∉ Q} ∧
          b ∈ {w | inb n w ∧ w ∉ Q} ∧ near a b) p c →
        ∃ b : Box n, b ∈ Oᶜ ∧ emb b = c ∧ ConnIn (grid8 n).Adj Oᶜ p0 b := by
      intro c hc
      induction hc with
      | refl => exact ⟨p0, hp0O, hp0e, ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨b0, hb0O, hb0e, hconn⟩ := ih
        obtain ⟨-, hc', hnear⟩ := hbc
        obtain ⟨b', hb'e, hb'O⟩ := hpt _ hc'
        rw [← hb0e, ← hb'e] at hnear
        rcases grid8_of_near b0 b' hnear with h | h
        · subst h; exact ⟨b0, hb0O, hb'e, hconn⟩
        · exact ⟨b', hb'O, hb'e, hconn.tail ⟨hb0O, hb'O, h⟩⟩
    obtain ⟨b, hbO, hbe, hconn⟩ := lift q hr
    refine ⟨p0, b, hp0O, hbO, ?_, ?_, hconn⟩
    · rw [← hp0e] at hp0; simp only [emb] at hp0; exact_mod_cast hp0
    · rw [← hbe] at hqn; simp only [emb] at hqn; omega

end Box

end Ginibre.Graph
