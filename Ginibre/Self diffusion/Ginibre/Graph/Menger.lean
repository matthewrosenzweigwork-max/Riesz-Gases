import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations














open SimpleGraph

namespace Ginibre.Graph

section Defs

variable {V : Type*}

/-- `X` separates `A` from `B` in `G`: every walk from `A` to `B` has a vertex in `X`
(endpoints included). -/
def Separates (G : SimpleGraph V) (A B X : Finset V) : Prop :=
  ∀ (u v : V) (w : G.Walk u v), u ∈ A → v ∈ B → ∃ x ∈ w.support, x ∈ X

/-- `k` pairwise vertex-disjoint paths from `A` to `B`. -/
structure DisjointPaths (G : SimpleGraph V) (A B : Finset V) (k : ℕ) where
  s : Fin k → V
  t : Fin k → V
  w : ∀ i, G.Walk (s i) (t i)
  isPath : ∀ i, (w i).IsPath
  hs : ∀ i, s i ∈ A
  ht : ∀ i, t i ∈ B
  disj : ∀ (i j : Fin k) (x : V), x ∈ (w i).support → x ∈ (w j).support → i = j

/-- Easy direction (spec Lemma E): a cut meets each of `k` disjoint `A`–`B` paths in a
distinct vertex, so it has at least `k` vertices. -/
theorem menger_easy [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ) (P : DisjointPaths G A B k) :
    ∀ X : Finset V, Separates G A B X → k ≤ X.card := by
  intro X hX
  have hex : ∀ i : Fin k, ∃ x ∈ (P.w i).support, x ∈ X :=
    fun i => hX _ _ (P.w i) (P.hs i) (P.ht i)
  choose g hgs hgX using hex
  have hinj : Function.Injective g := by
    intro i j hij
    refine P.disj i j (g i) (hgs i) ?_
    rw [hij]
    exact hgs j
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Fintype.card X :=
        Fintype.card_le_of_injective (fun i => (⟨g i, hgX i⟩ : X))
          (by
            intro i j h
            apply hinj
            simpa using congrArg Subtype.val h)
    _ = X.card := Fintype.card_coe X

end Defs

section Hall

variable {V : Type*}

/-- The bipartite relation of the Hall reduction (spec 2.3).  Left side `V ⊕ Fin k`
(a copy of the vertices and `k` sources), right side `V ⊕ Fin k` (a copy of the vertices and
`k` sinks). -/
def hallRel (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    V ⊕ Fin k → V ⊕ Fin k → Prop
  | Sum.inl v, Sum.inl u => u = v ∨ G.Adj v u
  | Sum.inl v, Sum.inr _ => v ∈ B
  | Sum.inr _, Sum.inl a => a ∈ A
  | Sum.inr _, Sum.inr _ => False

open scoped Classical in
/-- Neighbour sets for Hall's theorem. -/
noncomputable def hallSets [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (x : V ⊕ Fin k) : Finset (V ⊕ Fin k) :=
  Finset.univ.filter (hallRel G A B k x)

theorem mem_hallSets [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ) (x y : V ⊕ Fin k) :
    y ∈ hallSets G A B k x ↔ hallRel G A B k x y := by
  simp [hallSets]

/-- Hall's condition, from the separator hypothesis (spec 2.3, three cases). -/
theorem hall_condition [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (h : ∀ X : Finset V, Separates G A B X → k ≤ X.card) (S : Finset (V ⊕ Fin k)) :
    S.card ≤ (S.biUnion (hallSets G A B k)).card := by
  classical
  set N : Finset (V ⊕ Fin k) := S.biUnion (hallSets G A B k) with hN
  set T : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S) with hT
  set U : Finset (Fin k) := Finset.univ.filter (fun i => Sum.inr i ∈ S) with hU
  have hSsub : S ⊆ T.map Function.Embedding.inl ∪ U.map Function.Embedding.inr := by
    intro x hx
    rcases x with v | i
    · simp [hT, hx]
    · simp [hU, hx]
  have hScard : S.card ≤ T.card + U.card := by
    calc S.card ≤ (T.map Function.Embedding.inl ∪ U.map Function.Embedding.inr).card :=
          Finset.card_le_card hSsub
      _ ≤ (T.map Function.Embedding.inl).card + (U.map Function.Embedding.inr).card :=
          Finset.card_union_le _ _
      _ = T.card + U.card := by simp
  have hUk : U.card ≤ k := by
    calc U.card ≤ Fintype.card (Fin k) := Finset.card_le_univ U
      _ = k := Fintype.card_fin k
  have hTN : T.map Function.Embedding.inl ⊆ N := by
    intro y hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hN, Finset.mem_biUnion]
    refine ⟨Sum.inl v, ?_, ?_⟩
    · simpa [hT] using hv
    · rw [mem_hallSets]; exact Or.inl rfl
  by_cases hUe : U = ∅
  · -- no sources in `S`
    have : T.card ≤ N.card := by
      calc T.card = (T.map Function.Embedding.inl).card := by simp
        _ ≤ N.card := Finset.card_le_card hTN
    rw [hUe] at hScard
    simpa using hScard.trans this
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUe
    by_cases hTB : ∃ v ∈ T, v ∈ B
    · -- a vertex of `T` lies in `B`: all sinks are neighbours
      obtain ⟨v0, hv0T, hv0B⟩ := hTB
      have hsink : (Finset.univ : Finset (Fin k)).map Function.Embedding.inr ⊆ N := by
        intro y hy
        simp only [Finset.mem_map, Function.Embedding.inr_apply] at hy
        obtain ⟨j, -, rfl⟩ := hy
        rw [hN, Finset.mem_biUnion]
        refine ⟨Sum.inl v0, ?_, ?_⟩
        · simpa [hT] using hv0T
        · rw [mem_hallSets]; exact hv0B
      have hdisj : Disjoint (T.map Function.Embedding.inl)
          ((Finset.univ : Finset (Fin k)).map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_map, Function.Embedding.inl_apply,
          Function.Embedding.inr_apply] at hy hy'
        obtain ⟨v, -, rfl⟩ := hy
        obtain ⟨j, -, hj⟩ := hy'
        exact Sum.inr_ne_inl hj
      have hsub : T.map Function.Embedding.inl ∪
          (Finset.univ : Finset (Fin k)).map Function.Embedding.inr ⊆ N :=
        Finset.union_subset hTN hsink
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · -- no vertex of `T` lies in `B`: the exits of `T` and `A \ T` form a separator
      simp only [not_exists, not_and] at hTB
      set Y : Finset V := Finset.univ.filter
        (fun u => u ∉ T ∧ (u ∈ A ∨ ∃ v ∈ T, G.Adj v u)) with hY
      have hYsep : Separates G A B Y := by
        intro u v w hu hv
        by_cases huT : u ∈ T
        · have hvT : v ∉ T := fun hvT => hTB v hvT hv
          obtain ⟨d, hd, hd1, hd2⟩ :=
            w.exists_boundary_dart (↑T : Set V) (by simpa using huT) (by simpa using hvT)
          refine ⟨d.snd, w.dart_snd_mem_support_of_mem_darts hd, ?_⟩
          rw [hY, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by simpa using hd2, Or.inr ⟨d.fst, by simpa using hd1, d.adj⟩⟩
        · refine ⟨u, w.start_mem_support, ?_⟩
          rw [hY, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, huT, Or.inl hu⟩
      have hkY : k ≤ Y.card := h Y hYsep
      have hYN : Y.map Function.Embedding.inl ⊆ N := by
        intro y hy
        simp only [Finset.mem_map, Function.Embedding.inl_apply] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rw [hY, Finset.mem_filter] at hu
        obtain ⟨-, -, hu2⟩ := hu
        rw [hN, Finset.mem_biUnion]
        rcases hu2 with huA | ⟨v, hvT, hadj⟩
        · obtain ⟨i, hi⟩ := hUne
          refine ⟨Sum.inr i, ?_, ?_⟩
          · simpa [hU] using hi
          · rw [mem_hallSets]; exact huA
        · refine ⟨Sum.inl v, ?_, ?_⟩
          · simpa [hT] using hvT
          · rw [mem_hallSets]; exact Or.inr hadj
      have hdisj : Disjoint (T.map (Function.Embedding.inl : V ↪ V ⊕ Fin k))
          (Y.map (Function.Embedding.inl : V ↪ V ⊕ Fin k)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_map, Function.Embedding.inl_apply] at hy hy'
        obtain ⟨v, hv, rfl⟩ := hy
        obtain ⟨u, hu, hvu⟩ := hy'
        have : u = v := Sum.inl.inj hvu
        subst this
        rw [hY, Finset.mem_filter] at hu
        exact hu.2.1 hv
      have hsub : T.map Function.Embedding.inl ∪ Y.map Function.Embedding.inl ⊆ N :=
        Finset.union_subset hTN hYN
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      simp only [Finset.card_map] at hc
      omega

end Hall

section Trace

variable {V : Type*} {k : ℕ}

/-- The vertices reached from the source `a i` by following the matching (spec 2.3, tracing):
`start` is the first vertex `a i`; `step` moves from `p` to `u` when the matching sends the
left copy of `p` to the right copy of `u`, with `u ≠ p`. -/
inductive Chain (f : V ⊕ Fin k → V ⊕ Fin k) (a : Fin k → V) (i : Fin k) : V → Prop
  | start : Chain f a i (a i)
  | step {p u : V} : Chain f a i p → f (Sum.inl p) = Sum.inl u → u ≠ p → Chain f a i u

variable {f : V ⊕ Fin k → V ⊕ Fin k} {a : Fin k → V}

theorem Chain.inv {i : Fin k} {v : V} (h : Chain f a i v) :
    v = a i ∨ ∃ p, Chain f a i p ∧ f (Sum.inl p) = Sum.inl v ∧ v ≠ p := by
  cases h with
  | start => exact Or.inl rfl
  | step hp hf hne => exact Or.inr ⟨_, hp, hf, hne⟩

/-- A traced vertex is never matched to its own right copy (it has already been entered). -/
theorem Chain.ne_self (hinj : Function.Injective f) (ha : ∀ i, f (Sum.inr i) = Sum.inl (a i))
    {i : Fin k} {v : V} (hv : Chain f a i v) : f (Sum.inl v) ≠ Sum.inl v := by
  intro h
  rcases hv.inv with hva | ⟨p, -, hf, hne⟩
  · subst hva
    exact Sum.inl_ne_inr (hinj (h.trans (ha i).symm))
  · have := Sum.inl.inj (hinj (hf.trans h.symm))
    exact hne this.symm

/-- Traces from distinct sources never meet. -/
theorem Chain.unique (hinj : Function.Injective f)
    (ha : ∀ i, f (Sum.inr i) = Sum.inl (a i))
    {i j : Fin k} {v : V} (hi : Chain f a i v) (hj : Chain f a j v) : i = j := by
  induction hi generalizing j with
  | start =>
    rcases hj.inv with h | ⟨p, -, hf, -⟩
    · exact Sum.inr.inj (hinj ((ha i).trans ((congrArg Sum.inl h).trans (ha j).symm)))
    · exact absurd (hinj (hf.trans (ha i).symm)) Sum.inl_ne_inr
  | @step p u hp hf hne ih =>
    rcases hj.inv with h | ⟨p', hp', hf', -⟩
    · exact absurd (hinj (hf.trans ((congrArg Sum.inl h).trans (ha j).symm))) Sum.inl_ne_inr
    · have hpp : p' = p := Sum.inl.inj (hinj (hf'.trans hf.symm))
      subst hpp
      exact ih hp'

variable [Fintype V] [DecidableEq V]

/-- Tracing lemma (spec 2.3): from a traced vertex `v`, following the matching reaches a
vertex of `B` by a path whose vertices are all traced and avoid `F`; the set `F` records the
already visited vertices, and the two closure hypotheses say that every traced vertex has
its unique predecessor in `F`. -/
theorem chain_walk (G : SimpleGraph V) (A B : Finset V)
    (hinj : Function.Injective f) (ha : ∀ i, f (Sum.inr i) = Sum.inl (a i))
    (hrel : ∀ x, hallRel G A B k x (f x)) (i : Fin k) :
    ∀ (n : ℕ) (F : Finset V) (v : V), (Finset.univ \ F).card ≤ n → Chain f a i v → v ∉ F →
      (∀ w ∈ F, ∀ p, f (Sum.inl p) = Sum.inl w → p ≠ w → p ∈ F) →
      (∀ p, f (Sum.inl p) = Sum.inl v → p ≠ v → p ∈ F) →
      ∃ (b : V) (w : G.Walk v b), w.IsPath ∧ b ∈ B ∧ ∀ x ∈ w.support, x ∉ F ∧ Chain f a i x := by
  intro n
  induction n with
  | zero =>
    intro F v hcard _ hvF _ _
    exfalso
    have hmem : v ∈ Finset.univ \ F := by simp [hvF]
    have := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ n ih =>
    intro F v hcard hv hvF hK hP
    have hrv := hrel (Sum.inl v)
    rcases hfv : f (Sum.inl v) with u | j
    · rw [hfv] at hrv
      have hrv' : u = v ∨ G.Adj v u := hrv
      have hne : u ≠ v := fun h => hv.ne_self hinj ha (by rw [hfv, h])
      have hadj : G.Adj v u := by
        rcases hrv' with h | h
        · exact absurd h hne
        · exact h
      have hF' : (Finset.univ \ insert v F).card ≤ n := by
        have hvmem : v ∈ Finset.univ \ F := by simp [hvF]
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hvmem]
        omega
      have huF : u ∉ F := fun huF => hvF (hK u huF v hfv hne.symm)
      have hu' : u ∉ insert v F := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hne h
        · exact huF h
      have hK' : ∀ w ∈ insert v F, ∀ p, f (Sum.inl p) = Sum.inl w → p ≠ w → p ∈ insert v F := by
        intro w hw p hp hpw
        rcases Finset.mem_insert.mp hw with hwv | hw
        · subst hwv
          exact Finset.mem_insert_of_mem (hP p hp hpw)
        · exact Finset.mem_insert_of_mem (hK w hw p hp hpw)
      have hP' : ∀ p, f (Sum.inl p) = Sum.inl u → p ≠ u → p ∈ insert v F := by
        intro p hp _
        have hpv : p = v := Sum.inl.inj (hinj (hp.trans hfv.symm))
        rw [hpv]
        exact Finset.mem_insert_self _ _
      obtain ⟨b, w', hw', hbB, hsupp⟩ :=
        ih (insert v F) u hF' (Chain.step hv hfv hne) hu' hK' hP'
      have hvw' : v ∉ w'.support := fun hmem => (hsupp v hmem).1 (Finset.mem_insert_self _ _)
      refine ⟨b, SimpleGraph.Walk.cons hadj w', ?_, hbB, ?_⟩
      · exact (SimpleGraph.Walk.cons_isPath_iff hadj w').2 ⟨hw', hvw'⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with hxv | hx
        · subst hxv
          exact ⟨hvF, hv⟩
        · obtain ⟨h1, h2⟩ := hsupp x hx
          exact ⟨fun hxF => h1 (Finset.mem_insert_of_mem hxF), h2⟩
    · rw [hfv] at hrv
      have hvB : v ∈ B := hrv
      refine ⟨v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, hvB, ?_⟩
      intro x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨hvF, hv⟩

end Trace

section Menger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Menger's theorem, vertex form, hard direction** (spec 1.1, `menger_hard`; proof by the
Hall reduction of spec 2.3): if every `A`–`B` separator has at least `k` vertices, there are
`k` pairwise vertex-disjoint `A`–`B` paths. -/
theorem menger_hard (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (h : ∀ X : Finset V, Separates G A B X → k ≤ X.card) :
    Nonempty (DisjointPaths G A B k) := by
  classical
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (hallSets G A B k)).1
      (hall_condition G A B k h)
  have hrel : ∀ x, hallRel G A B k x (f x) := fun x => (mem_hallSets G A B k x (f x)).1 (hf x)
  have hsrc : ∀ i : Fin k, ∃ a : V, a ∈ A ∧ f (Sum.inr i) = Sum.inl a := by
    intro i
    have hr := hrel (Sum.inr i)
    rcases hfi : f (Sum.inr i) with a | j
    · rw [hfi] at hr
      exact ⟨a, hr, rfl⟩
    · rw [hfi] at hr
      exact hr.elim
  choose a haA ha using hsrc
  have hex : ∀ i : Fin k, ∃ (b : V) (w : G.Walk (a i) b), w.IsPath ∧ b ∈ B ∧
      ∀ x ∈ w.support, Chain f a i x := by
    intro i
    obtain ⟨b, w, hw, hbB, hsupp⟩ :=
      chain_walk G A B hinj ha hrel i (Fintype.card V) ∅ (a i)
        (by simp) Chain.start (by simp) (by simp)
        (by
          intro p hp _
          exact absurd (hinj (hp.trans (ha i).symm)) Sum.inl_ne_inr)
    exact ⟨b, w, hw, hbB, fun x hx => (hsupp x hx).2⟩
  choose t w hw hB hC using hex
  exact ⟨{ s := a, t := t, w := w, isPath := hw, hs := haA, ht := hB,
           disj := fun i j x hxi hxj => Chain.unique hinj ha (hC i x hxi) (hC j x hxj) }⟩

/-- Menger's theorem, vertex form, as an equivalence: every separator has at least `k` vertices
iff there are `k` pairwise vertex-disjoint `A`–`B` paths. -/
theorem menger_vertex (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    (∀ X : Finset V, Separates G A B X → k ≤ X.card) ↔ Nonempty (DisjointPaths G A B k) :=
  ⟨menger_hard G A B k, fun ⟨P⟩ => menger_easy G A B k P⟩

end Menger

end Ginibre.Graph
