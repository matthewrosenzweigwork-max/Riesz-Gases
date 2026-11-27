import Ginibre.Graph.Paths
















open SimpleGraph

namespace Ginibre.Graph

section CrossSum

/-- Cauchy-Schwarz for a list of increments: `(Σ Δ)² ≤ m Σ Δ²`. -/
theorem list_sq_sum_le (l : List ℝ) : l.sum ^ 2 ≤ l.length * (l.map (fun x => x ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hS : 0 ≤ (t.map (fun x => x ^ 2)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      positivity
    generalize t.sum = s at *
    generalize (t.map (fun x => x ^ 2)).sum = S at *
    rcases Nat.eq_zero_or_pos t.length with h0 | hpos
    · have : t = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp at ih ⊢
      subst ih
      nlinarith
    · have hm : (0 : ℝ) < t.length := by exact_mod_cast hpos
      have key : (t.length : ℝ) * (2 * a * s) ≤ t.length * (t.length * a ^ 2 + S) := by
        nlinarith [sq_nonneg (t.length * a - s)]
      have key2 : 2 * a * s ≤ t.length * a ^ 2 + S := le_of_mul_le_mul_left key hm
      push_cast
      nlinarith

variable {V : Type*} {G : SimpleGraph V}

/-- Sum of squared increments of `F` along the edges (darts) of a walk. -/
def edgeEnergy (F : V → ℝ) {u v : V} (w : G.Walk u v) : ℝ :=
  (w.darts.map (fun d => (F d.snd - F d.fst) ^ 2)).sum

theorem sum_increments (F : V → ℝ) : ∀ {u v : V} (w : G.Walk u v),
    (w.darts.map (fun d => F d.snd - F d.fst)).sum = F v - F u
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    simp [Walk.darts_cons, sum_increments F p]

/-- **Path inequality** (deliverable 1): `(F v - F u)² ≤ m · Σ_e (ΔF)²` for a path with `m` edges. -/
theorem walk_cs (F : V → ℝ) {u v : V} (w : G.Walk u v) :
    (F v - F u) ^ 2 ≤ w.length * edgeEnergy F w := by
  have := list_sq_sum_le (w.darts.map (fun d => F d.snd - F d.fst))
  rw [sum_increments] at this
  simpa [List.map_map, Function.comp_def, edgeEnergy, Walk.length_darts] using this


/-- Cauchy-Schwarz across paths: `x_i ≥ 0`, `x_i² ≤ m_i S_i` give `(Σ x)² ≤ (Σ m)(Σ S)`. -/
theorem sum_cs_paths {ι : Type*} (s : Finset ι) (x m S : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hS : ∀ i ∈ s, 0 ≤ S i) (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, x i ^ 2 ≤ m i * S i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, m i) * ∑ i ∈ s, S i := by
  have h1 : ∀ i ∈ s, x i ≤ Real.sqrt (m i) * Real.sqrt (S i) := by
    intro i hi
    rw [← Real.sqrt_mul (hm i hi)]
    exact Real.le_sqrt_of_sq_le (h i hi)
  calc (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, Real.sqrt (m i) * Real.sqrt (S i)) ^ 2 := by
        apply pow_le_pow_left₀ (Finset.sum_nonneg hx)
        exact Finset.sum_le_sum h1
    _ ≤ (∑ i ∈ s, Real.sqrt (m i) ^ 2) * ∑ i ∈ s, Real.sqrt (S i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1
        · exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hm i hi))
        · exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hS i hi))

theorem edgeEnergy_nonneg (F : V → ℝ) {u v : V} (w : G.Walk u v) : 0 ≤ edgeEnergy F w := by
  unfold edgeEnergy
  apply List.sum_nonneg
  intro x hx
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
  positivity

/-- Vertex-disjoint paths use at most `|V| - k` edges in total. -/
theorem total_length_le [Fintype V] [DecidableEq V] {A B : Finset V} {k : ℕ}
    (P : DisjointPaths G A B k) : ∑ i, (P.w i).length + k ≤ Fintype.card V := by
  have hd : ∀ i, ((P.w i).support.toFinset).card = (P.w i).length + 1 := by
    intro i
    rw [List.toFinset_card_of_nodup (P.isPath i).support_nodup, Walk.length_support]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
      (fun i => (P.w i).support.toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hij (P.disj i j x (by simpa using hx) (by simpa using hx'))
  have h1 := Finset.card_biUnion hdisj
  have h2 : (Finset.univ.biUnion (fun i : Fin k => (P.w i).support.toFinset)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [h1] at h2
  simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h2
  exact h2

/-- **Crossing inequality** (deliverable 2), on `DisjointPaths`: `k` vertex-disjoint crossings whose
endpoint values of `F` differ by at least `c`, in a graph with at most `N` vertices, satisfy
`(k c)² ≤ N · Σ_{crossing edges} (ΔF)²`. -/
theorem crossing_energy [Fintype V] [DecidableEq V] {A B : Finset V} {k : ℕ}
    (P : DisjointPaths G A B k) (F : V → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hF : ∀ i, c ≤ |F (P.t i) - F (P.s i)|) (N : ℕ) (hN : Fintype.card V ≤ N) :
    ((k : ℝ) * c) ^ 2 ≤ N * ∑ i, edgeEnergy F (P.w i) := by
  have hlen : ((∑ i, (P.w i).length : ℕ) : ℝ) ≤ N := by
    have := total_length_le P
    exact_mod_cast (by omega : ∑ i, (P.w i).length ≤ N)
  have h1 := sum_cs_paths (Finset.univ : Finset (Fin k)) (fun i => |F (P.t i) - F (P.s i)|)
    (fun i => ((P.w i).length : ℝ)) (fun i => edgeEnergy F (P.w i)) (fun i _ => by positivity)
    (fun i _ => edgeEnergy_nonneg F _) (fun i _ => abs_nonneg _)
    (fun i _ => by rw [sq_abs]; exact walk_cs F (P.w i))
  have h2 : (k : ℝ) * c ≤ ∑ i, |F (P.t i) - F (P.s i)| := by
    calc (k : ℝ) * c = ∑ _i : Fin k, c := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hF i)
  have h3 : ((k : ℝ) * c) ^ 2 ≤ (∑ i, |F (P.t i) - F (P.s i)|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (∑ i : Fin k, ((P.w i).length : ℝ)) ≤ N := by
    rw [← Nat.cast_sum]; exact hlen
  calc ((k : ℝ) * c) ^ 2 ≤ _ := h3
    _ ≤ _ := h1
    _ ≤ N * ∑ i, edgeEnergy F (P.w i) := by
        apply mul_le_mul_of_nonneg_right h4
        exact Finset.sum_nonneg (fun i _ => edgeEnergy_nonneg F _)


section GridDomination

/-- `q` is the east or north neighbour of `p`. -/
abbrev isEN {n : ℕ} (p q : Box n) : Prop :=
  (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨ (p.2.val + 1 = q.2.val ∧ p.1 = q.1)

/-- The oriented (east or north) edges of the `n × n` grid. -/
def EN (n : ℕ) : Finset (Box n × Box n) := Finset.univ.filter (fun e => isEN e.1 e.2)

/-- East-or-north orientation of an adjacent pair. -/
def orient {n : ℕ} (p q : Box n) : Box n × Box n := if isEN p q then (p, q) else (q, p)

theorem grid4_adj_cases {n : ℕ} {p q : Box n} (h : (grid4 n).Adj p q) : isEN p q ∨ isEN q p := by
  simp only [grid4, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at h
  simp only [isEN]
  rcases h with ⟨h | h, h2⟩ | ⟨h | h, h2⟩
  · left; left; exact ⟨h, h2⟩
  · right; left; exact ⟨h, h2.symm⟩
  · left; right; exact ⟨h, h2⟩
  · right; right; exact ⟨h, h2.symm⟩

theorem orient_mem {n : ℕ} {p q : Box n} (h : (grid4 n).Adj p q) : orient p q ∈ EN n := by
  unfold orient EN
  rw [Finset.mem_filter]
  split_ifs with h1
  · exact ⟨Finset.mem_univ _, h1⟩
  · exact ⟨Finset.mem_univ _, (grid4_adj_cases h).resolve_left h1⟩

theorem orient_eq {n : ℕ} {p q p' q' : Box n} (h : orient p q = orient p' q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  unfold orient at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.ext_iff] at h <;>
    first
    | (left; exact ⟨Prod.ext h.1.1 h.1.2, Prod.ext h.2.1 h.2.2⟩)
    | (right; exact ⟨Prod.ext h.1.1 h.1.2, Prod.ext h.2.1 h.2.2⟩)
    | (left; exact ⟨Prod.ext h.2.1 h.2.2, Prod.ext h.1.1 h.1.2⟩)
    | (right; exact ⟨Prod.ext h.2.1 h.2.2, Prod.ext h.1.1 h.1.2⟩)

theorem card_EN_le (n : ℕ) : (EN n).card ≤ 2 * n ^ 2 := by
  classical
  have hE : (EN n) ⊆ (Finset.univ.filter (fun e : Box n × Box n => e.1.1.val + 1 = e.2.1.val ∧ e.1.2 = e.2.2))
      ∪ (Finset.univ.filter (fun e : Box n × Box n => e.1.2.val + 1 = e.2.2.val ∧ e.1.1 = e.2.1)) := by
    intro e he
    unfold EN at he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases he.2 with h | h
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 : (Finset.univ.filter (fun e : Box n × Box n => e.1.1.val + 1 = e.2.1.val ∧ e.1.2 = e.2.2)).card ≤ n ^ 2 := by
    calc _ ≤ (Finset.univ : Finset (Box n)).card := by
          apply Finset.card_le_card_of_injOn (fun e => e.1)
          · intro e _; exact Finset.mem_coe.2 (Finset.mem_univ _)
          · intro e he e' he' h
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
            have : e.2.1 = e'.2.1 := Fin.ext (by have := congrArg (fun x : Box n => x.1.val) h; simp at this; omega)
            exact Prod.ext h (Prod.ext this (he.2.symm.trans (by rw [show e.1.2 = e'.1.2 from congrArg Prod.snd h]; exact he'.2)))
      _ = n ^ 2 := by simp [sq]
  have h2 : (Finset.univ.filter (fun e : Box n × Box n => e.1.2.val + 1 = e.2.2.val ∧ e.1.1 = e.2.1)).card ≤ n ^ 2 := by
    calc _ ≤ (Finset.univ : Finset (Box n)).card := by
          apply Finset.card_le_card_of_injOn (fun e => e.1)
          · intro e _; exact Finset.mem_coe.2 (Finset.mem_univ _)
          · intro e he e' he' h
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
            have : e.2.2 = e'.2.2 := Fin.ext (by have := congrArg (fun x : Box n => x.2.val) h; simp at this; omega)
            exact Prod.ext h (Prod.ext (he.2.symm.trans (by rw [show e.1.1 = e'.1.1 from congrArg Prod.fst h]; exact he'.2)) this)
      _ = n ^ 2 := by simp [sq]
  calc (EN n).card ≤ _ := Finset.card_le_card hE
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * n ^ 2 := by omega


theorem domination {n : ℕ} {Good : Finset (Box n)} {A B : Finset ↥(↑Good : Set (Box n))} {k : ℕ}
    (P : DisjointPaths ((grid4 n).induce (↑Good : Set (Box n))) A B k) (F : Box n → ℝ)
    (GB : Box n × Box n → Prop) [DecidablePred GB]
    (hGB : ∀ e ∈ EN n, e.1 ∈ Good → e.2 ∈ Good → GB e) :
    ∑ i, edgeEnergy (fun v : ↥(↑Good : Set (Box n)) => F v.1) (P.w i) ≤
      ∑ e ∈ (EN n).filter GB, (F e.2 - F e.1) ^ 2 := by
  classical
  let G := (grid4 n).induce (↑Good : Set (Box n))
  let ψ : G.Dart → Box n × Box n := fun d => orient d.fst.1 d.snd.1
  let H : Box n × Box n → ℝ := fun e => (F e.2 - F e.1) ^ 2
  have hH : ∀ d : G.Dart, (F d.snd.1 - F d.fst.1) ^ 2 = H (ψ d) := by
    intro d
    simp only [ψ, H, orient]
    split_ifs
    · rfl
    · ring
  have hedges : ∀ i, ((P.w i).darts.map SimpleGraph.Dart.edge).Nodup := fun i =>
    (P.isPath i).isTrail.edges_nodup
  have hψinj : ∀ i, ∀ d ∈ (P.w i).darts, ∀ d' ∈ (P.w i).darts, ψ d = ψ d' → d = d' := by
    intro i d hd d' hd' h
    rcases orient_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply SimpleGraph.Dart.ext
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · apply List.inj_on_of_nodup_map (hedges i) hd hd'
      have e1 : d.fst = d'.snd := Subtype.ext h1
      have e2 : d.snd = d'.fst := Subtype.ext h2
      simp only [SimpleGraph.Dart.edge, e1, e2]
      exact Sym2.eq_swap
  have hnodup : ∀ i, ((P.w i).darts.map ψ).Nodup := fun i =>
    List.Nodup.map_on (hψinj i) ((hedges i).of_map _)
  have hEn : ∀ i, edgeEnergy (fun v : ↥(↑Good : Set (Box n)) => F v.1) (P.w i) =
      ∑ e ∈ ((P.w i).darts.map ψ).toFinset, H e := by
    intro i
    rw [List.sum_toFinset _ (hnodup i), List.map_map]
    unfold edgeEnergy
    congr 1
    apply List.map_congr_left
    intro d _
    exact hH d
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
      (fun i => ((P.w i).darts.map ψ).toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 (List.mem_toFinset.1 hei)
    obtain ⟨d', hd', hde'⟩ := List.mem_map.1 (List.mem_toFinset.1 hej)
    apply hij
    have hdd : ψ d = ψ d' := hde.trans hde'.symm
    rcases orient_eq hdd with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.disj i j d.fst (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd)
        (by rw [Subtype.ext h1]; exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd')
    · exact P.disj i j d.fst (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd)
        (by rw [Subtype.ext h1]; exact SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd')
  have hsub : (Finset.univ.biUnion (fun i : Fin k => ((P.w i).darts.map ψ).toFinset)) ⊆
      (EN n).filter GB := by
    intro e he
    obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.1 he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hei)
    have hadj : (grid4 n).Adj d.fst.1 d.snd.1 := d.adj
    have hmem := orient_mem hadj
    have h1 : d.fst.1 ∈ Good := Finset.mem_coe.1 d.fst.2
    have h2 : d.snd.1 ∈ Good := Finset.mem_coe.1 d.snd.2
    rw [Finset.mem_filter]
    refine ⟨hmem, hGB _ hmem ?_ ?_⟩
    · simp only [ψ, orient]; split_ifs <;> assumption
    · simp only [ψ, orient]; split_ifs <;> assumption
  calc ∑ i, edgeEnergy (fun v : ↥(↑Good : Set (Box n)) => F v.1) (P.w i)
      = ∑ i : Fin k, ∑ e ∈ ((P.w i).darts.map ψ).toFinset, H e := Finset.sum_congr rfl (fun i _ => hEn i)
    _ = ∑ e ∈ Finset.univ.biUnion (fun i : Fin k => ((P.w i).darts.map ψ).toFinset), H e :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ e ∈ (EN n).filter GB, H e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => by simp only [H]; positivity)


theorem crossing_energy_grid {n : ℕ} {Good : Finset (Box n)} {A B : Finset ↥(↑Good : Set (Box n))}
    {k : ℕ} (P : DisjointPaths ((grid4 n).induce (↑Good : Set (Box n))) A B k) (F : Box n → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hF : ∀ i, c ≤ |F (P.t i).1 - F (P.s i).1|) :
    ((k : ℝ) * c) ^ 2 ≤ (n : ℝ) ^ 2 *
      ∑ i, edgeEnergy (fun v : ↥(↑Good : Set (Box n)) => F v.1) (P.w i) := by
  classical
  have hN : Fintype.card ↥(↑Good : Set (Box n)) ≤ n ^ 2 := by
    calc _ ≤ Fintype.card (Box n) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = n ^ 2 := by simp [sq]
  have := crossing_energy P (fun v : ↥(↑Good : Set (Box n)) => F v.1) c hc hF (n ^ 2) hN
  simpa using this

/-- **Deterministic energy inequality behind `prop:coercive`** (deliverables 2 and 3 composed).
`⌊n/4⌋` vertex-disjoint good left-right crossings, each with end-to-end difference of `F` at least
`nL/2`, force `n²L²/256 ≤ Σ_{east/north edges with good base} (ΔF)²`, and there are at most `2n²`
such edges. -/
theorem energy_bound_grid {n : ℕ} (hn : 8 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Good : Finset (Box n))
    (P : DisjointPaths ((grid4 n).induce (↑Good : Set (Box n))) (colL Good) (colR Good) (n / 4))
    (F : Box n → ℝ) (hF : ∀ i, (n : ℝ) * L / 2 ≤ |F (P.t i).1 - F (P.s i).1|)
    (GB : Box n × Box n → Prop) [DecidablePred GB]
    (hGB : ∀ e ∈ EN n, e.1 ∈ Good → e.2 ∈ Good → GB e) :
    (n : ℝ) ^ 2 * L ^ 2 / 256 ≤ ∑ e ∈ (EN n).filter GB, (F e.2 - F e.1) ^ 2 ∧
      ((EN n).filter GB).card ≤ 2 * n ^ 2 := by
  refine ⟨?_, (Finset.card_filter_le _ _).trans (card_EN_le n)⟩
  have h1 := crossing_energy_grid P F ((n : ℝ) * L / 2) (by positivity) hF
  have h2 := domination P F GB hGB
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * (n / 4))
  set S := ∑ i, edgeEnergy (fun v : ↥(↑Good : Set (Box n)) => F v.1) (P.w i) with hS
  have hk2 : ((n : ℝ) / 8) ^ 2 ≤ ((n / 4 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : ((n : ℝ) / 8 * ((n : ℝ) * L / 2)) ^ 2 ≤ (((n / 4 : ℕ) : ℝ) * ((n : ℝ) * L / 2)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * L ^ 2 / 256) ≤ (n : ℝ) ^ 2 * S := by
    calc _ = ((n : ℝ) / 8 * ((n : ℝ) * L / 2)) ^ 2 := by ring
      _ ≤ _ := h3
      _ ≤ _ := h1
  have h5 : (n : ℝ) ^ 2 * L ^ 2 / 256 ≤ S := le_of_mul_le_mul_left h4 (by positivity)
  exact h5.trans h2

end GridDomination

end CrossSum

end Ginibre.Graph
