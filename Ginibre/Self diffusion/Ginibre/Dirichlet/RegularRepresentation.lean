import Ginibre.Dirichlet.Capacity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Transport and regular representation of Dirichlet forms

A measurable embedding induces a unitary pullback on the spaces of values.
Tightness of capacity on compact sets controls the two different open envelopes.
-/
noncomputable section
namespace Ginibre.Dirichlet.ClosedForm
open Filter MeasureTheory Set
open scoped Topology ENNReal RealInnerProductSpace

variable {X Y D : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (Lp ℝ 2 μ) D) {q : X → Y}

private theorem mp (μ : Measure X) (hq : MeasurableEmbedding q) :
    MeasurePreserving q μ (μ.map q) := ⟨hq.measurable,rfl⟩

def pullLp (μ : Measure X) (hq : MeasurableEmbedding q) :
    Lp ℝ 2 (μ.map q) ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  apply LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ q (mp μ hq))
  intro f
  obtain ⟨g, -, hg⟩ := hq.exists_measurable_extend (Lp.stronglyMeasurable f).measurable (fun _ => inferInstance)
  have hm : MemLp g 2 (μ.map q) := hq.memLp_map_measure_iff.mpr (by rw [hg]; exact Lp.memLp f)
  refine ⟨hm.toLp g,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ (mp μ hq)).trans
    ((hq.ae_map_iff.mp hm.coeFn_toLp).mono fun x hx => hx.trans (congrFun hg x))

theorem pullLp_ae (hq : MeasurableEmbedding q) (v : Lp ℝ 2 (μ.map q)) :
    pullLp μ hq v =ᵐ[μ] v ∘ q := Lp.coeFn_compMeasurePreserving _ _

def pushForm (hq : MeasurableEmbedding q) : ClosedForm (Lp ℝ 2 (μ.map q)) D where
  incl := (pullLp μ hq).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp F.incl
  injective := (pullLp μ hq).symm.injective.comp F.injective
  dense := (pullLp μ hq).symm.surjective.denseRange.comp F.dense (pullLp μ hq).symm.continuous
  energy := F.energy
  nonneg := F.nonneg
  graph_inner := fun u v => by simpa using F.graph_inner u v

@[simp] theorem pullLp_pushForm_incl (hq : MeasurableEmbedding q) (u : D) :
    pullLp μ hq ((F.pushForm hq).incl u) = F.incl u := (pullLp μ hq).apply_symm_apply _

theorem pushForm_value (hq : MeasurableEmbedding q) (u : D) :
    (fun x => (F.pushForm hq).incl u (q x)) =ᵐ[μ] F.incl u := by
  have h := (pullLp_ae hq ((F.pushForm hq).incl u)).symm
  simpa [pushForm,Function.comp_def] using h

@[simp] theorem pushForm_energy (hq : MeasurableEmbedding q) (u v : D) :
    (F.pushForm hq).energy u v = F.energy u v := rfl

theorem pushForm_isDirichlet (hq : MeasurableEmbedding q) (h : F.IsDirichlet) :
    (F.pushForm hq).IsDirichlet := by
  intro u
  obtain ⟨v,hv,he⟩ := h u
  refine ⟨v,hq.ae_map_iff.mpr ?_,he⟩
  filter_upwards [F.pushForm_value hq u,F.pushForm_value hq v,hv] with x hx hy hz
  exact hy.trans (hz.trans (by rw [hx]))

theorem pushForm_admissible (hq : MeasurableEmbedding q) (s : Set Y) :
    (F.pushForm hq).admissible s = F.admissible (q ⁻¹' s) := by
  ext u
  change (∀ᵐ y ∂μ.map q, y ∈ s → _) ↔ _
  rw [hq.ae_map_iff]
  apply eventually_congr
  filter_upwards [F.pushForm_value hq u] with x hx
  change (q x ∈ s → _) ↔ (q x ∈ s → _)
  rw [hx]

theorem pushForm_capOpen (hq : MeasurableEmbedding q) (s : Set Y) :
    (F.pushForm hq).capOpen s = F.capOpen (q ⁻¹' s) :=
  congrArg (fun S : Set D => ⨅ u : S, ENNReal.ofReal (‖(u:D)‖^2)) (F.pushForm_admissible hq s)

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- For the inclusion of a closed support, capacity transport does not require
a prior tightness proof on the support. The excluded complement is open and null. -/
theorem pushForm_cap_of_closedEmbedding (hq : MeasurableEmbedding q)
    (he : Topology.IsClosedEmbedding q) (s : Set Y) :
    (F.pushForm hq).cap s = F.cap (q ⁻¹' s) := by
  apply le_antisymm
  · apply le_iInf
    intro O
    let V := (q '' (O.val)ᶜ)ᶜ
    have ho : IsOpen V := (he.isClosedMap _ O.property.1.isClosed_compl).isOpen_compl
    have hs : s ⊆ V := by
      rintro _ hy ⟨x,hx,rfl⟩
      exact hx (O.property.2 hy)
    refine ((F.pushForm hq).cap_le_capOpen ho hs).trans_eq ?_
    rw [F.pushForm_capOpen]
    simp [V,hq.injective.preimage_image]
  · exact le_iInf fun O => (F.cap_le_capOpen (O.property.1.preimage he.continuous)
      (preimage_mono O.property.2)).trans_eq (F.pushForm_capOpen hq O.val).symm

/-- Equality on every set, including sets that meet the added boundary. -/
theorem pushForm_cap (hq : MeasurableEmbedding q) (hc : Continuous q) (h : F.IsDirichlet)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (ht : Tendsto (fun n => F.cap (K n)ᶜ) atTop (𝓝 0)) (s : Set Y) :
    (F.pushForm hq).cap s = F.cap (q ⁻¹' s) := by
  apply le_antisymm
  · apply le_iInf
    intro O
    have ht' : Tendsto (fun n => F.capOpen (O:Set X) + F.cap (K n)ᶜ) atTop (𝓝 (F.capOpen O)) := by
      simpa using tendsto_const_nhds.add ht
    apply ge_of_tendsto' ht'
    intro n
    let V := (q '' (K n \ O.val))ᶜ
    have hV : IsOpen V := (((hK n).diff O.property.1).image hc).isClosed.isOpen_compl
    have hsub : s ⊆ V := by
      rintro _ hy ⟨x,⟨_,hx⟩,rfl⟩
      exact hx (O.property.2 hy)
    refine ((F.pushForm hq).cap_le_capOpen hV hsub).trans ?_
    rw [F.pushForm_capOpen,← F.cap_eq_capOpen (hV.preimage hc),← F.cap_eq_capOpen O.property.1]
    refine (F.cap_mono (b := O.val ∪ (K n)ᶜ) ?_).trans (F.cap_union_le h _ _)
    intro x hx
    by_cases hn : x ∈ K n
    · exact Or.inl (by by_contra ho; exact hx ⟨x,⟨hn,ho⟩,rfl⟩)
    · exact Or.inr hn
  · exact le_iInf fun O => (F.cap_le_capOpen (O.property.1.preimage hc)
      (preimage_mono O.property.2)).trans_eq (F.pushForm_capOpen hq O.val).symm

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem pushForm_supported_image (hq : MeasurableEmbedding q) (s : Set X) :
    (F.pushForm hq).supported (q '' s) = F.supported s := by
  ext u
  change (∀ᵐ y ∂μ.map q, y ∉ q '' s → _) ↔ _
  rw [hq.ae_map_iff]
  apply eventually_congr
  filter_upwards [F.pushForm_value hq u] with x hx
  simp only [hq.injective.mem_set_image,hx]

theorem pushForm_nests (hq : MeasurableEmbedding q) (hc : Continuous q) (h : F.IsDirichlet)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) (hE : F.IsENest K) (ht : F.IsCapNest K) :
    (F.pushForm hq).IsENest (fun n => q '' K n) ∧
      (F.pushForm hq).IsCapNest (fun n => q '' K n) := by
  have hm : Monotone (fun n => q '' K n) := fun _ _ h => image_mono (ht.1 h)
  have hh n := ((hK n).image hc).isClosed
  refine ⟨⟨hm,hh,?_⟩,⟨hm,hh,?_⟩⟩
  · simpa only [F.pushForm_supported_image] using hE.2.2
  · simpa only [F.pushForm_cap hq hc h hK ht.2.2,preimage_compl,
      Set.preimage_image_eq _ hq.injective] using ht.2.2

/-- On the unions of the matched compact pieces the transport is bijective.
Each discarded set has capacity zero for its own closed form. -/
theorem quasiHomeomorph_on_nests (hq : MeasurableEmbedding q) (hc : Continuous q)
    (h : F.IsDirichlet) {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) (ht : F.IsCapNest K) :
    Set.BijOn q (⋃ n, K n) (⋃ n, q '' K n) ∧
    F.cap (⋃ n, K n)ᶜ = 0 ∧ (F.pushForm hq).cap (⋃ n, q '' K n)ᶜ = 0 := by
  rw [← Set.image_iUnion]
  refine ⟨hq.injective.bijOn_image, F.cap_compl_iUnion_eq_zero ht,?_⟩
  rw [F.pushForm_cap hq hc h hK ht.2.2,preimage_compl,Set.preimage_image_eq _ hq.injective]
  exact F.cap_compl_iUnion_eq_zero ht

/-- A continuous injection restricts to a genuine homeomorphism on each compact piece. -/
def compactPieceHomeomorph (hc : Continuous q) (hi : Function.Injective q)
    {K : Set X} (hK : IsCompact K) : K ≃ₜ (q '' K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → (q '' K) := fun x => ⟨q x,mem_image_of_mem _ x.property⟩
  have hf : Continuous f := (hc.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := fun _ _ hh => Subtype.ext (hi (congrArg Subtype.val hh))
  exact (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorphOfSurjective
    (fun ⟨_,x,hx,he⟩ => ⟨⟨x,hx⟩,Subtype.ext he⟩)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem compactPieceHomeomorph_apply (hc : Continuous q) (hi : Function.Injective q)
    {K : Set X} (hK : IsCompact K) (x : K) :
    ((compactPieceHomeomorph hc hi hK x : q '' K) : Y) = q x := rfl

section Coordinates
variable {Z : Type*} [TopologicalSpace Z]

/-- A countable system of bounded real continuous functions, with a bound for each coordinate. -/
structure Coordinates (Z : Type*) [TopologicalSpace Z] where
  gen : ℕ → C(Z,ℝ)
  bound : ℕ → ℝ
  le_bound : ∀ n x, |gen n x| ≤ bound n
  separates : ∀ x y, (∀ n, gen n x = gen n y) → x = y

namespace Coordinates
variable (c : Coordinates Z)

abbrev Cube := (n : ℕ) → Set.Icc (-c.bound n) (c.bound n)

def evaluation (z : Z) : c.Cube := fun n => ⟨c.gen n z,abs_le.mp (c.le_bound n z)⟩

abbrev Space := ↥(closure (range c.evaluation))

instance : CompactSpace c.Space := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def embed : C(Z,c.Space) :=
  ⟨fun z => ⟨c.evaluation z,subset_closure (mem_range_self z)⟩,
    (continuous_pi fun n => (c.gen n).continuous.subtype_mk _).subtype_mk _⟩

theorem injective_embed : Function.Injective c.embed := by
  intro x y he
  exact c.separates x y fun n => congrArg (fun z : c.Space => (z.val n).val) he

theorem dense_embed : DenseRange c.embed :=
  ((denseRange_inclusion_iff subset_closure).2 Subset.rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

instance : MeasurableSpace c.Space := borel _
instance : BorelSpace c.Space := ⟨rfl⟩

theorem measurableEmbedding_embed [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] :
    MeasurableEmbedding c.embed :=
  c.embed.continuous.measurable.measurableEmbedding c.injective_embed

def coordinate (n : ℕ) : C(c.Space,ℝ) :=
  ⟨fun y => (y.val n).val,continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)⟩

theorem coordinate_comp (n : ℕ) : (c.coordinate n).comp c.embed = c.gen n := rfl

def algebra := Algebra.adjoin ℝ (range c.coordinate)

theorem map_algebra :
    c.algebra.map (ContinuousMap.compRightAlgHom ℝ ℝ c.embed) =
      Algebra.adjoin ℝ (range c.gen) := by
  rw [algebra,AlgHom.map_adjoin,← range_comp]
  rfl

theorem dense_algebra : Dense (c.algebra : Set C(c.Space,ℝ)) := by
  have hs : c.algebra.SeparatesPoints := by
    intro x y hne
    have hn : ∃ n, c.coordinate n x ≠ c.coordinate n y := by
      by_contra! hh
      exact hne (Subtype.ext (funext fun n => Subtype.ext (hh n)))
    obtain ⟨n,hn⟩ := hn
    exact ⟨_,⟨c.coordinate n,Algebra.subset_adjoin (mem_range_self n),rfl⟩,hn⟩
  have ht := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints c.algebra hs
  exact fun f => show f ∈ c.algebra.topologicalClosure from (by rw [ht]; trivial)

/-- Source algebra before adjoining constants, as in FOT (C.1). -/
def sourceAlgebra := NonUnitalAlgebra.adjoin ℝ (range c.gen)

theorem bounded_of_mem_sourceAlgebra {f : C(Z,ℝ)} (hf : f ∈ c.sourceAlgebra) :
    ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem _ hf => obtain ⟨n,rfl⟩ := hf; exact ⟨c.bound n,c.le_bound n⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ hf hg =>
    obtain ⟨r,hr⟩ := hf
    obtain ⟨s,hs⟩ := hg
    exact ⟨r+s,fun x => (abs_add_le ..).trans (add_le_add (hr x) (hs x))⟩
  | mul _ _ _ _ hf hg =>
    obtain ⟨r,hr⟩ := hf
    obtain ⟨s,hs⟩ := hg
    exact ⟨r*s,fun x => (abs_mul ..).le.trans (mul_le_mul (hr x) (hs x) (abs_nonneg _) ((abs_nonneg _).trans (hr x)))⟩
  | smul t f _ hf =>
    obtain ⟨r,hr⟩ := hf
    exact ⟨|t| * r,fun x => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hr x) (abs_nonneg _))⟩

theorem sourceAlgebra_le {f : C(Z,ℝ)} (hf : f ∈ c.sourceAlgebra) :
    f ∈ Algebra.adjoin ℝ (range c.gen) := by
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem _ hm => exact Algebra.subset_adjoin hm
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  | smul r _ _ h => exact Subalgebra.smul_mem _ h r

/-- Algebraic unitization on the source. -/
theorem polynomial_decompose {f : C(Z,ℝ)} (hf : f ∈ Algebra.adjoin ℝ (range c.gen)) :
    ∃ a ∈ c.sourceAlgebra, ∃ r : ℝ, ∀ x, f x = a x + r := by
  induction hf using Algebra.adjoin_induction with
  | mem a ha => exact ⟨a,NonUnitalAlgebra.subset_adjoin ℝ ha,0,fun _ => (add_zero _).symm⟩
  | algebraMap r => exact ⟨0,zero_mem _,r,fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha,r,hr⟩ := hf
    obtain ⟨b,hb,s,hs⟩ := hg
    exact ⟨a+b,add_mem ha hb,r+s,fun x => by simp [hr,hs]; ring⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a,ha,r,hr⟩ := hf
    obtain ⟨b,hb,s,hs⟩ := hg
    refine ⟨a*b + s • a + r • b,add_mem (add_mem (mul_mem ha hb)
      (c.sourceAlgebra.smul_mem s ha)) (c.sourceAlgebra.smul_mem r hb),r*s,fun x => ?_⟩
    simp [hr,hs]
    ring

end Coordinates
end Coordinates

/-- A countably generated, point-separating algebra of bounded continuous representatives
satisfying (C.1)–(C.3). The generating coordinates have pointwise separation built in. -/
def ConditionC (c : Coordinates X) : Prop :=
  (∀ f ∈ c.sourceAlgebra, ∃ u : D, F.incl u =ᵐ[μ] f) ∧
  Dense {u : D | ∃ f ∈ c.sourceAlgebra, F.incl u =ᵐ[μ] f} ∧
  ∀ x : X, ∃ f ∈ c.sourceAlgebra, f x ≠ 0

/-- Convert a countably generated algebra as given in FOT (C), without assuming
it contains constants or that its chosen generators already separate points. -/
theorem conditionC_of_nonunital {S : Set C(X,ℝ)} (hs : S.Countable)
    (hb : ∀ f ∈ S, ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hcore : ∀ f ∈ NonUnitalAlgebra.adjoin ℝ S, ∃ u : D, F.incl u =ᵐ[μ] f)
    (hd : Dense {u : D | ∃ f ∈ NonUnitalAlgebra.adjoin ℝ S, F.incl u =ᵐ[μ] f})
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ NonUnitalAlgebra.adjoin ℝ S, f x ≠ f y)
    (hnv : ∀ x : X, ∃ f ∈ NonUnitalAlgebra.adjoin ℝ S, f x ≠ 0) :
    ∃ c : Coordinates X, F.ConditionC c := by
  obtain ⟨g,hg⟩ := (hs.insert (0 : C(X,ℝ))).exists_eq_range (insert_nonempty _ _)
  have hbound n : ∃ B : ℝ, ∀ x, |g n x| ≤ B := by
    have hh : g n ∈ insert 0 S := hg ▸ mem_range_self n
    rcases hh with he|he
    · exact ⟨0,by simp [he]⟩
    · exact hb _ he
  choose b h using hbound
  let c : Coordinates X := {
    gen := g
    bound := b
    le_bound := h
    separates := by
      intro x y he
      by_contra hne
      obtain ⟨f,hf,hxy⟩ := hsep x y hne
      apply hxy
      clear hxy
      induction hf using NonUnitalAlgebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨n,rfl⟩ := hg ▸ (mem_insert_of_mem 0 hf)
        exact he n
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => exact congrArg₂ (·+·) h₁ h₂
      | mul _ _ _ _ h₁ h₂ => exact congrArg₂ (·*·) h₁ h₂
      | smul t _ _ h₁ => exact congrArg (t * ·) h₁ }
  have eqA : c.sourceAlgebra = NonUnitalAlgebra.adjoin ℝ S := by
    change NonUnitalAlgebra.adjoin ℝ (range g) = _
    rw [← hg]
    apply le_antisymm
    · apply NonUnitalAlgebra.adjoin_le
      exact insert_subset (zero_mem _) (NonUnitalAlgebra.subset_adjoin ℝ)
    · apply NonUnitalAlgebra.adjoin_le
      exact (subset_insert _ _).trans (NonUnitalAlgebra.subset_adjoin ℝ)
  exact ⟨c,by simpa only [ConditionC,eqA] using And.intro hcore (And.intro hd hnv)⟩

/-- Convert the pointwise, unital formulation of (C) to countable continuous
coordinates. Adjoining the generator 1 makes its nonunital span contain constants. -/
theorem conditionC_of_pointwise {S : Set (X → ℝ)} (hs : S.Countable)
    (hcore : ∀ f ∈ Algebra.adjoin ℝ S, Continuous f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
      ∃ u : D, F.incl u =ᵐ[μ] f)
    (hd : Dense {u : D | ∃ f ∈ Algebra.adjoin ℝ S, F.incl u =ᵐ[μ] f})
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ Algebra.adjoin ℝ S, f x ≠ f y) :
    ∃ c : Coordinates X, F.ConditionC c := by
  classical
  obtain ⟨g,hg⟩ := (hs.insert (1 : X → ℝ)).exists_eq_range (insert_nonempty _ _)
  have hm n : g n ∈ Algebra.adjoin ℝ S := by
    have h : g n ∈ insert 1 S := hg ▸ mem_range_self n
    rcases h with h|h
    · rw [h]; exact one_mem _
    · exact Algebra.subset_adjoin h
  choose M hM using fun n => (hcore (g n) (hm n)).2.1
  let c : Coordinates X := {
    gen := fun n => ⟨g n,(hcore _ (hm n)).1⟩
    bound := M
    le_bound := hM
    separates := by
      intro x y he
      by_contra hne
      obtain ⟨f,hf,hn⟩ := hsep x y hne
      apply hn
      clear hn
      induction hf using Algebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨n,rfl⟩ := hg ▸ (mem_insert_of_mem 1 hf)
        exact he n
      | algebraMap r => rfl
      | add _ _ _ _ h₁ h₂ => exact congrArg₂ (·+·) h₁ h₂
      | mul _ _ _ _ h₁ h₂ => exact congrArg₂ (·*·) h₁ h₂ }
  obtain ⟨n₁,hn₁⟩ := hg ▸ (mem_insert (1 : X → ℝ) S)
  have lift (f : X → ℝ) (hf : f ∈ Algebra.adjoin ℝ S) :
      ∃ a ∈ c.sourceAlgebra, (a : X → ℝ) = f := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨n,rfl⟩ := hg ▸ (mem_insert_of_mem 1 hf)
      exact ⟨c.gen n,NonUnitalAlgebra.subset_adjoin _ (mem_range_self n),rfl⟩
    | algebraMap r =>
      refine ⟨r • c.gen n₁,c.sourceAlgebra.smul_mem _ (NonUnitalAlgebra.subset_adjoin _ (mem_range_self n₁)),?_⟩
      ext x
      change r * g n₁ x = r
      rw [hn₁]; simp
    | add f f' _ _ h₁ h₂ =>
      obtain ⟨a,ha,rfl⟩ := h₁
      obtain ⟨b,hb,rfl⟩ := h₂
      exact ⟨a+b,add_mem ha hb,rfl⟩
    | mul f f' _ _ h₁ h₂ =>
      obtain ⟨a,ha,rfl⟩ := h₁
      obtain ⟨b,hb,rfl⟩ := h₂
      exact ⟨a*b,mul_mem ha hb,rfl⟩
  refine ⟨c,fun f hf => ?_,hd.mono ?_,fun x => ?_⟩
  · apply (hcore (f : X → ℝ) ?_).2.2
    induction hf using NonUnitalAlgebra.adjoin_induction with
    | mem f hf => obtain ⟨n,rfl⟩ := hf; exact hm n
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | smul t f _ hf => exact (Algebra.adjoin ℝ S).smul_mem hf t
  · rintro u ⟨f,hf,hu⟩
    obtain ⟨a,ha,rfl⟩ := lift f hf
    exact ⟨a,ha,hu⟩
  · refine ⟨c.gen n₁,NonUnitalAlgebra.subset_adjoin _ (mem_range_self n₁),?_⟩
    change g n₁ x ≠ 0
    simp [hn₁]

/-- Nonvanishing continuous algebra representatives give finite capacity locally.
Scaling a square gives an admissible function on a neighborhood of each point. -/
theorem cap_lt_top_of_compact (h : F.IsDirichlet) {c : Coordinates X} (hc : F.ConditionC c)
    {K : Set X} (hK : IsCompact K) : F.cap K < ⊤ := by
  classical
  have hh (x : X) : ∃ O : Set X, x ∈ O ∧ IsOpen O ∧ F.cap O < ⊤ := by
    obtain ⟨f,hf,hn⟩ := hc.2.2 x
    let a := (2/(f x)^2) • (f*f)
    have hmem : a ∈ c.sourceAlgebra := c.sourceAlgebra.smul_mem _ (c.sourceAlgebra.mul_mem hf hf)
    obtain ⟨u,hu⟩ := hc.1 a hmem
    let O := {z : X | 1 < a z}
    have ho : IsOpen O := isOpen_lt continuous_const a.continuous
    refine ⟨O,?_,ho,?_⟩
    · change 1 < 2/(f x)^2 * (f x * f x)
      field_simp
      nlinarith [sq_pos_of_ne_zero hn]
    · refine (F.cap_le_capOpen ho Subset.rfl).trans_lt ((F.capOpen_le (u := u) ?_).trans_lt ENNReal.ofReal_lt_top)
      filter_upwards [hu] with z hz hO
      exact (le_of_lt hO).trans_eq hz.symm
  choose O hO ho hl using hh
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover O ho (fun x _ => mem_iUnion.mpr ⟨x,hO x⟩)
  exact (F.cap_mono ht).trans_lt ((measure_biUnion_finset_le (μ := F.capacityOuterMeasure h) t O).trans_lt
    (ENNReal.sum_lt_top.mpr fun x _ => hl x))

/-- Tight outer one-capacity and condition (C) put the constant one in the domain,
even if the originally specified algebra was nonunital. No zero-energy claim is needed. -/
theorem exists_one_of_tight (h : F.IsDirichlet) {c : Coordinates X} (hc : F.ConditionC c)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (ht : Tendsto (fun n => F.cap (K n)ᶜ) atTop (𝓝 0)) :
    ∃ one : D, ∀ᵐ x ∂μ, F.incl one x = 1 := by
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ from ENNReal.coe_lt_top))).exists
  have hu : F.capOpen univ < ⊤ := by
    rw [← F.cap_eq_capOpen isOpen_univ,← union_compl_self (K n)]
    exact (F.cap_union_le h _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨F.cap_lt_top_of_compact h hc (hK n),hn⟩)
  obtain ⟨u,ha,-⟩ := F.capOpen_attained hu.ne
  obtain ⟨one,hone,-⟩ := h u
  refine ⟨one,?_⟩
  filter_upwards [hone,ha] with x hx hh
  simp [hx,min_eq_left (hh (mem_univ x))]

theorem bounded_dense_of_conditionC {c : Coordinates X} (hc : F.ConditionC c) :
    Dense {u : D | ∃ B : ℝ, ∀ᵐ x ∂μ, |F.incl u x| ≤ B} := by
  refine hc.2.1.mono ?_
  rintro u ⟨f,hf,hu⟩
  obtain ⟨B,hB⟩ := c.bounded_of_mem_sourceAlgebra hf
  exact ⟨B,hu.mono fun x hx => hx ▸ hB x⟩

theorem eNest_of_conditionC (h : F.IsDirichlet) {c : Coordinates X} (hc : F.ConditionC c)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) (ht : F.IsCapNest K) : F.IsENest K := by
  obtain ⟨one,hone⟩ := F.exists_one_of_tight h hc hK ht.2.2
  exact F.eNest_of_capNest_of_bounded h ht one hone (F.bounded_dense_of_conditionC hc)

/-- The two regularity requirements: compactly supported continuous representatives
are graph-dense and uniformly dense among compactly supported continuous functions.
On a compact space every continuous function has compact support. -/
def RegularOnCompact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    {m : Measure Z} (G : ClosedForm (Lp ℝ 2 m) D) : Prop :=
  Dense {u : D | ∃ f : C(Z,ℝ), G.incl u =ᵐ[m] f} ∧
  Dense {f : C(Z,ℝ) | ∃ u : D, G.incl u =ᵐ[m] f}

variable [BorelSpace X] [StandardBorelSpace X]

theorem regular_pushForm (h : F.IsDirichlet) (c : Coordinates X) (hc : F.ConditionC c)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (ht : Tendsto (fun n => F.cap (K n)ᶜ) atTop (𝓝 0)) :
    (F.pushForm c.measurableEmbedding_embed).RegularOnCompact := by
  let q := c.measurableEmbedding_embed
  obtain ⟨one,hone⟩ := F.exists_one_of_tight h hc hK ht
  have transfer (u : D) (f : C(c.Space,ℝ)) (hu : F.incl u =ᵐ[μ] f ∘ c.embed) :
      (F.pushForm q).incl u =ᵐ[μ.map c.embed] f :=
    q.ae_map_iff.mpr ((F.pushForm_value q u).trans hu)
  constructor
  · apply hc.2.1.mono
    rintro u ⟨f,hf,hu⟩
    have hf' := c.sourceAlgebra_le hf
    rw [← c.map_algebra] at hf'
    obtain ⟨g,-,rfl⟩ := hf'
    exact ⟨g,transfer u g hu⟩
  · apply c.dense_algebra.mono
    intro g hg
    let f := (ContinuousMap.compRightAlgHom ℝ ℝ c.embed) g
    have hf : f ∈ Algebra.adjoin ℝ (range c.gen) := c.map_algebra ▸ ⟨g,hg,rfl⟩
    obtain ⟨a,ha,r,hr⟩ := c.polynomial_decompose hf
    obtain ⟨u,hu⟩ := hc.1 a ha
    refine ⟨u+r • one,transfer _ g ?_⟩
    simp only [map_add,map_smul]
    filter_upwards [hu,hone,Lp.coeFn_add (F.incl u) (r • F.incl one),
      Lp.coeFn_smul r (F.incl one)] with x hx hy hsum hsm
    change (F.incl u + r • F.incl one) x = g (c.embed x)
    rw [hsum,Pi.add_apply,hsm,Pi.smul_apply,smul_eq_mul,hx,hy,mul_one]
    exact (hr x).symm

omit [StandardBorelSpace X] in
/-- The pushforward has full support on the entire compactification. -/
theorem representation_fullSupport [μ.IsOpenPosMeasure] (c : Coordinates X) :
    (μ.map c.embed).IsOpenPosMeasure := by
  constructor
  intro O ho hne
  rw [Measure.map_apply c.embed.continuous.measurable ho.measurableSet]
  obtain ⟨_,hx,⟨x,rfl⟩⟩ := c.dense_embed.inter_open_nonempty O ho hne
  exact (ho.preimage c.embed.continuous).measure_ne_zero μ ⟨x,hx⟩

/-- The form, measure, capacity and compact-piece clauses of the representation. -/
def IsRegularRepresentation (c : Coordinates X) (K : ℕ → Set X) : Prop :=
    let q := c.embed
    let m := μ.map q
    let G := F.pushForm c.measurableEmbedding_embed
    CompactSpace c.Space ∧ SecondCountableTopology c.Space ∧
    TopologicalSpace.MetrizableSpace c.Space ∧ TopologicalSpace.SeparableSpace c.Space ∧
    LocallyCompactSpace c.Space ∧
    Continuous q ∧ DenseRange q ∧ MeasurableEmbedding q ∧ m.IsOpenPosMeasure ∧ m.Regular ∧
    IsFiniteMeasure m ∧ G.IsDirichlet ∧ G.RegularOnCompact ∧
    (∀ u, pullLp μ c.measurableEmbedding_embed (G.incl u) = F.incl u) ∧
    (∀ u v, G.energy u v = F.energy u v) ∧
    (∀ A : Set c.Space, G.cap A = F.cap (q ⁻¹' A)) ∧
    (∀ n, IsCompact (K n)) ∧ F.IsCapNest K ∧ F.IsENest K ∧
    G.IsENest (fun n => q '' K n) ∧ G.IsCapNest (fun n => q '' K n) ∧
    (∀ n, IsCompact (q '' K n)) ∧
    (∀ n, ∃ e : K n ≃ₜ (q '' K n), ∀ x, (e x : c.Space) = q x) ∧
    Set.BijOn q (⋃ n, K n) (⋃ n, q '' K n) ∧
    F.cap (⋃ n, K n)ᶜ = 0 ∧ G.cap (⋃ n, q '' K n)ᶜ = 0

/-- Capacity-preserving regular representation with matching compact nests.
The domain Hilbert space on both sides is literally D. -/
theorem regularRepresentation [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : F.IsDirichlet) (c : Coordinates X) (hc : F.ConditionC c)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) (ht : F.IsCapNest K) : F.IsRegularRepresentation c K := by
  let q := c.measurableEmbedding_embed
  have hE := F.eNest_of_conditionC h hc hK ht
  obtain ⟨he,ht'⟩ := F.pushForm_nests q c.embed.continuous h hK hE ht
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,c.embed.continuous,c.dense_embed,q,
    representation_fullSupport (μ := μ) c,inferInstance,inferInstance,F.pushForm_isDirichlet q h,
    F.regular_pushForm h c hc hK ht.2.2,F.pullLp_pushForm_incl q,fun _ _ => rfl,
    F.pushForm_cap q c.embed.continuous h hK ht.2.2,hK,ht,hE,he,ht',fun n => (hK n).image c.embed.continuous,
    (fun n => ⟨compactPieceHomeomorph c.embed.continuous q.injective (hK n),fun _ => rfl⟩),
    F.quasiHomeomorph_on_nests q c.embed.continuous h hK ht⟩

/-- The existence formulation from condition (C) and tight one-capacity. -/
theorem exists_regularRepresentation [T2Space X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : F.IsDirichlet) (hc : ∃ c, F.ConditionC c)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ F.cap Kᶜ < ENNReal.ofReal ε) :
    ∃ c K, F.IsRegularRepresentation c K := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨K,hK,ht⟩ := F.exists_compact_capNest ht
  exact ⟨c,K,F.regularRepresentation h c hc hK ht⟩

end Ginibre.Dirichlet.ClosedForm
