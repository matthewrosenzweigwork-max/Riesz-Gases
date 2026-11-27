import Mathlib
















namespace Ginibre.Det.CauchyBinet

open Matrix Finset Equiv

noncomputable section

/-- **Cauchy-Binet, all-maps form.** For `A : k × N` over `ℂ`,
`det (A Aᴴ) = Σ_{f : Fin k → Fin N} (∏_a A_{a, f a}) · conj (det A_{·,f})`, where `A_{·,f}` is the
`k × k` matrix with columns `f`. -/
theorem det_mul_conjTranspose_eq_sum_fun {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℂ) :
    (A * Aᴴ).det = ∑ f : Fin k → Fin N,
      (∏ a, A a (f a)) * (starRingEnd ℂ) (A.submatrix id f).det := by
  rw [← det_transpose, det_apply']
  have e1 : ∀ σ : Perm (Fin k), ∏ i, (A * Aᴴ)ᵀ (σ i) i =
      ∑ f : Fin k → Fin N, ∏ i, A i (f i) * (starRingEnd ℂ) (A (σ i) (f i)) := by
    intro σ
    have : ∀ i, (A * Aᴴ)ᵀ (σ i) i = ∑ j : Fin N, A i j * (starRingEnd ℂ) (A (σ i) j) := by
      intro i
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    simp_rw [this]
    rw [Finset.prod_univ_sum]
    simp
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_apply', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_prod]
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  have hs : (starRingEnd ℂ) ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) :=
    map_intCast _ _
  rw [hs]
  ring


/-- Columns repeated implies determinant zero. -/
theorem det_submatrix_eq_zero_of_not_injective {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℂ)
    {f : Fin k → Fin N} (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨a, b, hab, hne⟩ := hf
  exact det_zero_of_column_eq hne (fun r => by simp [hab])

/-- **Cauchy-Binet, injective-map form.**
`det (A Aᴴ) = Σ_{ι : Fin k ↪ Fin N} (∏_a A_{a, ι a}) · conj (det A_{·,ι})`. -/
theorem det_mul_conjTranspose_eq_sum_embedding {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℂ) :
    (A * Aᴴ).det = ∑ ι : Fin k ↪ Fin N,
      (∏ a, A a (ι a)) * (starRingEnd ℂ) (A.submatrix id ι).det := by
  classical
  rw [det_mul_conjTranspose_eq_sum_fun]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
  have h0 : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => ¬ Function.Injective f),
      (∏ a, A a (f a)) * (starRingEnd ℂ) (A.submatrix id f).det = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [det_submatrix_eq_zero_of_not_injective A hf.2]
    simp
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun ι _ => (ι : Fin k → Fin N)) ?_ ?_ ?_ ?_
  · intro ι _; simp [ι.injective]
  · intro ι _ ι' _ h; exact DFunLike.ext _ _ (congrFun h)
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact ⟨⟨f, hf.2⟩, Finset.mem_univ _, rfl⟩
  · intro ι _; rfl


/-- Any two injective maps `Fin k → Fin N` differ by a permutation of `Fin N`. -/
theorem exists_perm_comp_injective {k N : ℕ} {f g : Fin k → Fin N} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ γ : Perm (Fin N), ∀ i, γ (f i) = g i := by
  classical
  let e : {j // j ∈ Set.range f} ≃ {j // j ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f i) ⟨i, rfl⟩]
  have h1 : (Equiv.ofInjective f hf).symm ⟨f i, ⟨i, rfl⟩⟩ = i :=
    (Equiv.ofInjective f hf).symm_apply_eq.2 rfl
  simp only [e, Equiv.trans_apply, h1, Equiv.ofInjective_apply]

/-- The head restriction `σ ↦ σ ∘ castAdd`. -/
def headMap {k n : ℕ} (σ : Perm (Fin (k + n))) : Fin k → Fin (k + n) :=
  fun i => σ (Fin.castAdd n i)

lemma headMap_injective {k n : ℕ} (σ : Perm (Fin (k + n))) : Function.Injective (headMap σ) :=
  σ.injective.comp (Fin.castAdd_injective k n)

/-- Each injective head map has exactly `n!` extensions to a permutation of `Fin (k+n)`. -/
theorem card_headMap_fiber {k n : ℕ} {f : Fin k → Fin (k + n)} (hf : Function.Injective f) :
    (Finset.univ.filter (fun σ : Perm (Fin (k + n)) => headMap σ = f)).card = n.factorial := by
  classical
  set c : (Fin k → Fin (k + n)) → ℕ :=
    fun f => (Finset.univ.filter (fun σ : Perm (Fin (k + n)) => headMap σ = f)).card with hc
  have hconst : ∀ f g, Function.Injective f → Function.Injective g → c f = c g := by
    intro f g hf hg
    obtain ⟨γ, hγ⟩ := exists_perm_comp_injective hf hg
    refine Finset.card_nbij' (fun σ => γ * σ) (fun σ => γ⁻¹ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      simp [headMap, Perm.mul_apply] at hσ ⊢
      rw [show σ (Fin.castAdd n i) = f i from congrFun hσ i, hγ]
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      simp [headMap, Perm.mul_apply] at hσ ⊢
      have : σ (Fin.castAdd n i) = g i := congrFun hσ i
      rw [this, ← hγ]; simp
    · intro σ _; simp
    · intro σ _; simp
  have htot : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (k + n) => Function.Injective f), c f =
      (k + n).factorial := by
    have : ∑ f : Fin k → Fin (k + n), c f = (k + n).factorial := by
      simp only [hc]
      rw [← Finset.card_eq_sum_card_fiberwise (f := headMap) (t := Finset.univ)
        (fun σ _ => Finset.mem_univ _)]
      simp [Fintype.card_perm]
    rw [← this, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective (fun f => c f)]
    have h0 : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (k + n) => ¬ Function.Injective f), c f = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      rw [Finset.mem_filter] at hf
      simp only [hc, Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.2
      intro σ _ h
      exact hf.2 (h ▸ headMap_injective σ)
    rw [h0, add_zero]
  have hD : (Finset.univ.filter (fun f : Fin k → Fin (k + n) => Function.Injective f)).card =
      (k + n).descFactorial k := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin (k + n))),
      Fintype.card_embedding_eq]
    simp
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (k + n) => Function.Injective f), c f =
      (k + n).descFactorial k * c f := by
    rw [Finset.sum_congr rfl (fun g hg => hconst g f (Finset.mem_filter.1 hg).2 hf), Finset.sum_const,
      hD, smul_eq_mul]
  have hfact : n.factorial * (k + n).descFactorial k = (k + n).factorial := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_right k n : k ≤ k + n)
    simpa using this
  have hDpos : 0 < (k + n).descFactorial k := Nat.descFactorial_pos.2 (Nat.le_add_right k n)
  have : (k + n).descFactorial k * c f = (k + n).descFactorial k * n.factorial := by
    rw [← hsum, htot, ← hfact, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hDpos this

/-- Summing a function of the head restriction over all permutations counts each injective head
`n!` times. -/
theorem sum_perm_headMap {k n : ℕ} (G : (Fin k → Fin (k + n)) → ℂ)
    (hG : ∀ f, ¬ Function.Injective f → G f = 0) :
    ∑ σ : Perm (Fin (k + n)), G (headMap σ) = (n.factorial : ℂ) * ∑ f, G f := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := headMap) (t := Finset.univ)
    (fun σ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Function.Injective f
  · have : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (k + n)) => headMap σ = f), G (headMap σ) = G f :=
      fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_headMap_fiber hf]
    simp
  · rw [hG f hf]
    simp only [mul_zero]
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [(Finset.mem_filter.1 hσ).2, hG f hf]


/-- Lift of a permutation of the head `Fin k` to `Fin (k+n)`, fixing the tail pointwise. -/
def liftHead {k n : ℕ} (π : Perm (Fin k)) : Perm (Fin (k + n)) :=
  (finSumFinEquiv (m := k) (n := n)).permCongr (Perm.sumCongr π (1 : Perm (Fin n)))

lemma liftHead_castAdd {k n : ℕ} (π : Perm (Fin k)) (i : Fin k) :
    liftHead (n := n) π (Fin.castAdd n i) = Fin.castAdd n (π i) := by
  simp [liftHead, Equiv.permCongr_apply]

lemma liftHead_natAdd {k n : ℕ} (π : Perm (Fin k)) (j : Fin n) :
    liftHead (n := n) π (Fin.natAdd k j) = Fin.natAdd k j := by
  simp [liftHead, Equiv.permCongr_apply]

lemma sign_liftHead {k n : ℕ} (π : Perm (Fin k)) : Perm.sign (liftHead (n := n) π) = Perm.sign π := by
  simp [liftHead, Perm.sign_permCongr, Perm.sign_sumCongr]

lemma liftHead_injective {k n : ℕ} : Function.Injective (liftHead (k := k) (n := n)) := by
  intro π π' h
  refine Equiv.ext fun i => ?_
  have := congrArg (fun ρ : Perm (Fin (k + n)) => ρ (Fin.castAdd n i)) h
  simp only [liftHead_castAdd] at this
  exact Fin.castAdd_injective k n this

/-- Permutations fixing the tail pointwise are exactly the lifts of head permutations. -/
lemma exists_liftHead_of_fix {k n : ℕ} (ρ : Perm (Fin (k + n)))
    (h : ∀ j : Fin n, ρ (Fin.natAdd k j) = Fin.natAdd k j) : ∃ π : Perm (Fin k), liftHead (n := n) π = ρ := by
  set e : Fin k ⊕ Fin n ≃ Fin (k + n) := finSumFinEquiv
  set ρ' : Perm (Fin k ⊕ Fin n) := e.permCongr.symm ρ with hρ'
  have hρ'apply : ∀ x, ρ' x = e.symm (ρ (e x)) := by
    intro x; simp [hρ', Equiv.permCongr_symm, Equiv.permCongr_apply]
  have hinr : ∀ j : Fin n, ρ' (Sum.inr j) = Sum.inr j := by
    intro j
    rw [hρ'apply]
    have : e (Sum.inr j) = Fin.natAdd k j := by simp [e]
    rw [this, h j]
    simp [e]
  have hmaps : Set.MapsTo ρ' (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j, (hinr j).symm⟩
  have hmaps' := (Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr ρ').2 hmaps
  obtain ⟨⟨π₁, π₂⟩, hπ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps'
  have hπ2 : π₂ = 1 := by
    refine Equiv.ext fun j => ?_
    have := hinr j
    rw [← hπ] at this
    simp only [Equiv.Perm.sumCongrHom_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at this
    simpa using this
  refine ⟨π₁, ?_⟩
  rw [hπ2] at hπ
  have : ρ' = Perm.sumCongr π₁ 1 := by
    rw [← hπ]; rfl
  have : ρ = e.permCongr ρ' := by rw [hρ']; exact (e.permCongr.apply_symm_apply ρ).symm
  rw [this]
  simp only [liftHead]
  rw [‹ρ' = _›]

/-- Reparametrisation of sums over tail-fixing permutations by head permutations. -/
theorem sum_tailFix {k n : ℕ} (g : Perm (Fin (k + n)) → ℂ) :
    ∑ ρ : Perm (Fin (k + n)), (if ∀ j : Fin n, ρ (Fin.natAdd k j) = Fin.natAdd k j then g ρ else 0) =
      ∑ π : Perm (Fin k), g (liftHead (n := n) π) := by
  classical
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun ρ : Perm (Fin (k + n)) => ∀ j : Fin n, ρ (Fin.natAdd k j) = Fin.natAdd k j) =
      Finset.univ.image (liftHead (k := k) (n := n)) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact exists_liftHead_of_fix ρ h
    · rintro ⟨π, rfl⟩ j; exact liftHead_natAdd π j
  rw [this, Finset.sum_image (fun a _ b _ h => liftHead_injective h)]


/-- The sign as a complex number (same definition as `Ginibre.Finite.epsC`). -/
def epsCB {m : ℕ} (σ : Perm (Fin m)) : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

/-- Tail agreement (same definition as `Ginibre.Finite.TailEq`). -/
def TailEqCB {k n : ℕ} (σ τ : Perm (Fin (k + n))) : Prop :=
  ∀ j : Fin n, σ (Fin.natAdd k j) = τ (Fin.natAdd k j)

instance {k n : ℕ} (σ τ : Perm (Fin (k + n))) : Decidable (TailEqCB σ τ) := by
  unfold TailEqCB; infer_instance

/-- Head product `∏_{i<k} A_{i, σ(i)}` (same shape as `Ginibre.Finite.headProd`). -/
def headProdCB {k n : ℕ} (A : Matrix (Fin k) (Fin (k + n)) ℂ) (σ : Perm (Fin (k + n))) : ℂ :=
  ∏ i : Fin k, A i (σ (Fin.castAdd n i))

/-- The Slater sum (same shape as `Ginibre.Finite.slater`, with `A i j = φ_j(p_i)`). -/
def slaterCB {k n : ℕ} (A : Matrix (Fin k) (Fin (k + n)) ℂ) : ℂ :=
  ∑ σ : Perm (Fin (k + n)), ∑ τ : Perm (Fin (k + n)),
    if TailEqCB σ τ then epsCB σ * epsCB τ * headProdCB A σ * (starRingEnd ℂ) (headProdCB A τ) else 0

lemma epsCB_mul_self {m : ℕ} (σ : Perm (Fin m)) : epsCB σ * epsCB σ = 1 := by
  unfold epsCB
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma epsCB_mul {m : ℕ} (σ τ : Perm (Fin m)) : epsCB (σ * τ) = epsCB σ * epsCB τ := by
  unfold epsCB
  rw [map_mul]
  push_cast
  rfl

lemma conj_epsCB {m : ℕ} (σ : Perm (Fin m)) : (starRingEnd ℂ) (epsCB σ) = epsCB σ := map_intCast _ _

/-- The inner (τ) sum for a fixed `σ`: it is `a_σ · conj (det A_{·, σ|head})`. -/
lemma slaterCB_inner {k n : ℕ} (A : Matrix (Fin k) (Fin (k + n)) ℂ) (σ : Perm (Fin (k + n))) :
    ∑ τ : Perm (Fin (k + n)),
      (if TailEqCB σ τ then epsCB σ * epsCB τ * headProdCB A σ * (starRingEnd ℂ) (headProdCB A τ) else 0) =
      headProdCB A σ * (starRingEnd ℂ) (A.submatrix id (headMap σ)).det := by
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  have e1 : ∀ ρ : Perm (Fin (k + n)),
      (if TailEqCB σ (Equiv.mulLeft σ ρ) then epsCB σ * epsCB (Equiv.mulLeft σ ρ) * headProdCB A σ *
        (starRingEnd ℂ) (headProdCB A (Equiv.mulLeft σ ρ)) else 0) =
      (if ∀ j : Fin n, ρ (Fin.natAdd k j) = Fin.natAdd k j then
        headProdCB A σ * (epsCB ρ * (starRingEnd ℂ) (headProdCB A (σ * ρ))) else 0) := by
    intro ρ
    have hiff : TailEqCB σ (Equiv.mulLeft σ ρ) ↔ ∀ j : Fin n, ρ (Fin.natAdd k j) = Fin.natAdd k j := by
      unfold TailEqCB
      refine forall_congr' fun j => ?_
      simp only [Equiv.coe_mulLeft, Perm.mul_apply]
      exact ⟨fun h => (σ.injective h).symm, fun h => by rw [h]⟩
    simp only [hiff]
    split_ifs
    · simp only [Equiv.coe_mulLeft]
      rw [epsCB_mul]
      have := epsCB_mul_self σ
      linear_combination (epsCB ρ * headProdCB A σ * (starRingEnd ℂ) (headProdCB A (σ * ρ))) * this
    · rfl
  simp_rw [e1]
  rw [sum_tailFix (fun ρ => headProdCB A σ * (epsCB ρ * (starRingEnd ℂ) (headProdCB A (σ * ρ))))]
  rw [← Finset.mul_sum]
  congr 1
  have e2 : ∀ π : Perm (Fin k), epsCB (liftHead (n := n) π) * (starRingEnd ℂ) (headProdCB A (σ * liftHead (n := n) π)) =
      (starRingEnd ℂ) (epsCB π * ∏ i, A i (headMap σ (π i))) := by
    intro π
    rw [map_mul, conj_epsCB]
    unfold epsCB
    rw [sign_liftHead]
    congr 2
    unfold headProdCB
    simp only [Perm.mul_apply, liftHead_castAdd, headMap]
  simp_rw [e2]
  rw [← map_sum, ← det_transpose, det_apply']
  rfl

/-- **Slater = `n!` times the Gram determinant.** For `A : k × (k+n)` over `ℂ`,
`slaterCB A = n! · det (A Aᴴ)`. With `A i j = φ_j(p_i)` this is Gaudin's
`slater k n p = n! · det [K_{k+n}(p_i, p_j)]` (`Kfin_gram`). -/
theorem slaterCB_eq {k n : ℕ} (A : Matrix (Fin k) (Fin (k + n)) ℂ) :
    slaterCB A = (n.factorial : ℂ) * (A * Aᴴ).det := by
  unfold slaterCB
  simp_rw [slaterCB_inner]
  have := sum_perm_headMap (k := k) (n := n)
    (fun f => (∏ a, A a (f a)) * (starRingEnd ℂ) (A.submatrix id f).det)
    (fun f hf => by rw [det_submatrix_eq_zero_of_not_injective A hf]; simp)
  simp only [headMap] at this
  unfold headProdCB
  rw [this, det_mul_conjTranspose_eq_sum_fun]

end

end Ginibre.Det.CauchyBinet
