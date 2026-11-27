import Ginibre.Dirichlet.FormTransport
import Ginibre.Dirichlet.FormDomainSemigroup
import Ginibre.Dyn.GinHuntAssociated
import Mathlib.Algebra.Order.Floor.Semifield

/-! Continuity of the existing compact realization from locality of its form. -/

noncomputable section

namespace Ginibre.Dirichlet.LocalHuntContinuity

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal RealInnerProductSpace
open ClosedForm FormTransport
open CadlagExtension (Paths)
open OrdinaryMarkov (eval past measurable_eval)
open ShiftMarkov (shift eval_shift measurable_shift)
open Ginibre.Dyn.GinMarkovProcess (Realization)
open Ginibre.Dyn.GinHuntAssociated (CompactHuntAssociated)

section Secant

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (G : ClosedForm V D)

private theorem solve_one_inner (x : V) (v : D) :
    ⟪G.solve 1 zero_lt_one x, v⟫ = ⟪x, G.incl v⟫ := by
  rw [G.graph_inner]
  linarith [G.solve_spec 1 zero_lt_one x v]

/-- The ordinary bilinear secant, in the original normalization of the form. -/
theorem bilinear_secant (u v : D) :
    Tendsto (fun h : ℝ =>
      h⁻¹ * ⟪G.incl u - G.semigroup h.toNNReal (G.incl u), G.incl v⟫)
      (𝓝[>] 0) (𝓝 (G.energy u v)) := by
  have hs := ((continuous_id.inner continuous_const :
    Continuous (fun w : D => ⟪w, v⟫)).tendsto u).comp (G.form_secant_tendsto u)
  simp only [Function.comp_def, id_eq, real_inner_smul_left, inner_sub_left,
    solve_one_inner] at hs
  have hd : HasDerivAt (fun h : ℝ => 1 - Real.exp (-h)) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_neg (0 : ℝ)).exp) using 1; simp
  have hq : Tendsto (fun h : ℝ => h⁻¹ * (1 - Real.exp (-h))) (𝓝[>] 0) (𝓝 1) := by
    simpa using hd.tendsto_slope_zero_right
  have hp : Tendsto (fun h : ℝ => ⟪G.semigroup h.toNNReal (G.incl u), G.incl v⟫)
      (𝓝[>] 0) (𝓝 ⟪G.incl u, G.incl v⟫) := by
    have hc : Continuous (fun h : ℝ => ⟪G.semigroup h.toNNReal (G.incl u), G.incl v⟫) :=
      ((G.semigroup_continuous (G.incl u)).comp continuous_real_toNNReal).inner continuous_const
    simpa [G.semigroup_zero] using
      ((hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hh := hs.sub (hq.mul hp)
  rw [G.graph_inner, one_mul, add_sub_cancel_left] at hh
  convert hh using 1
  funext h
  rw [inner_sub_left]
  ring

end Secant

section Cutoffs

variable {X D : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (G : ClosedForm (Lp ℝ 2 μ) D)

private def clip (r : ℝ) : ℝ := max 0 (min 1 r)

private theorem clip_shape (r : ℝ) :
    2 * clip (2*r) - clip (4*r) = clip (4*r-1) := by
  unfold clip
  by_cases h₀ : r ≤ 0
  · have ha : 2*r ≤ 0 := by linarith
    have hb : 4*r ≤ 0 := by linarith
    have hc : 4*r-1 ≤ 0 := by linarith
    simp [min_eq_right (ha.trans zero_le_one), min_eq_right (hb.trans zero_le_one),
      min_eq_right (hc.trans zero_le_one), max_eq_left ha, max_eq_left hb, max_eq_left hc]
  · by_cases h₁ : r ≤ 1/4
    · have ha : 0 ≤ 2*r := by linarith
      have hb : 0 ≤ 4*r := by linarith
      have hc : 4*r-1 ≤ 0 := by linarith
      rw [min_eq_right (show 2*r ≤ 1 by linarith), max_eq_right ha,
        min_eq_right (show 4*r ≤ 1 by linarith), max_eq_right hb,
        min_eq_right (hc.trans zero_le_one), max_eq_left hc]
      ring
    · by_cases h₂ : r ≤ 1/2
      · have ha : 0 ≤ 2*r := by linarith
        have hb : 0 ≤ 4*r-1 := by linarith
        rw [min_eq_right (show 2*r ≤ 1 by linarith), max_eq_right ha,
          min_eq_left (show 1 ≤ 4*r by linarith), max_eq_right zero_le_one,
          min_eq_right (show 4*r-1 ≤ 1 by linarith), max_eq_right hb]
        ring
      · rw [min_eq_left (show 1 ≤ 2*r by linarith), min_eq_left (show 1 ≤ 4*r by linarith),
          min_eq_left (show 1 ≤ 4*r-1 by linarith), max_eq_right zero_le_one]
        norm_num

/-- Regularity and the Dirichlet unit clip produce a continuous domain cutoff.
The two clipped multiples implement the threshold without a constant domain vector. -/
theorem exists_cutoff (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    {A O : Set X} (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ (u : D) (f : C(X, ℝ)), ⇑(G.incl u) =ᵐ[μ] f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ EqOn f 1 A ∧ EqOn f 0 Oᶜ := by
  obtain ⟨b, hb₀, hb₁, _⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hA
    (disjoint_left.mpr fun x hxc hx => hxc (hAO hx))
  obtain ⟨g, ⟨v, hv⟩, hdist⟩ := hreg.2.exists_dist_lt b (by norm_num : (0 : ℝ) < 1/4)
  have happrox x : |g x - b x| < 1/4 :=
    (Real.dist_eq (g x) (b x)) ▸ (ContinuousMap.dist_apply_le_dist x).trans_lt (by simpa only [dist_comm] using hdist)
  obtain ⟨u₂, hu₂, _⟩ := hD ((2 : ℝ) • v)
  obtain ⟨u₄, hu₄, _⟩ := hD ((4 : ℝ) • v)
  let f : C(X, ℝ) := ⟨fun x => clip (4*g x-1), by
    unfold clip
    fun_prop⟩
  refine ⟨(2 : ℝ) • u₂ - u₄, f, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, map_smul]
    filter_upwards [hv, hu₂, hu₄, Lp.coeFn_smul (2 : ℝ) (G.incl v),
      Lp.coeFn_smul (4 : ℝ) (G.incl v), Lp.coeFn_smul (2 : ℝ) (G.incl u₂),
      Lp.coeFn_sub ((2 : ℝ) • G.incl u₂) (G.incl u₄)] with x hval h₂ h₄ hs₂ hs₄ ht₂ hsub
    have hh₂ : G.incl u₂ x = clip (2*g x) := by
      simpa only [map_smul, hs₂, Pi.smul_apply, smul_eq_mul, hval, clip] using h₂
    have hh₄ : G.incl u₄ x = clip (4*g x) := by
      simpa only [map_smul, hs₄, Pi.smul_apply, smul_eq_mul, hval, clip] using h₄
    rw [hsub, Pi.sub_apply, ht₂, Pi.smul_apply, smul_eq_mul, hh₂, hh₄]
    exact clip_shape _
  · intro x
    exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  · intro x hx
    have he : b x = 1 := hb₁ hx
    have h := (abs_lt.mp (happrox x)).1
    change clip (4*g x-1) = 1
    rw [clip, min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro x hx
    have he : b x = 0 := hb₀ hx
    have h := (abs_lt.mp (happrox x)).2
    change clip (4*g x-1) = 0
    exact max_eq_left ((min_le_right ..).trans (by linarith))

end Cutoffs

section OffDiagonal

variable {X D : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D] {μ : Measure X} [IsFiniteMeasure μ]
  (G : ClosedForm (Lp ℝ 2 μ) D)
  (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]

private theorem unit_bound_integrable {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hm : Measurable f)
    (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) : Integrable f ν :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (hf x).1]
    exact (hf x).2)

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
private theorem act_unit_bound (K : Kernel X X) [IsMarkovKernel K] {g : X → ℝ}
    (hg : Measurable g) (hgI : ∀ x, g x ∈ Icc (0 : ℝ) 1) (x : X) :
    act K g x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => (hgI y).1), ?_⟩
  simpa [act] using integral_mono (unit_bound_integrable hg hgI) (integrable_const 1)
    (fun y => (hgI y).2) (μ := K x)

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
private theorem row_toReal_le_act (K : Kernel X X) [IsMarkovKernel K] {V : Set X}
    (hV : MeasurableSet V) {g : X → ℝ} (hg : Measurable g)
    (hgI : ∀ x, g x ∈ Icc (0 : ℝ) 1) (hgV : EqOn g 1 V) (x : X) :
    (K x V).toReal ≤ act K g x := by
  rw [← measureReal_def, ← integral_indicator_one hV]
  apply integral_mono ((integrable_const _).indicator hV) (unit_bound_integrable hg hgI)
  intro y
  by_cases hy : y ∈ V
  · rw [indicator_of_mem hy, hgV hy]
    rfl
  · rw [indicator_of_notMem hy]
    exact (hgI y).1

/-- Vanishing energy pairing for domain vectors with disjoint compact
essential supports. This is the locality input for the no-jump argument. -/
def LocalForm : Prop :=
  ∀ (u v : D) (K L : Set X), IsCompact K → IsCompact L → Disjoint K L →
    (∀ᵐ x ∂μ, x ∉ K → G.incl u x = 0) →
    (∀ᵐ x ∂μ, x ∉ L → G.incl v x = 0) → G.energy u v = 0

omit [T2Space X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem localForm_of_levelLocal (hloc : LevelLocal G) : LocalForm G := by
  intro u v K L _ _ hd hu hv
  apply hloc u v 0
  filter_upwards [hu, hv] with x hux hvx
  by_cases hx : x ∈ K
  · exact Or.inr (hvx (Set.disjoint_left.mp hd hx))
  · exact Or.inl (hux hx)

/-- At positive lags the off-diagonal transition mass between sets with separated
closures is little-o of the lag. -/
theorem offDiagonal_tendsto (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (hT : ∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (T t))
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUV : Disjoint (closure U) (closure V)) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ x in U, (T h.toNNReal x V).toReal ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨O₀, P₀, hO₀, hP₀, hUO₀, hVP₀, hOP₀⟩ := normal_separation isClosed_closure isClosed_closure hUV
  obtain ⟨O, hO, hUO, hOc⟩ := normal_exists_closure_subset isClosed_closure hO₀ hUO₀
  obtain ⟨P, hP, hVP, hPc⟩ := normal_exists_closure_subset isClosed_closure hP₀ hVP₀
  have hOP : Disjoint (closure O) (closure P) := hOP₀.mono hOc hPc
  obtain ⟨u, f, huf, hf, hfU, hfO⟩ := exists_cutoff G hD hreg isClosed_closure hO hUO
  obtain ⟨v, g, hvg, hg, hgV, hgP⟩ := exists_cutoff G hD hreg isClosed_closure hP hVP
  have hzero (x : X) : f x = 0 ∨ g x = 0 := by
    by_cases hx : x ∈ O
    · exact Or.inr (hgP (fun hxP => Set.disjoint_left.mp hOP (subset_closure hx) (subset_closure hxP)))
    · exact Or.inl (hfO hx)
  have hE : G.energy v u = 0 := by
    apply hloc v u (closure P) (closure O) isClosed_closure.isCompact isClosed_closure.isCompact hOP.symm
    · exact hvg.mono fun x hx hn => hx.trans (hgP fun hm => hn (subset_closure hm))
    · exact huf.mono fun x hx hn => hx.trans (hfO fun hm => hn (subset_closure hm))
  have hinner : ⟪G.incl v, G.incl u⟫ = 0 := by
    rw [L2.inner_def]
    trans ∫ _ : X, (0 : ℝ) ∂μ
    · apply integral_congr_ae
      filter_upwards [huf, hvg] with x hu hv
      rcases hzero x with hz | hz <;> simp [hu, hv, hz, RCLike.inner_apply]
    · simp
  have hlim : Tendsto (fun h : ℝ =>
      h⁻¹ * ⟪G.semigroup h.toNNReal (G.incl v), G.incl u⟫) (𝓝[>] 0) (𝓝 0) := by
    simpa only [inner_sub_left, hinner, zero_sub, mul_neg, hE, neg_zero, neg_neg] using
      (bilinear_secant G v u).neg
  have htest : MemLp (⇑g) 2 μ := (memLp_congr_ae hvg).mp (Lp.memLp (G.incl v))
  have htest_eq : htest.toLp g = G.incl v := Lp.ext (htest.coeFn_toLp.trans hvg.symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_nonneg (inv_nonneg.mpr hh.le)
      (setIntegral_nonneg hU (fun _ _ => ENNReal.toReal_nonneg))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    let K := T h.toNNReal
    have hrow : ∀ x, act K g x ∈ Icc (0 : ℝ) 1 :=
      act_unit_bound K g.continuous.measurable hg
    have ha : ⇑(G.semigroup h.toNNReal (G.incl v)) =ᵐ[μ] act K g := by
      rw [← htest_eq]
      exact (hT _ (Real.toNNReal_pos.mpr hh) g g.continuous.measurable
        ⟨1, fun x => (abs_of_nonneg (hg x).1).trans_le (hg x).2⟩ htest).2.2
    rw [L2.inner_def, ← integral_indicator hU]
    have hmeas := (K.measurable_coe hV).ennreal_toReal
    have hbound (x : X) : (K x V).toReal ∈ Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
    apply integral_mono_ae ((unit_bound_integrable hmeas hbound).indicator hU) (L2.integrable_inner _ _)
    filter_upwards [ha, huf] with x hx hux
    simp only [RCLike.inner_apply, RCLike.conj_to_real, hx, hux]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, hfU (subset_closure hxU)]
      simpa using row_toReal_le_act K hV g.continuous.measurable hg
        (hgV.mono subset_closure) x
    · rw [indicator_of_notMem hxU]
      exact mul_nonneg (hf x).1 (hrow x).1

end OffDiagonal

section Mesh

private def mesh (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n

private def meshTime (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) * mesh n

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

private theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

private theorem meshTime_succ (n j : ℕ) : meshTime n (j+1) = meshTime n j + mesh n := by
  simp [meshTime, add_mul]

private theorem meshTime_le_horizon {n j M : ℕ} (hj : j ≤ M * 2^n) :
    meshTime n j ≤ (M : ℝ≥0) := by
  have he : ((2 : ℝ≥0)^n) * mesh n = 1 := by
    rw [mesh, inv_pow, mul_inv_cancel₀ (by positivity)]
  calc
    meshTime n j ≤ ((M : ℝ≥0) * 2^n) * mesh n := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast hj
    _ = _ := by rw [mul_assoc, he, mul_one]

/-- Choose the first grid time at or after t and its strict predecessor. -/
private theorem mesh_bracket {t : ℝ≥0} (ht₀ : 0 < t) {M : ℕ} (htM : t ≤ (M : ℝ≥0)) :
    ∃ j : ℕ → ℕ, (∀ n, j n < M * 2^n) ∧
      Tendsto (fun n => meshTime n (j n)) atTop (𝓝[<] t) ∧
      Tendsto (fun n => meshTime n (j n + 1)) atTop (𝓝[≥] t) := by
  let k (n : ℕ) := ⌈t / mesh n⌉₊
  let j (n : ℕ) := k n - 1
  have hk (n : ℕ) : 1 ≤ k n := Nat.one_le_ceil_iff.mpr (div_pos ht₀ (mesh_pos n))
  have hj (n : ℕ) : j n + 1 = k n := Nat.sub_add_cancel (hk n)
  have h₁ (n : ℕ) : meshTime n (j n) < t := by
    apply (lt_div_iff₀ (mesh_pos n)).mp
    apply Nat.lt_ceil.mp
    change j n < k n
    have he := hj n
    omega
  have h₂ (n : ℕ) : t ≤ meshTime n (j n + 1) := by
    exact (div_le_iff₀ (mesh_pos n)).mp (by rw [hj]; exact Nat.le_ceil _)
  have h₃ (n : ℕ) : meshTime n (j n + 1) ≤ t + mesh n := by
    rw [meshTime_succ]
    exact add_le_add_left (h₁ n).le _
  have h₀ (n : ℕ) : t - mesh n ≤ meshTime n (j n) :=
    tsub_le_iff_right.mpr (by rw [← meshTime_succ]; exact h₂ n)
  refine ⟨j, fun n => ?_, tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall h₁⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall h₂⟩⟩
  · have he : (mesh n)⁻¹ = (2 : ℝ≥0)^n := by rw [mesh, inv_pow, inv_inv]
    have hlim : k n ≤ M * 2^n := by
      apply Nat.ceil_le.mpr
      calc
        t / mesh n ≤ (M : ℝ≥0) / mesh n := div_le_div_of_nonneg_right htM zero_le
        _ = ((M * 2^n : ℕ) : ℝ≥0) := by simp [div_eq_mul_inv, he]
    have hh := hj n
    omega
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h₀ (fun n => (h₁ n).le)
    simpa only [tsub_zero] using (Tendsto.sub (tendsto_const_nhds (x := t)) mesh_tendsto)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h₂ h₃
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add mesh_tendsto

variable {X : Type*} [TopologicalSpace X]

/-- The set of càdlàg paths having a discontinuity at some finite time. -/
def badPaths : Set (Paths X) := {w | ¬ Continuous w.val}

private def cross (U V : Set X) (M n : ℕ) : Set (Paths X) :=
  ⋃ j : Fin (M * 2^n), eval (meshTime n j) ⁻¹' U ∩ eval (meshTime n (j.val+1)) ⁻¹' V

private def eventuallyCross (U V : Set X) (M : ℕ) : Set (Paths X) :=
  ⋃ j : ℕ, ⋂ n : ℕ, cross U V M (n+j)

private theorem mem_eventuallyCross {w : Paths X} {U V : Set X} {t : ℝ≥0}
    (ht₀ : 0 < t) {M : ℕ} (htM : t ≤ (M : ℝ≥0)) (hU : IsOpen U) (hV : IsOpen V)
    {x : X} (hx : x ∈ U) (hy : eval t w ∈ V)
    (hl : Tendsto w.val (𝓝[<] t) (𝓝 x)) :
    w ∈ eventuallyCross U V M := by
  obtain ⟨j, hj, hleft, hright⟩ := mesh_bracket ht₀ htM
  have hl' := (hl.comp hleft).eventually (hU.mem_nhds hx)
  have hr' := ((continuousWithinAt_Ioi_iff_Ici.mp (w.property.isRightContinuous t)).tendsto.comp
    hright).eventually (hV.mem_nhds hy)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hl'.and hr')
  refine mem_iUnion.mpr ⟨k, mem_iInter.mpr fun n => ?_⟩
  exact mem_iUnion.mpr ⟨⟨j (n+k), hj (n+k)⟩, hk _ (by omega)⟩

private theorem eventuallyCross_subset_badPaths {U V : Set X} {M : ℕ}
    (hUV : Disjoint (closure U) (closure V)) : eventuallyCross U V M ⊆ badPaths := by
  intro w hw hc
  obtain ⟨k, hk⟩ := mem_iUnion.mp hw
  have h n := mem_iUnion.mp (mem_iInter.mp hk n)
  choose j hj using h
  let s (n : ℕ) := meshTime (n+k) (j n).val
  have hs n : s n ∈ Icc (0 : ℝ≥0) (M : ℝ≥0) :=
    ⟨zero_le, meshTime_le_horizon (j n).isLt.le⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hs
  have htime : Tendsto (fun n => φ n + k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) hφ.tendsto_atTop
  have ht' : Tendsto (fun n => meshTime (φ n+k) ((j (φ n)).val+1)) atTop (𝓝 t) := by
    simpa only [meshTime_succ, add_zero, s, Function.comp_def] using ht.add (mesh_tendsto.comp htime)
  have h₁ : w.val t ∈ closure U := isClosed_closure.mem_of_tendsto
    ((hc.tendsto t).comp ht) (.of_forall fun n => subset_closure (hj (φ n)).1)
  have h₂ : w.val t ∈ closure V := isClosed_closure.mem_of_tendsto
    ((hc.tendsto t).comp ht') (.of_forall fun n => subset_closure (hj (φ n)).2)
  exact Set.disjoint_left.mp hUV h₁ h₂

private def separatedPairs (B : Set (Set X)) :=
  {p : B × B // Disjoint (closure p.1.val) (closure p.2.val)}

private theorem badPaths_eq [T25Space X] {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    (badPaths : Set (Paths X)) =
      ⋃ p : separatedPairs B, ⋃ M : ℕ, eventuallyCross p.val.1.val p.val.2.val M := by
  refine subset_antisymm ?_ (iUnion_subset fun p => iUnion_subset fun _ =>
    eventuallyCross_subset_badPaths p.property)
  intro w hw
  have hn : ∃ t, ¬ ContinuousAt w.val t := by
    simpa only [badPaths, mem_ofPred_eq, continuous_iff_continuousAt, not_forall] using hw
  obtain ⟨t, ht⟩ := hn
  have ht₀ : 0 < t := by
    by_contra! h
    have htzero : t = 0 := le_antisymm h zero_le
    subst t
    exact ht (continuousAt_iff_continuous_left'_right'.mpr ⟨by simp [ContinuousWithinAt], w.property.isRightContinuous 0⟩)
  obtain ⟨x, hx⟩ := w.property.tendsto_nhdsLT t
  have hxne : x ≠ eval t w := by
    intro he
    change x = w.val t at he
    apply ht
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, w.property.isRightContinuous t⟩
    change Tendsto w.val (𝓝[<] t) (𝓝 (w.val t))
    rw [← he]
    exact hx
  obtain ⟨O, hxO, hO, P, hxP, hP, hOP⟩ := exists_open_nhds_disjoint_closure hxne
  obtain ⟨U, hUB, hxU, hUO⟩ := hB.exists_subset_of_mem_open hxO hO
  obtain ⟨V, hVB, hxV, hVP⟩ := hB.exists_subset_of_mem_open hxP hP
  obtain ⟨M, hM⟩ := exists_nat_gt t
  refine mem_iUnion.mpr ⟨⟨⟨⟨U,hUB⟩,⟨V,hVB⟩⟩, hOP.mono (closure_mono hUO) (closure_mono hVP)⟩,
    mem_iUnion.mpr ⟨M, ?_⟩⟩
  exact mem_eventuallyCross ht₀ hM.le (hB.isOpen hUB) (hB.isOpen hVB) hxU hxV hx

variable [MeasurableSpace X]

private theorem measurableSet_cross {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (M n : ℕ) : MeasurableSet (cross U V M n) :=
  MeasurableSet.iUnion fun _ => (measurable_eval _ hU).inter (measurable_eval _ hV)

/-- The discontinuity event is measurable for the existing evaluation σ-field. -/
theorem measurableSet_badPaths [T25Space X] [SecondCountableTopology X] [OpensMeasurableSpace X] :
    MeasurableSet (badPaths : Set (Paths X)) := by
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  let : Countable B := hBc.to_subtype
  let : Countable (separatedPairs B) := by unfold separatedPairs; infer_instance
  rw [badPaths_eq hB]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun n => measurableSet_cross
      (hB.isOpen p.val.1.property).measurableSet (hB.isOpen p.val.2.property).measurableSet M (n+k)

end Mesh

section Probability

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} {G : ClosedForm (Lp ℝ 2 μ) D} {J : G.AnalyticKernels}
  {N : Set X} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S) [IsFiniteMeasure μ]

attribute [local instance] Realization.prob

private abbrev stationaryLaw : Measure (Paths X) := μ.bind R.law

private theorem stationary_transition (h : CompactHuntAssociated R) (t : ℝ≥0)
    {V : Set X} (hV : MeasurableSet V) :
    ∫⁻ x, R.transition t x V ∂μ = μ V := by
  have e := congrArg (fun m : Measure (X × X) => m (univ ×ˢ V)) (h.symmetric t)
  have hswap : Prod.swap ⁻¹' (univ ×ˢ V) = V ×ˢ (univ : Set X) := by ext x; simp
  rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod hV), hswap,
    Measure.compProd_apply_prod hV MeasurableSet.univ, Measure.compProd_apply_prod MeasurableSet.univ hV,
    Measure.restrict_univ] at e
  simpa using e.symm

private theorem stationary_eval (h : CompactHuntAssociated R) (t : ℝ≥0) :
    (stationaryLaw R).map (eval t) = μ := by
  ext V hV
  rw [Measure.map_apply (measurable_eval t) hV, Measure.bind_apply (measurable_eval t hV) R.law.aemeasurable]
  have he (x : X) : R.law x (eval t ⁻¹' V) = R.transition t x V := by
    rw [R.transition_apply, Measure.map_apply (measurable_eval t) hV]
  simp_rw [he]
  exact stationary_transition R h t hV

private theorem joint_eval (h : CompactHuntAssociated R) (t s : ℝ≥0)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    stationaryLaw R (eval t ⁻¹' U ∩ eval (t+s) ⁻¹' V) =
      ∫⁻ x in U, R.transition s x V ∂μ := by
  have ht : Measurable[past t] (eval t : Paths X → X) :=
    Measurable.of_comap_le (le_iSup
      (fun u : {r : ℝ≥0 // r ≤ t} => MeasurableSpace.comap (eval u.val : Paths X → X) inferInstance)
      ⟨t, le_rfl⟩)
  rw [Measure.bind_apply ((measurable_eval t hU).inter (measurable_eval (t+s) hV)) R.law.aemeasurable]
  simp_rw [fun x => R.markov x t s _ (ht hU) V hV, ← R.transition_apply]
  let f := fun x : X => R.transition s x V
  have hm : Measurable f := (R.transition s).measurable_coe hV
  have hi (w : Paths X) : (eval t ⁻¹' U).indicator (f ∘ eval t) w = U.indicator f (eval t w) := by
    by_cases hw : eval t w ∈ U <;> simp [hw]
  simp_rw [← lintegral_indicator (measurable_eval t hU)]
  change (∫⁻ x, (∫⁻ w, (eval t ⁻¹' U).indicator (f ∘ eval t) w ∂(R.law x)) ∂μ) = _
  simp_rw [hi]
  change (∫⁻ x, (∫⁻ w, (U.indicator f ∘ eval t) w ∂(R.law x)) ∂μ) = _
  rw [← Measure.lintegral_bind R.law.aemeasurable
    ((hm.indicator hU).comp (measurable_eval t)).aemeasurable]
  change (∫⁻ w, U.indicator f (eval t w) ∂stationaryLaw R) = _
  rw [← lintegral_map (hm.indicator hU) (measurable_eval t), stationary_eval R h t,
    lintegral_indicator hU]

private theorem measure_cross_le (h : CompactHuntAssociated R) {U V : Set X}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (M n : ℕ) :
    stationaryLaw R (cross U V M n) ≤
      ((M * 2^n : ℕ) : ℝ≥0∞) * ∫⁻ x in U, R.transition (mesh n) x V ∂μ := by
  apply (measure_iUnion_le _).trans_eq
  simp_rw [meshTime_succ, joint_eval R h _ _ hU hV]
  simp [tsum_fintype, nsmul_eq_mul]

variable [CompactSpace X] [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X]

private theorem mesh_real_right : Tendsto (fun n => (mesh n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [Function.comp_def, NNReal.coe_zero] using
    (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp mesh_tendsto,
    .of_forall fun n => by exact mesh_pos n⟩

omit [SecondCountableTopology X] in
private theorem weighted_cross_tendsto (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (h : CompactHuntAssociated R) {U V : Set X}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : Disjoint (closure U) (closure V)) (M : ℕ) :
    Tendsto (fun n => ((M * 2^n : ℕ) : ℝ≥0∞) * ∫⁻ x in U, R.transition (mesh n) x V ∂μ)
      atTop (𝓝 0) := by
  have hl := (offDiagonal_tendsto G R.transition hD hreg hloc h.representsQC hU hV hUV).comp mesh_real_right
  have hl' : Tendsto _ atTop (𝓝 (ENNReal.ofReal ((M : ℝ)*0))) :=
    (ENNReal.continuous_ofReal.tendsto ((M : ℝ)*0)).comp (hl.const_mul (M : ℝ))
  simp only [mul_zero, ENNReal.ofReal_zero] at hl'
  refine hl'.congr' (Eventually.of_forall ?_)
  intro n
  let row := fun x : X => (R.transition (mesh n) x V).toReal
  have hr : ∀ x, row x ∈ Icc (0 : ℝ) 1 :=
    fun _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hi : Integrable row (μ.restrict U) :=
    unit_bound_integrable ((R.transition (mesh n)).measurable_coe hV).ennreal_toReal hr
  have hpow : (((mesh n : ℝ)⁻¹ : ℝ)) = ((2^n : ℕ) : ℝ) := by
    simp [mesh, inv_pow]
  simp only [Function.comp_def, Real.toNNReal_coe]
  change ENNReal.ofReal ((M : ℝ) * ((mesh n : ℝ)⁻¹ * ∫ x in U, row x ∂μ)) = _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => (hr x).1), hpow]
  simp [row, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc, Nat.cast_mul]

omit [SecondCountableTopology X] in
private theorem measure_eventually_cross (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (h : CompactHuntAssociated R) {U V : Set X}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : Disjoint (closure U) (closure V)) (M : ℕ) :
    stationaryLaw R (eventuallyCross U V M) = 0 := by
  have hb := weighted_cross_tendsto R hD hreg hloc h hU hV hUV M
  have hz (j : ℕ) : stationaryLaw R (⋂ n : ℕ, cross U V M (n+j)) = 0 := by
    apply le_antisymm _ bot_le
    have hshift : Tendsto (fun n : ℕ => n+j) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_right ..) tendsto_id
    exact ge_of_tendsto' (hb.comp hshift) fun n =>
      (measure_mono (iInter_subset _ n)).trans (measure_cross_le R h hU hV M (n+j))
  apply le_antisymm ((measure_iUnion_le _).trans_eq _) bot_le
  simp [hz]

/-- The stationary path law puts zero mass on all finite-time discontinuities. -/
theorem stationary_badPaths_null (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (h : CompactHuntAssociated R) :
    (μ.bind R.law) badPaths = 0 := by
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  let : Countable B := hBc.to_subtype
  let : Countable (separatedPairs B) := by unfold separatedPairs; infer_instance
  rw [badPaths_eq hB]
  apply le_antisymm ((measure_iUnion_le _).trans_eq _) bot_le
  have hh (p : separatedPairs B) :
      stationaryLaw R (⋃ M, eventuallyCross p.val.1.val p.val.2.val M) = 0 := by
    apply le_antisymm ((measure_iUnion_le _).trans_eq _) bot_le
    exact ENNReal.tsum_eq_zero.mpr fun M => measure_eventually_cross R hD hreg hloc h
      (hB.isOpen p.val.1.property).measurableSet (hB.isOpen p.val.2.property).measurableSet p.property M
  exact ENNReal.tsum_eq_zero.mpr hh


omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X] in
private theorem badPaths_subset_iUnion_shift :
    (badPaths : Set (Paths X)) ⊆ ⋃ n : ℕ, shift (mesh n) ⁻¹' badPaths := by
  intro w hw
  by_contra h
  apply hw
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨by simp [ContinuousWithinAt], w.property.isRightContinuous 0⟩
  · have ht₀ : 0 < t := pos_iff_ne_zero.mpr ht
    obtain ⟨n, hn⟩ := (mesh_tendsto.eventually (Iio_mem_nhds ht₀)).exists
    have hc : Continuous (shift (mesh n) w).val := by
      by_contra h'
      exact h (mem_iUnion.mpr ⟨n, h'⟩)
    have hsub : Continuous (fun s : ℝ≥0 => s - mesh n) := continuous_id.sub continuous_const
    have hcont : ContinuousAt (fun s : ℝ≥0 => eval (s - mesh n) (shift (mesh n) w)) t :=
      ContinuousAt.comp (x := t) (f := fun s : ℝ≥0 => s - mesh n)
        (hc.continuousAt (x := t - mesh n)) (hsub.continuousAt (x := t))
    apply hcont.congr
    filter_upwards [Ici_mem_nhds hn] with s hs
    rw [eval_shift, add_tsub_cancel_of_le hs]
    rfl

omit [IsFiniteMeasure μ] [CompactSpace X] in
private theorem act_badPaths_eq (t : ℝ≥0) (x : X) :
    ENNReal.ofReal
        (act (R.transition t) (fun z => (R.law z (badPaths : Set (Paths X))).toReal) x) =
      R.law x (shift t ⁻¹' badPaths) := by
  have hB := measurableSet_badPaths (X := X)
  let b := fun z : X => (R.law z (badPaths : Set (Paths X))).toReal
  have hb : Measurable b := (R.law.measurable_coe hB).ennreal_toReal
  have hunit : ∀ z, b z ∈ Icc (0 : ℝ) 1 :=
    fun _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hact := ofReal_integral_eq_lintegral_ofReal
    (μ := R.transition t x) (unit_bound_integrable hb hunit)
    (.of_forall fun z => (hunit z).1)
  have hm := RealizationShift.markov_future_set R x t
    (@MeasurableSet.univ _ (past t)) hB
  simp only [univ_inter, Measure.restrict_univ] at hm
  rw [act, hact, hm, R.transition_apply]
  simp_rw [show ∀ z : X, ENNReal.ofReal (b z) = R.law z badPaths from
    fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact lintegral_map (R.law.measurable_coe hB) (measurable_eval t)

/-- The defect of the actual compact path rows is polar. -/
theorem cap_badPaths_pos (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (h : CompactHuntAssociated R) :
    G.cap {z | 0 < R.law z badPaths} = 0 := by
  have hB := measurableSet_badPaths (X := X)
  have hmass := stationary_badPaths_null R hD hreg hloc h
  rw [Measure.bind_apply hB R.law.aemeasurable] at hmass
  have hzero := (lintegral_eq_zero_iff (R.law.measurable_coe hB)).mp hmass
  let b := fun z : X => (R.law z (badPaths : Set (Paths X))).toReal
  have hmeas : Measurable b := (R.law.measurable_coe hB).ennreal_toReal
  have hu z : b z ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hb : b =ᵐ[μ] (fun _ => 0) := hzero.mono (fun z hz => by simp [b, hz])
  have hLp : MemLp b 2 μ :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (hu z).1]
      exact (hu z).2)
  have hLpFn : ⇑(0 : Lp ℝ 2 μ) =ᵐ[μ] (fun _ => 0) := Lp.coeFn_zero ℝ 2 μ
  have hLp0 : hLp.toLp b = 0 := Lp.ext (hLp.coeFn_toLp.trans (hb.trans hLpFn.symm))
  let A (n : ℕ) := {z | 0 < R.law z (shift (mesh n) ⁻¹' badPaths)}
  have hA n : G.cap (A n) = 0 := by
    have hr := h.representsQC (mesh n) (mesh_pos n) b hmeas
      ⟨1, fun z => (abs_of_nonneg (hu z).1).trans_le (hu z).2⟩ hLp
    have hz : act (R.transition (mesh n)) b =ᵐ[μ] (fun _ => 0) := by
      have he := hr.2.2.symm
      rw [hLp0, map_zero] at he
      exact he.trans hLpFn
    have hp := G.quasiContinuous_unique hD hr.2.1 (QuasiContinuous.const G 0) hz
    apply le_antisymm ((G.cap_mono (b := {z | act (R.transition (mesh n)) b z ≠ 0}) ?_).trans hp.le) bot_le
    intro z hz hzero
    have he := act_badPaths_eq R (mesh n) z
    change ENNReal.ofReal (act (R.transition (mesh n)) b z) = _ at he
    rw [hzero, ENNReal.ofReal_zero] at he
    exact (ne_of_gt hz) he.symm
  have hsub : {z | 0 < R.law z badPaths} ⊆ ⋃ n, A n := by
    intro z hz
    by_contra hnot
    have hn n : R.law z (shift (mesh n) ⁻¹' badPaths) = 0 :=
      le_antisymm (not_lt.mp (fun hp => hnot (mem_iUnion.mpr ⟨n, hp⟩))) bot_le
    have hle : R.law z badPaths ≤ 0 := (measure_mono badPaths_subset_iUnion_shift).trans
      ((measure_iUnion_le _).trans_eq (ENNReal.tsum_eq_zero.mpr hn))
    exact (not_lt.mpr hle) hz
  apply le_antisymm ((G.cap_mono hsub).trans ((G.cap_iUnion_le hD A).trans_eq
    (ENNReal.tsum_eq_zero.mpr hA))) bot_le

omit [IsFiniteMeasure μ] [CompactSpace X] in
/-- The state-space defect used to restrict the subsequent path transport. -/
theorem measurableSet_badStarts : MeasurableSet {z | 0 < R.law z badPaths} :=
  measurableSet_lt measurable_const (R.law.measurable_coe (measurableSet_badPaths (X := X)))

omit [IsFiniteMeasure μ] [CompactSpace X] in
/-- The complement of the defect supports continuous paths on the entire time axis. -/
theorem continuous_paths_of_cap_badPaths_pos (hcap : G.cap {z | 0 < R.law z badPaths} = 0) :
    ∃ Y : Set X, MeasurableSet Y ∧ G.cap Yᶜ = 0 ∧
      ∀ z ∈ Y, ∀ᵐ w ∂(R.law z), Continuous w.val := by
  let A := {z | 0 < R.law z (badPaths : Set (Paths X))}
  refine ⟨Aᶜ, (measurableSet_badStarts R).compl, by simpa only [compl_compl] using hcap, ?_⟩
  intro z hz
  apply ae_iff.mpr
  change R.law z (badPaths : Set (Paths X)) = 0
  exact le_antisymm (not_lt.mp hz) bot_le

/-- A Borel co-polar set of continuous-path starts for the original compact law. -/
theorem continuous_paths_qe (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (hloc : LocalForm G) (h : CompactHuntAssociated R) :
    ∃ Y : Set X, MeasurableSet Y ∧ G.cap Yᶜ = 0 ∧
      ∀ z ∈ Y, ∀ᵐ w ∂(R.law z), Continuous w.val :=
  continuous_paths_of_cap_badPaths_pos R (cap_badPaths_pos R hD hreg hloc h)

end Probability

section Ginibre

open Ginibre.Dyn.ConfQRAssembly Ginibre.Dyn.ConfQuasiRegular
open Ginibre.Dyn.GinHuntAssociated

variable {c : Coordinates GinSupport} {K : ℕ → Set GinSupport}
  {J : (ginCompactForm c).AnalyticKernels} {N : Set c.Space}
  {reg : KernelRegularity.Data (ginCompactForm c) J N}
  {S : RationalSkeleton.Skeleton (ginCompactForm c) J reg}

/-- No jumps for the given compact Ginibre realization, using its own
representation and the locality transported from the unmarked form. -/
theorem ginCompact_cap_badPaths_pos (hrep : ginSupportForm.IsRegularRepresentation c K)
    (R : Realization (ginCompactForm c) J reg S) (hR : CompactHuntAssociated R) :
    (ginCompactForm c).cap {z | 0 < R.law z badPaths} = 0 := by
  obtain ⟨hcpt, hsecond, hmetric, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hrep
  let := hcpt
  let := hsecond
  let := hmetric
  let := hfin
  exact cap_badPaths_pos R hD hreg (localForm_of_levelLocal _ (ginCompact_levelLocal c)) hR

/-- The same compact Ginibre Hunt law has continuous trajectories from a Borel
co-polar set of starts. This concerns its compact representation. -/
theorem ginInf_compactHuntContinuous :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginCompactForm c
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N, ∃ S : RationalSkeleton.Skeleton G J reg,
          ∃ R : Realization G J reg S, R.Y.Nonempty ∧ R.event.Nonempty ∧
            (∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1) ∧
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) ∧
            CompactHuntAssociated R ∧ G.cap {z | 0 < R.law z badPaths} = 0 ∧
            ∃ Y : Set c.Space, MeasurableSet Y ∧ G.cap Yᶜ = 0 ∧
              ∀ z ∈ Y, ∀ᵐ w ∂(R.law z), Continuous w.val := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, R,
    hY, hevent, hmass, hpaths, hR⟩ := ginInf_compactHuntAssociated
  have hdefect := ginCompact_cap_badPaths_pos hrep R hR
  have hrep' := hrep
  obtain ⟨_, hsecond, hmetric, _⟩ := hrep'
  let := hsecond
  let := hmetric
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, R,
    hY, hevent, hmass, hpaths, hR, hdefect, continuous_paths_of_cap_badPaths_pos R hdefect⟩

end Ginibre

end Ginibre.Dirichlet.LocalHuntContinuity
