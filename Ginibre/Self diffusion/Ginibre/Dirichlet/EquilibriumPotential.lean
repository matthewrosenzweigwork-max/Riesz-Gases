import Ginibre.Dirichlet.FormDomainSemigroup
import Ginibre.Dirichlet.QCAlgebra
import Ginibre.Dirichlet.MarkovResolvent
import Ginibre.Dirichlet.RegularKernels

/-! The equilibrium potential of an open window for the graph norm of a
closed Dirichlet form, with quasi-continuous representatives and rational-row excessivity. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (Lp ℝ 2 μ) D)

local notation "V" => Lp ℝ 2 μ

/-- The graph-norm minimizer of the unit obstacle on an open window. -/
structure IsEquilibriumPotential (A : Set X) (u : D) : Prop where
  isOpen : IsOpen A
  admissible : u ∈ F.admissible A
  minimizes : F.cap A = ENNReal.ofReal (‖u‖ ^ 2)

theorem IsEquilibriumPotential.norm_sq_le {A : Set X} {u v : D}
    (hu : F.IsEquilibriumPotential A u) (hv : v ∈ F.admissible A) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖v‖)).mp
  rw [← hu.minimizes, F.cap_eq_capOpen hu.isOpen]
  exact F.capOpen_le hv

private theorem IsEquilibriumPotential.inner_sub_nonneg {A : Set X} {u v : D}
    (hu : F.IsEquilibriumPotential A u) (hv : v ∈ F.admissible A) :
    0 ≤ ⟪u, v - u⟫ := by
  have hmin : ‖u‖ = ⨅ w : F.admissible A, ‖(w : D)‖ := by
    have hb : BddBelow (range fun w : F.admissible A => ‖(w : D)‖) :=
      ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩
    have : Nonempty (F.admissible A) := ⟨⟨u, hu.admissible⟩⟩
    exact le_antisymm (le_ciInf fun w =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu.norm_sq_le F w.property))
      (ciInf_le hb ⟨u, hu.admissible⟩)
  have hp := (norm_eq_iInf_iff_real_inner_le_zero (F.convex_admissible A)
    (u := (0 : D)) hu.admissible).mp (by simpa only [zero_sub, norm_neg] using hmin) v hv
  simpa only [zero_sub, inner_neg_left, neg_nonpos] using hp

theorem IsEquilibriumPotential.unique {A : Set X} {u v : D}
    (hu : F.IsEquilibriumPotential A u) (hv : F.IsEquilibriumPotential A v) : u = v := by
  have huv := hu.inner_sub_nonneg F hv.admissible
  have hvu := hv.inner_sub_nonneg F hu.admissible
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at huv hvu
  rw [show ⟪v, u⟫ = ⟪u, v⟫ from real_inner_comm _ _] at hvu
  have he : ‖u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg ‖u - v‖, norm_sub_sq_real u v]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem existsUnique_equilibriumPotential {A : Set X} (hA : IsOpen A) (hcap : F.cap A < ∞) :
    ∃! u : D, F.IsEquilibriumPotential A u := by
  rw [F.cap_eq_capOpen hA] at hcap
  obtain ⟨u, hu, hmin⟩ := F.capOpen_attained hcap.ne
  have he : F.IsEquilibriumPotential A u := ⟨hA, hu, (F.cap_eq_capOpen hA).trans hmin⟩
  exact ⟨u, he, fun _ hv => hv.unique F he⟩

theorem equilibriumPotential_empty : F.IsEquilibriumPotential ∅ 0 :=
  ⟨isOpen_empty, by simp [admissible], by rw [F.cap_eq_capOpen isOpen_empty]; simp⟩

/-- First variation in any direction nonnegative on the obstacle window. -/
theorem IsEquilibriumPotential.obstacle {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (v : D)
    (hv : ∀ᵐ x ∂μ, x ∈ A → 0 ≤ F.incl v x) :
    0 ≤ ⟪u, v⟫ := by
  have hadd : u + v ∈ F.admissible A := by
    change ∀ᵐ x ∂μ, x ∈ A → 1 ≤ F.incl (u + v) x
    rw [map_add]
    filter_upwards [hu.admissible, hv, Lp.coeFn_add (F.incl u) (F.incl v)] with x hx hy he hA
    rw [he, Pi.add_apply]
    exact (hx hA).trans (le_add_of_nonneg_right (hy hA))
  simpa only [add_sub_cancel_left] using hu.inner_sub_nonneg F hadd

theorem IsEquilibriumPotential.obstacle_eq_zero {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (v : D)
    (hv : ∀ᵐ x ∂μ, x ∈ A → F.incl v x = 0) :
    ⟪u, v⟫ = 0 := by
  have hn : ∀ᵐ x ∂μ, x ∈ A → 0 ≤ F.incl (-v) x := by
    rw [map_neg]
    filter_upwards [hv, Lp.coeFn_neg (F.incl v)] with x hx he hA
    change 0 ≤ (-F.incl v : V) x
    rw [he, Pi.neg_apply, hx hA, neg_zero]
  have hp := hu.obstacle F (-v) hn
  rw [inner_neg_right, neg_nonneg] at hp
  exact le_antisymm hp (hu.obstacle F v (hv.mono fun _ h hx => (h hx).symm.le))

omit [TopologicalSpace X] in
private theorem exists_equilibrium_clip (hD : F.IsDirichlet) (u : D) :
    ∃ v : D, (∀ᵐ x ∂μ, F.incl v x = max 0 (min 1 (F.incl u x))) ∧
      ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  obtain ⟨v, hv, hE⟩ := hD u
  have hnorm : ‖F.incl v‖ ≤ ‖F.incl u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with x hx
    simp only [hx, Real.norm_eq_abs]
    grind [abs_le, le_abs_self, neg_le_abs]
  exact ⟨v, hv, by rw [F.graph_norm_sq, F.graph_norm_sq]; gcongr⟩

theorem IsEquilibriumPotential.unitBox {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) :
    F.incl u ∈ unitBox μ := by
  obtain ⟨v, hv, hnorm⟩ := F.exists_equilibrium_clip hD u
  have hAdm : v ∈ F.admissible A := by
    change ∀ᵐ x ∂μ, x ∈ A → 1 ≤ F.incl v x
    filter_upwards [hv, hu.admissible] with x hx hy hA
    rw [hx, min_eq_left (hy hA), max_eq_right zero_le_one]
  have hmin : F.IsEquilibriumPotential A v :=
    ⟨hu.isOpen, hAdm, le_antisymm
      (by rw [F.cap_eq_capOpen hu.isOpen]; exact F.capOpen_le hAdm)
      ((ENNReal.ofReal_le_ofReal hnorm).trans_eq hu.minimizes.symm)⟩
  rw [hu.unique F hmin]
  change ∀ᵐ x ∂μ, F.incl v x ∈ Icc (0 : ℝ) 1
  exact hv.mono fun _ hx => hx ▸ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem IsEquilibriumPotential.ae_eq_one_on {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) :
    ∀ᵐ x ∂μ, x ∈ A → F.incl u x = 1 := by
  have hb : ∀ᵐ x ∂μ, F.incl u x ∈ Icc (0 : ℝ) 1 := hu.unitBox F hD
  filter_upwards [hb, hu.admissible] with x hx hm hA
  exact le_antisymm hx.2 (hm hA)

theorem IsEquilibriumPotential.mono {A B : Set X} {u v : D}
    (hu : F.IsEquilibriumPotential A u) (hv : F.IsEquilibriumPotential B v)
    (hD : F.IsDirichlet) (hAB : A ⊆ B) :
    F.incl u ≤ F.incl v := by
  let w := u - v
  obtain ⟨p, hp, _⟩ := F.exists_equilibrium_clip hD w
  let n := p - w
  have huBox : ∀ᵐ x ∂μ, F.incl u x ∈ Icc (0 : ℝ) 1 := hu.unitBox F hD
  have hvBox : ∀ᵐ x ∂μ, F.incl v x ∈ Icc (0 : ℝ) 1 := hv.unitBox F hD
  have hw : F.incl w =ᵐ[μ] fun x => F.incl u x - F.incl v x := by
    rw [show w = u - v from rfl, map_sub]
    exact Lp.coeFn_sub _ _
  have hparts : ∀ᵐ x ∂μ, F.incl p x = max 0 (F.incl w x) ∧
      F.incl n x = max 0 (-F.incl w x) ∧ F.incl p x ≤ 1 := by
    have hn : F.incl n =ᵐ[μ] fun x => F.incl p x - F.incl w x := by
      rw [show n = p - w from rfl, map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hp, hn, huBox, hvBox, hw] with x hpx hnx hux hvx hwx
    have hle : F.incl w x ≤ 1 := by rw [hwx]; linarith [hux.2, hvx.1]
    rw [hpx, min_eq_right hle] at hnx ⊢
    refine ⟨rfl, ?_, max_le zero_le_one hle⟩
    by_cases hs : 0 ≤ F.incl w x
    · rw [hnx, max_eq_right hs, max_eq_left (neg_nonpos.mpr hs), sub_self]
    · rw [hnx, max_eq_left (le_of_not_ge hs), max_eq_right (neg_nonneg.mpr (le_of_not_ge hs)),
        zero_sub]
  have hclip (s : ℝ) (hs : 0 ≤ s) : ‖p‖ ^ 2 ≤ ‖p - s • n‖ ^ 2 := by
    obtain ⟨r, hr, hn⟩ := F.exists_equilibrium_clip hD (p - s • n)
    have he : r = p := by
      apply F.injective
      apply Lp.ext
      rw [map_sub, map_smul] at hr
      filter_upwards [hr, hparts, Lp.coeFn_sub (F.incl p) (s • F.incl n),
        Lp.coeFn_smul s (F.incl n)] with x hx hpn hsub hsmul
      change F.incl r x = F.incl p x
      rw [hx, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      by_cases hwx : 0 ≤ F.incl w x
      · rw [hpn.2.1, max_eq_left (neg_nonpos.mpr hwx), mul_zero, sub_zero,
          min_eq_right hpn.2.2, max_eq_right (hpn.1 ▸ le_max_left _ _)]
      · have hp0 : F.incl p x = 0 := hpn.1.trans (max_eq_left (le_of_not_ge hwx))
        have hc : 0 ≤ F.incl n x := hpn.2.1 ▸ le_max_left _ _
        have hnon : 0 - s * F.incl n x ≤ 0 := sub_nonpos.mpr (mul_nonneg hs hc)
        rw [hp0, max_eq_left ((min_le_right _ _).trans hnon)]
    simpa only [he] using hn
  have hpn : ⟪p, n⟫ ≤ 0 := by
    by_contra! hpos
    let s := ⟪p, n⟫ / (‖n‖ ^ 2 + 1)
    have hs : 0 < s := div_pos hpos (by positivity)
    have hsn : s * (‖n‖ ^ 2 + 1) = ⟪p, n⟫ := div_mul_cancel₀ _ (by positivity)
    have h := hclip s hs.le
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le] at h
    nlinarith [sq_nonneg s, mul_pos hs hpos, congrArg (s * ·) hsn]
  have hua : ∀ᵐ x ∂μ, x ∈ A → F.incl p x = 0 := by
    filter_upwards [hparts, hw, huBox, hv.admissible] with x hx hwx hub hAdm ha
    rw [hx.1, hwx, max_eq_left (sub_nonpos.mpr (hub.2.trans (hAdm (hAB ha))))]
  have hvp := hv.obstacle F p (hparts.mono fun _ hx _ => hx.1 ▸ le_max_left _ _)
  have hup := hu.obstacle_eq_zero F p hua
  have hwp : ⟪w, p⟫ ≤ 0 := by
    change ⟪u - v, p⟫ ≤ 0
    rw [inner_sub_left, hup]
    exact sub_nonpos.mpr hvp
  rw [show w = p - n by dsimp [n]; abel, inner_sub_left, real_inner_self_eq_norm_sq,
    show ⟪n, p⟫ = ⟪p, n⟫ from real_inner_comm _ _] at hwp
  have hnorm : ‖p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hp0 : p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hp0ae : F.incl p =ᵐ[μ] (0 : X → ℝ) := by
    rw [hp0, map_zero]
    exact Lp.coeFn_zero _ _ _
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hparts, hw, hp0ae] with x hx hwx hpx
  have hle : F.incl w x ≤ 0 :=
    (le_max_right 0 (F.incl w x)).trans_eq (hx.1.symm.trans hpx)
  rw [hwx] at hle
  exact sub_nonpos.mp hle

section Regular

variable [CompactSpace X]

/-- All windows have finite capacity on a compact regular Dirichlet form. -/
theorem cap_lt_top_of_regularOnCompact (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    (A : Set X) : F.cap A < ∞ := by
  obtain ⟨f, ⟨u, hu⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (hreg.2 (1 : C(X, ℝ))) (1 / 2) (by norm_num)
  have hlarge (x : X) : 1 ≤ 2 * f x := by
    have h := (ContinuousMap.dist_apply_le_dist (f := (1 : C(X, ℝ))) (g := f) x).trans_lt hdist
    change dist (1 : ℝ) (f x) < 1 / 2 at h
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  obtain ⟨one, hone, _⟩ := hD ((2 : ℝ) • u)
  have hval : F.incl ((2 : ℝ) • u) =ᵐ[μ] fun x => 2 * f x := by
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hu.mono fun x hx => by simp [hx])
  have hAdm : one ∈ F.admissible univ := by
    change ∀ᵐ x ∂μ, x ∈ univ → 1 ≤ F.incl one x
    filter_upwards [hone, hval] with x hx hy _
    rw [hx, hy, min_eq_left (hlarge x), max_eq_right zero_le_one]
  exact ((F.cap_le_capOpen isOpen_univ (subset_univ A)).trans
    (F.capOpen_le hAdm)).trans_lt ENNReal.ofReal_lt_top

variable [BorelSpace X]

theorem IsEquilibriumPotential.exists_qrep {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) :
    ∃ e : X → ℝ, F.IsQRep (F.incl u) e ∧ ∀ x, e x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨g, hg⟩ := F.exists_qrep hD hreg.1 u
  let clip (r : ℝ) := max 0 (min 1 r)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hb : ∀ᵐ x ∂μ, F.incl u x ∈ Icc (0 : ℝ) 1 := hu.unitBox F hD
  refine ⟨clip ∘ g, ⟨hclip.measurable.comp hg.1,
    QuasiContinuous.comp_continuous F hg.2.1 hclip, ?_⟩, ?_⟩
  · filter_upwards [hg.2.2, hb] with x hx hbox
    change F.incl u x = max 0 (min 1 (g x))
    rw [← hx, min_eq_right hbox.2, max_eq_right hbox.1]
  · exact fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

end Regular

theorem IsEquilibriumPotential.qe_eq_one_on [BorelSpace X] {A : Set X} {u : D} {e : X → ℝ}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) (he : F.IsQRep (F.incl u) e)
    (hb : ∀ x, e x ∈ Icc (0 : ℝ) 1) :
    F.cap {x | x ∈ A ∧ e x ≠ 1} = 0 := by
  let g : X → ℝ := fun x => e x - 1
  have hqc : F.QuasiContinuous g := QuasiContinuous.comp_continuous F he.2.1
    (continuous_id.sub continuous_const)
  have hpos : ∀ᵐ x ∂μ.restrict A, 0 ≤ g x := by
    refine (ae_restrict_iff' hu.isOpen.measurableSet).mpr ?_
    filter_upwards [he.2.2, hu.ae_eq_one_on F hD] with x hx h1 ha
    change 0 ≤ e x - 1
    rw [← hx, h1 ha, sub_self]
  have hcap := F.quasiContinuous_nonneg_qe_on_open hu.isOpen hqc hpos
  refine le_antisymm ((F.cap_mono ?_).trans hcap.le) zero_le
  exact fun x hx => ⟨hx.1, sub_neg.mpr (lt_of_le_of_ne (hb x).2 hx.2)⟩

/-- Equilibrium seeds are available for every open set on the compact regular representation. -/
theorem exists_equilibriumPotential_qrep [CompactSpace X] [BorelSpace X]
    (hD : F.IsDirichlet) (hreg : F.RegularOnCompact) {A : Set X} (hA : IsOpen A) :
    ∃ (u : D) (e : X → ℝ), F.IsEquilibriumPotential A u ∧ F.IsQRep (F.incl u) e ∧
      (∀ x, e x ∈ Icc (0 : ℝ) 1) ∧ F.cap {x | x ∈ A ∧ e x ≠ 1} = 0 := by
  obtain ⟨u, hu, _⟩ := F.existsUnique_equilibriumPotential hA
    (F.cap_lt_top_of_regularOnCompact hD hreg A)
  obtain ⟨e, he, hb⟩ := hu.exists_qrep F hD hreg
  exact ⟨u, e, hu, he, hb, hu.qe_eq_one_on F hD he hb⟩

theorem IsEquilibriumPotential.mono_qe {A B : Set X} {u v : D} {e f : X → ℝ}
    (hu : F.IsEquilibriumPotential A u) (hv : F.IsEquilibriumPotential B v)
    (hD : F.IsDirichlet) (hAB : A ⊆ B) (he : F.IsQRep (F.incl u) e)
    (hf : F.IsQRep (F.incl v) f) : F.cap {x | f x < e x} = 0 := by
  apply QuasiContinuous.le_qe F hD he.2.1 hf.2.1
  filter_upwards [(Lp.coeFn_le _ _).mpr (hu.mono F hv hD hAB), he.2.2, hf.2.2]
    with x h hex hfx
  rwa [← hex, ← hfx]

omit [TopologicalSpace X] in
private theorem lp_nonneg_of_inner_nonneg {f : V}
    (h : ∀ g : V, 0 ≤ g → 0 ≤ ⟪f, g⟫) : 0 ≤ f := by
  let g := Lp.posPart (-f)
  have hg : g =ᵐ[μ] fun x => max (-f x) 0 := by
    exact (Lp.coeFn_posPart (-f)).trans ((Lp.coeFn_neg f).mono fun x hx => by
      simp only [hx, Pi.neg_apply])
  have hgpos : 0 ≤ g := (Lp.coeFn_nonneg g).mp (hg.mono fun _ hx => hx ▸ le_max_right _ _)
  have hinner : ⟪f, g⟫ = -⟪g, g⟫ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp only [Real.inner_apply, hx]
    by_cases hf : 0 ≤ f x
    · simp [max_eq_right (neg_nonpos.mpr hf)]
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hf))]
      ring
  have h0 := h g hgpos
  rw [hinner, real_inner_self_eq_norm_sq, neg_nonneg] at h0
  have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  apply (Lp.coeFn_nonneg f).mp
  rw [hg0] at hg
  filter_upwards [hg, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hz, Pi.zero_apply] at hx
  exact neg_nonpos.mp ((le_max_left (-f x) 0).trans_eq hx.symm)

/-- Discounted excessivity for all nonnegative real times in value space. -/
theorem IsEquilibriumPotential.semigroup_le {A : Set X} {u : D}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) (t : ℝ≥0) :
    Real.exp (-(t : ℝ)) • F.semigroup t (F.incl u) ≤ F.incl u := by
  apply sub_nonneg.mp
  apply lp_nonneg_of_inner_nonneg
  intro f hf
  let c := Real.exp (-(t : ℝ))
  let g := f - c • F.semigroup t f
  let v := F.solve 1 one_pos g
  have hv : 0 ≤ F.incl v := by
    have hsplit : F.resolvent 1 one_pos f -
        Real.exp (-(t : ℝ)) • F.resolvent 1 one_pos (F.semigroup t f) =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) • F.semigroup s.toNNReal f := by
      simpa only [Real.toNNReal_coe] using F.resolvent_one_sub_discounted f (t := (t : ℝ)) t.2
    change 0 ≤ F.resolvent 1 one_pos (f - Real.exp (-(t : ℝ)) • F.semigroup t f)
    rw [map_sub, map_smul, hsplit]
    let k : ℝ → V := fun s => Real.exp (-s) • F.semigroup s.toNNReal f
    let : IsOrderedModule ℝ V := IsOrderedModule.of_smul_nonneg fun a ha w hw => by
      apply (Lp.coeFn_nonneg _).mp
      filter_upwards [Lp.coeFn_smul a w, (Lp.coeFn_nonneg w).mpr hw] with x hx hp
      rw [hx]
      exact mul_nonneg ha hp
    have hnonneg : 0 ≤ ∫ s in Ioc (0 : ℝ) (t : ℝ), k s := by
      apply integral_nonneg
      intro s
      exact smul_nonneg (Real.exp_nonneg _) ((Lp.coeFn_nonneg _).mp
        (F.semigroup_ae_nonneg hD s.toNNReal ((Lp.coeFn_nonneg f).mpr hf)))
    change 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), k s
    calc
      0 ≤ ∫ s in Ioc (0 : ℝ) (t : ℝ), k s := hnonneg
      _ = ∫ s in (0 : ℝ)..(t : ℝ), k s :=
        (intervalIntegral.integral_of_le (f := k) (μ := volume) t.2).symm
  have hob := hu.obstacle F v ((Lp.coeFn_nonneg _).mpr hv |>.mono fun _ hx _ => hx)
  have hvar := F.solve_spec 1 one_pos g u
  have hpair : ⟪u, v⟫ = ⟪F.incl u, g⟫ := by
    rw [show ⟪u, v⟫ = ⟪v, u⟫ from real_inner_comm _ _, F.graph_inner,
      show ⟪F.incl u, g⟫ = ⟪g, F.incl u⟫ from real_inner_comm _ _]
    simp only [one_mul] at hvar
    linarith
  rw [hpair] at hob
  change 0 ≤ ⟪F.incl u - c • F.semigroup t (F.incl u), f⟫
  change 0 ≤ ⟪F.incl u, f - c • F.semigroup t f⟫ at hob
  rwa [inner_sub_right, real_inner_smul_right, ← F.semigroup_symm,
    ← real_inner_smul_left, ← inner_sub_left] at hob

/-- The actual P7a row acts on the chosen equilibrium version at a fixed positive
rational time. Its excessivity failure set has zero capacity. -/
theorem IsEquilibriumPotential.excessive_qe {A : Set X} {u : D} {e : X → ℝ}
    (hu : F.IsEquilibriumPotential A u) (hD : F.IsDirichlet) (J : F.AnalyticKernels)
    (he : F.IsQRep (F.incl u) e) (hb : ∀ x, e x ∈ Icc (0 : ℝ) 1) (q : PositiveRat) :
    F.cap {x | e x < Real.exp (-(q.val : ℝ)) * act (J.p (ratTime q)) e x} = 0 := by
  have hm : MemLp e 2 μ := (Lp.memLp (F.incl u)).ae_eq he.2.2
  have hto : hm.toLp e = F.incl u := Lp.ext (hm.coeFn_toLp.trans he.2.2.symm)
  have habs : ∃ C : ℝ, ∀ x, |e x| ≤ C := ⟨1, fun x => by
    rw [abs_of_nonneg (hb x).1]; exact (hb x).2⟩
  have hq : 0 < ratTime q := (ratRate q).property
  have hp := J.p_rep (ratTime q) hq e he.1 habs hm
  rw [hto] at hp
  let c := Real.exp (-(q.val : ℝ))
  have hc : F.QuasiContinuous (fun x => c * act (J.p (ratTime q)) e x) :=
    QuasiContinuous.smul F hp.2.1 c
  apply QuasiContinuous.le_qe F hD hc he.2.1
  have hle : c • F.semigroup (ratTime q) (F.incl u) ≤ F.incl u := hu.semigroup_le F hD (ratTime q)
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_smul c (F.semigroup (ratTime q) (F.incl u)),
    hp.2.2, he.2.2] with x h hx hpx hex
  rwa [hx, Pi.smul_apply, smul_eq_mul, hpx, hex] at h

end Ginibre.Dirichlet.ClosedForm
