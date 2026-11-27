import Ginibre.Dirichlet.FormSemigroup

/-! # Positive-time smoothing in the form norm

Bounded Yosida orbits dissipate energy. A Hilbert-space minimum-norm argument
passes their uniform graph bound to the strong limit in the value space.
-/

noncomputable section
namespace Ginibre.Dirichlet.ClosedForm
open Filter Set
open scoped Topology RealInnerProductSpace NNReal

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

omit [CompleteSpace V] in
/-- To lift a limit with the same norm bound, minimize the norm on nested
closed convex sets of approximate preimages. -/
private theorem lift_bounded_limit (i : D →L[ℝ] V) (v : ℕ → D) {R : ℝ} {y : V}
    (hb : ∀ n, ‖v n‖ ≤ R) (hy : Tendsto (fun n => i (v n)) atTop (𝓝 y)) :
    ∃ z : D, i z = y ∧ ‖z‖ ≤ R := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let C (n : ℕ) := Metric.closedBall (0 : D) R ∩ i ⁻¹' Metric.closedBall y (ε n)
  have hclosed n : IsClosed (C n) := Metric.isClosed_closedBall.inter
    (Metric.isClosed_closedBall.preimage i.continuous)
  have hconvex n : Convex ℝ (C n) := (convex_closedBall _ _).inter
    ((convex_closedBall y (ε n)).linear_preimage i.toLinearMap)
  have hne n : (C n).Nonempty := by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy (ε n) (by dsimp [ε]; positivity)
    exact ⟨v k, by simpa using hb k, (hk k le_rfl).le⟩
  have hnest {n m : ℕ} (hnm : n ≤ m) : C m ⊆ C n := by
    intro z hz
    refine ⟨hz.1, (show dist (i z) y ≤ ε m from hz.2).trans ?_⟩
    dsimp [ε]
    gcongr
  choose z hz hmin using fun n => exists_norm_eq_iInf_of_complete_convex
    (hne n) (hclosed n).isComplete (hconvex n) (0 : D)
  have hnorm n : ‖z n‖ ≤ R := by simpa using (hz n).1
  let b (n : ℕ) := ‖z n‖ ^ 2
  have hdist {n m : ℕ} (hnm : n ≤ m) : dist (z n) (z m) ^ 2 ≤ b m - b n := by
    have hp := (norm_eq_iInf_iff_real_inner_le_zero (hconvex n) (hz n)).mp
      (hmin n) (z m) (hnest hnm (hz m))
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hp
    rw [dist_eq_norm, norm_sub_sq_real]
    dsimp [b]
    linarith
  have hmono : Monotone b := fun n m hnm => by linarith [hdist hnm, sq_nonneg (dist (z n) (z m))]
  have hbounded : BddAbove (range b) :=
    ⟨R ^ 2, forall_mem_range.mpr fun n => by dsimp [b]; gcongr; exact hnorm n⟩
  have hlim := tendsto_atTop_ciSup hmono hbounded
  have hc : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ k, b k) - b n))
    · intro n m hnm
      exact Real.le_sqrt_of_sq_le ((hdist hnm).trans
        (sub_le_sub_right (le_ciSup hbounded m) _))
    · simpa using (tendsto_const_nhds (x := ⨆ k, b k) |>.sub hlim).sqrt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have hall n : u ∈ C n := (hclosed n).mem_of_tendsto hu
    ((eventually_ge_atTop n).mono fun m hm => hnest hm (hz m))
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : dist (i u) y ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds he fun n => (hall n).2
  exact ⟨u, dist_le_zero.mp hd, by simpa using (hall 0).1⟩

variable (F : ClosedForm V D)

private theorem generator_symmetric (n : ℕ) (u v : V) :
    ⟪F.generator n u, v⟫ = ⟪u, F.generator n v⟫ := by
  let a : ℝ := n + 1
  have ha : 0 < a := by dsimp [a]; positivity
  change ⟪a • (a • F.resolvent a ha u - u), v⟫ = ⟪u, a • (a • F.resolvent a ha v - v)⟫
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    F.resolvent_symm]

/-- Along a bounded-generator orbit w, the derivative of
‖w(s)‖² − 2s ⟪Bw(s),w(s)⟫ is −4s ‖Bw(s)‖². -/
private theorem yosida_dissipation (n : ℕ) (f : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖F.approx n t f‖ ^ 2 - 2 * t*⟪F.generator n (F.approx n t f), F.approx n t f⟫ ≤ ‖f‖ ^ 2 := by
  let B := F.generator n
  let w := fun s : ℝ => F.approx n s f
  have dw s : HasDerivAt w (B (w s)) s := by
    simpa [w, B, approx] using (hasDerivAt_exp_smul_const' (F.generator n) s).clm_apply
      (hasDerivAt_const s f)
  let q := fun s : ℝ => ⟪B (w s), w s⟫
  have dq s : HasDerivAt q (2 * ‖B (w s)‖ ^ 2) s := by
    have dBw : HasDerivAt (fun r => B (w r)) (B (B (w s))) s :=
      B.hasFDerivAt.comp_hasDerivAt s (dw s)
    convert dBw.inner ℝ (dw s) using 1
    rw [F.generator_symmetric n (B (w s)) (w s)]
    change 2 * ‖B (w s)‖^2 = ⟪B (w s), B (w s)⟫ + ⟪B (w s), B (w s)⟫
    rw [real_inner_self_eq_norm_sq]
    ring
  let h := fun s : ℝ => ‖w s‖ ^ 2 - 2 * s * q s
  have dh s : HasDerivAt h (-4 * s * ‖B (w s)‖ ^ 2) s := by
    have d := (dw s).norm_sq.sub (((hasDerivAt_id' s).const_mul 2).mul (dq s))
    convert d using 1
    dsimp [q]
    rw [real_inner_comm (w s) (B (w s))]
    ring
  have hm : AntitoneOn h (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun s _ => (dh s).continuousAt.continuousWithinAt)
    (fun s _ => (dh s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(dh s).deriv]
      have hs0 : 0 ≤ s := interior_subset hs
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs0) (sq_nonneg _))
  have h0 : h 0 = ‖f‖^2 := by simp [h, w, approx]
  exact (hm (by simp : (0 : ℝ) ∈ Ici 0) ht ht).trans_eq h0

private theorem approx_domain_bound (n : ℕ) (f : V) {t : ℝ} (ht : 0 < t) :
    ∃ v : D, F.incl v = F.J n (F.approx n t f) ∧
      ‖v‖ ^ 2 ≤ (1 + (2 * t)⁻¹) * ‖f‖ ^ 2 := by
  let a : ℝ := n + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let w := F.approx n t f
  let j := F.J n w
  let v := F.solve a ha (a • w)
  have hj : F.incl v = j := by
    change F.resolvent a ha (a • w) = a • F.resolvent a ha w
    exact map_smul _ _ _
  have he := F.solve_spec a ha (a • w) v
  change F.energy v v + a * ⟪F.incl v, F.incl v⟫ = _ at he
  rw [hj, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  have hq : F.energy v v ≤ -⟪F.generator n w, w⟫ := by
    change F.energy v v ≤ -⟪a • (j - w), w⟫
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm w j]
    have hp := mul_nonneg ha.le (sq_nonneg ‖w - j‖)
    rw [norm_sub_sq_real] at hp
    linarith
  have hneg := (F.nonneg v).trans hq
  have diss := F.yosida_dissipation n f ht.le
  change ‖w‖^2 - 2 * t*⟪F.generator n w, w⟫ ≤ ‖f‖^2 at diss
  have h1 : ‖w‖^2 ≤ ‖f‖^2 := by nlinarith [mul_nonneg ht.le hneg]
  have h2 : F.energy v v ≤ ‖f‖^2 / (2 * t) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hq ht.le, sq_nonneg ‖w‖]
  refine ⟨v, hj, ?_⟩
  rw [F.graph_norm_sq, hj]
  have hjle : ‖j‖^2 ≤ ‖w‖^2 := by gcongr; exact F.J_bound n w
  rw [div_eq_mul_inv] at h2
  nlinarith

/-- At positive time the form semigroup has a bounded linear lift to the
form Hilbert space, with the graph-norm smoothing estimate. -/
theorem semigroup_smoothing (t : ℝ≥0) (ht : 0 < t) :
    ∃ U : V →L[ℝ] D, F.incl.comp U = F.semigroup t ∧
      ∀ f : V, ‖U f‖ ^ 2 ≤ (1 + (2 * (t : ℝ))⁻¹) * ‖f‖ ^ 2 := by
  classical
  let c : ℝ := 1 + (2 * (t : ℝ))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have lifts (f : V) : ∃ u : D, F.incl u = F.semigroup t f ∧ ‖u‖ ≤ Real.sqrt c * ‖f‖ := by
    choose v hv hb using fun n => F.approx_domain_bound n f (show 0 < (t : ℝ) from ht)
    have hlim := F.tendsto_approx t f
    have hdiff : Tendsto (fun n => F.J n (F.approx n t f - F.semigroup t f)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => F.J_bound n _)
        (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    have hvlim : Tendsto (fun n => F.incl (v n)) atTop (𝓝 (F.semigroup t f)) := by
      simpa only [hv, map_sub, sub_add_cancel, zero_add] using
        hdiff.add (F.tendsto_J (F.semigroup t f))
    apply lift_bounded_limit F.incl v _ hvlim
    intro n
    have hs : ‖v n‖ ≤ Real.sqrt (c * ‖f‖^2) := Real.le_sqrt_of_sq_le (hb n)
    simpa only [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)] using hs
  choose u hu hnorm using lifts
  let L : V →ₗ[ℝ] D :=
    { toFun := u
      map_add' := fun x y => F.injective (by simp only [hu, map_add])
      map_smul' := fun r x => F.injective (by simp only [hu, map_smul, RingHom.id_apply]) }
  refine ⟨L.mkContinuous (Real.sqrt c) hnorm, ?_, ?_⟩
  · ext x
    exact hu x
  · intro x
    change ‖u x‖^2 ≤ c * ‖x‖^2
    calc
      _ ≤ (Real.sqrt c * ‖x‖)^2 := by gcongr; exact hnorm x
      _ = _ := by rw [mul_pow, Real.sq_sqrt hc]

end Ginibre.Dirichlet.ClosedForm
