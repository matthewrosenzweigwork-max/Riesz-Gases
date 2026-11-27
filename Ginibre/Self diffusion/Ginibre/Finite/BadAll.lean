import Ginibre.Finite.BadFin
import Ginibre.Finite.NearColl

/-!
# The finite Ginibre bad-site bound in the bulk

Assemble the occupancy, weighted-count and near-collision estimates for N l.320–345.
The square is placed by an injection into the lattice. Geometric containment of its
occupancy disks in the finite bulk supplies the intensity lower bound of N l.522.
-/

namespace Ginibre.Finite.BadAll

open MeasureTheory Ginibre.Graph
open scoped ENNReal

/-- The three failures of the original good-site condition, on labelled finite configurations. -/
def badSite (N : ℕ) (L M δ : ℝ) (i : ℤ × ℤ) : Set (Fin N → ℂ) :=
  ⋃ t, BadFin.failure N L M (fun j => NearColl.failure L δ (BadFin.siteC L j)) t i

theorem measurableSet_badSite (N : ℕ) (L M δ : ℝ) (i : ℤ × ℤ) :
    MeasurableSet (badSite N L M δ i) := by
  refine MeasurableSet.iUnion fun t => ?_
  fin_cases t
  · change MeasurableSet {x : Fin N → ℂ | ∃ s : Fin 3, ∀ j, x j ∉ BadFin.disk L i s}
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun j =>
      (BadFin.measurableSet_disk L i s).compl.preimage (measurable_pi_apply j)
  · change MeasurableSet {x : Fin N → ℂ | M < ∑ j : Fin N, wa L (BadFin.siteC L i) (x j)}
    have hw : Measurable (wa L (BadFin.siteC L i)) := by
      unfold wa
      fun_prop
    exact measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ => hw.comp (measurable_pi_apply j))
  · exact NearColl.measurableSet_failure N L δ (BadFin.siteC L i)

/-- A gap of 26 grid spacings in one coordinate separates the open witness disks. -/
theorem disjoint_site_balls {L : ℝ} (hL : 0 < L) (A : Finset (ℤ × ℤ)) (hA : SepGrid A) :
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (Metric.ball (BadFin.siteC L i) (12 * L))
      (Metric.ball (BadFin.siteC L j) (12 * L)) := by
  intro i hi j hj hij
  have coord_bound {u v : ℤ} (h : 26 ≤ |u - v|) :
      L * 26 ≤ |L * ((u : ℝ) - (v : ℝ))| := by
    have hreal : (26 : ℝ) ≤ |(u : ℝ) - (v : ℝ)| := by exact_mod_cast h
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hreal hL.le
  have hdist : L * 26 ≤ dist (BadFin.siteC L i) (BadFin.siteC L j) := by
    rw [Complex.dist_eq]
    rcases hA i hi j hj hij with hre | him
    · refine (coord_bound hre).trans ?_
      have he : (BadFin.siteC L i - BadFin.siteC L j).re = L * ((i.1 : ℝ) - (j.1 : ℝ)) := by
        simp [BadFin.siteC, Complex.sub_re]
        ring
      rw [← he]
      exact Complex.abs_re_le_norm _
    · refine (coord_bound him).trans ?_
      have he : (BadFin.siteC L i - BadFin.siteC L j).im = L * ((i.2 : ℝ) - (j.2 : ℝ)) := by
        simp [BadFin.siteC, Complex.sub_im]
        ring
      rw [← he]
      exact Complex.abs_im_le_norm _
  apply Metric.ball_disjoint_ball
  linarith

/-- The concrete separated-site F3 bound in the intersection form used by the assembly. -/
theorem nearCollision_bound (N : ℕ) {L δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Finset (ℤ × ℤ)) (hA : SepGrid A) :
    finLaw N (⋂ i ∈ A, NearColl.failure L δ (BadFin.siteC L i)) ≤
      ENNReal.ofReal ((19806 * L ^ 7 * δ) ^ A.card) := by
  have hset : (⋂ i ∈ A, NearColl.failure L δ (BadFin.siteC L i)) =
      {x : Fin N → ℂ | ∀ i ∈ A, x ∈ NearColl.failure L δ (BadFin.siteC L i)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset, ENNReal.ofReal_pow (by positivity)]
  exact NearColl.failure_bound_19806 A (BadFin.siteC L) N hL hδ0 hδ1
    (disjoint_site_balls (by linarith) A hA)

/-- The common base chosen so that `3 * ε^(1/3) = q^676`. -/
noncomputable def epsilon (q : ℝ) : ℝ := (q ^ 676 / 3) ^ 3

private theorem three_mul_epsilon_cubeRoot (q : ℝ) :
    3 * epsilon q ^ ((1 : ℝ) / 3) = q ^ 676 := by
  have h : 0 ≤ q ^ 676 / 3 := by positivity
  unfold epsilon
  calc 3 * ((q ^ 676 / 3) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)
      = 3 * (q ^ 676 / 3) ^ ((3 : ℝ) * (1 / 3)) := by
        rw [← Real.rpow_natCast (q ^ 676 / 3) (3 : ℕ), ← Real.rpow_mul h]
        norm_num
    _ = q ^ 676 := by
      rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
      ring

/-- Finite bad-site bound on a placed square. Each occupancy disk fits inside the
open bulk disk of radius `sqrt N / 2` by the given center-and-radius inequality. -/
theorem hbad_bulk {n : ℕ} (ι : Box n → ℤ × ℤ) (hι : Function.Injective ι)
    (N : ℕ) (L M δ q : ℝ) (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hO : 3 * Real.exp (-(L ^ 2 / 50)) ≤ epsilon q)
    (hW : Real.exp (Real.exp 17 * L ^ 2 - M) ≤ epsilon q)
    (hC : 19806 * L ^ 7 * δ ≤ epsilon q)
    (hbulk : ∀ v t, ‖BadFin.diskC L (ι v) t‖ + L / 5 ≤ Real.sqrt (N : ℝ) / 2) :
    HBad (finLaw N) (fun v => badSite N L M δ (ι v)) q := by
  let R := Metric.ball (0 : ℂ) (Real.sqrt (N : ℝ) / 2)
  have hplace : ∀ v t, BadFin.disk L (ι v) t ⊆ R := by
    intro v t z hz
    have hd : dist z (BadFin.diskC L (ι v) t) < L / 5 := Metric.mem_ball.1 hz
    have htri := dist_triangle z (BadFin.diskC L (ι v) t) (0 : ℂ)
    simp only [dist_zero_right] at htri
    change z ∈ Metric.ball (0 : ℂ) _
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hd, htri, hbulk v t]
  have hκ : ∀ z ∈ R, (2 * Real.pi)⁻¹ ≤ (Kfin N z z).re := by
    intro z hz
    cases N with
    | zero =>
      simp [R] at hz
    | succ k =>
      exact BadFin.bulk_intensity k z hz
  have hOcc : 3 * Real.exp (-((2 * Real.pi)⁻¹ * (Real.pi * L ^ 2 / 25))) ≤ epsilon q := by
    have he : (2 * Real.pi)⁻¹ * (Real.pi * L ^ 2 / 25) = L ^ 2 / 50 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    rwa [he]
  refine BadFin.hbad_finite ι hι N L M (2 * Real.pi)⁻¹ (epsilon q) q (by linarith) R
    hplace hκ (fun i => NearColl.failure L δ (BadFin.siteC L i)) ?_ hOcc hW
    (by unfold epsilon; positivity) hq0.le hq1.le (three_mul_epsilon_cubeRoot q).le
  intro A hA _
  exact (nearCollision_bound N hL hδ0 hδ1 A hA).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hC _))

/-- The three numeric side conditions admit parameters depending only on `q`. -/
theorem exists_parameters {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ L M δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ δ < 1 ∧
      3 * Real.exp (-(L ^ 2 / 50)) ≤ epsilon q ∧
      Real.exp (Real.exp 17 * L ^ 2 - M) ≤ epsilon q ∧ 19806 * L ^ 7 * δ ≤ epsilon q := by
  set e := epsilon q
  have he : 0 < e := by dsimp [e, epsilon]; positivity
  have he1 : e ≤ 1 := by
    have hpow : q ^ 676 ≤ 1 := pow_le_one₀ hq0.le hq1.le
    change (q ^ 676 / 3) ^ 3 ≤ 1
    exact pow_le_one₀ (by positivity) (by linarith)
  let L := max 1 (Real.sqrt (50 * Real.log (3 / e)))
  let M := Real.exp 17 * L ^ 2 - Real.log e
  let δ := min (1 / 2) (e / (19806 * L ^ 7))
  have hL : 1 ≤ L := le_max_left _ _
  have hden : 0 < 19806 * L ^ 7 := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos he hden)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨L, M, δ, hL, hδ0, hδ1, ?_, ?_, ?_⟩
  · have hlog : 0 ≤ Real.log (3 / e) :=
      Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
    have hsq : (Real.sqrt (50 * Real.log (3 / e))) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    calc 3 * Real.exp (-(L ^ 2 / 50))
        ≤ 3 * Real.exp (-Real.log (3 / e)) := by
          gcongr
          linarith
      _ = e := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  · change Real.exp (Real.exp 17 * L ^ 2 - (Real.exp 17 * L ^ 2 - Real.log e)) ≤ e
    rw [sub_sub_cancel, Real.exp_log he]
  · rw [mul_comm, ← le_div_iff₀ hden]
    exact min_le_right _ _

end Ginibre.Finite.BadAll
