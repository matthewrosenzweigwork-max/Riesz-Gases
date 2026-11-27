import Ginibre.Finite.BadAll

/-!
# Centred concrete placement of the finite bad-site square

`ιc n` sends the box `Box n = Fin n × Fin n` to `ℤ × ℤ` by shifting both coordinates by
`⌊n/2⌋`, so the `n × n` square sits centred at the origin. Its occupancy disks
`BadFin.diskC L (ιc n v) t` satisfy the bulk-placement hypothesis of `BadAll.hbad_bulk`
under the explicit size condition `(n + 2) * L ≤ √N / 2`. The parameters for each `q` are
taken from `BadAll.exists_parameters` through `Classical.choose`.
-/

namespace Ginibre.Finite.Place

open Ginibre.Graph Ginibre.Finite

/-- Centred placement: row and column `k` of the box go to `k - ⌊n/2⌋`. -/
def ιc (n : ℕ) (v : Box n) : ℤ × ℤ :=
  (((v.1 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ))

theorem ιc_injective (n : ℕ) : Function.Injective (ιc n) := by
  intro v w h
  simp only [ιc, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem two_mul_ιc_fst (n : ℕ) (v : Box n) :
    -(n : ℤ) ≤ 2 * (ιc n v).1 ∧ 2 * (ιc n v).1 ≤ (n : ℤ) := by
  have hv := v.1.isLt
  simp only [ιc]
  omega

theorem two_mul_ιc_snd (n : ℕ) (v : Box n) :
    -(n : ℤ) ≤ 2 * (ιc n v).2 ∧ 2 * (ιc n v).2 ≤ (n : ℤ) := by
  have hv := v.2.isLt
  simp only [ιc]
  omega

theorem abs_ιc_fst_le (n : ℕ) (v : Box n) : |((ιc n v).1 : ℝ)| ≤ (n : ℝ) / 2 := by
  obtain ⟨h1, h2⟩ := two_mul_ιc_fst n v
  have r1 : -(n : ℝ) ≤ 2 * ((ιc n v).1 : ℝ) := by exact_mod_cast h1
  have r2 : 2 * ((ιc n v).1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem abs_ιc_snd_le (n : ℕ) (v : Box n) : |((ιc n v).2 : ℝ)| ≤ (n : ℝ) / 2 := by
  obtain ⟨h1, h2⟩ := two_mul_ιc_snd n v
  have r1 : -(n : ℝ) ≤ 2 * ((ιc n v).2 : ℝ) := by exact_mod_cast h1
  have r2 : 2 * ((ιc n v).2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Norm of an occupancy-disk centre: at most `L (|i₁| + |i₂|) + L`, since the two shifts
`L e₁`, `L i e₂` are never both present. -/
theorem norm_diskC_le {L : ℝ} (hL : 0 ≤ L) (i : ℤ × ℤ) (t : Fin 3) :
    ‖BadFin.diskC L i t‖ ≤ L * (|((i.1 : ℤ) : ℝ)| + |((i.2 : ℤ) : ℝ)|) + L := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [BadFin.diskC_re, BadFin.diskC_im]
  have hsplit : (if t = 1 then L else 0) + (if t = 2 then L else 0) ≤ L := by
    fin_cases t <;> simp [hL]
  have he1 : |(if t = 1 then L else 0)| = (if t = 1 then L else 0) := by
    split_ifs <;> simp [abs_of_nonneg hL]
  have he2 : |(if t = 2 then L else 0)| = (if t = 2 then L else 0) := by
    split_ifs <;> simp [abs_of_nonneg hL]
  have h1 : |L * ((i.1 : ℤ) : ℝ) + (if t = 1 then L else 0)| ≤
      L * |((i.1 : ℤ) : ℝ)| + (if t = 1 then L else 0) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hL, he1]
  have h2 : |L * ((i.2 : ℤ) : ℝ) + (if t = 2 then L else 0)| ≤
      L * |((i.2 : ℤ) : ℝ)| + (if t = 2 then L else 0) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hL, he2]
  linarith

/-- The centred square's occupancy disks lie in the bulk once `(n + 2) L ≤ √N / 2`. -/
theorem bulk_of_size (n N : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hsize : ((n : ℝ) + 2) * L ≤ Real.sqrt (N : ℝ) / 2) (v : Box n) (t : Fin 3) :
    ‖BadFin.diskC L (ιc n v) t‖ + L / 5 ≤ Real.sqrt (N : ℝ) / 2 := by
  have h1 := norm_diskC_le hL (ιc n v) t
  have h2 := abs_ιc_fst_le n v
  have h3 := abs_ιc_snd_le n v
  have h4 : |((ιc n v).1 : ℝ)| + |((ιc n v).2 : ℝ)| ≤ (n : ℝ) := by linarith
  have h5 : L * (|((ιc n v).1 : ℝ)| + |((ιc n v).2 : ℝ)|) ≤ L * (n : ℝ) :=
    mul_le_mul_of_nonneg_left h4 hL
  linarith

/-- Finite bad-site bound on the centred `n × n` square for any admissible parameters. -/
theorem hbad_placed {n N : ℕ} (L M δ q : ℝ) (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hO : 3 * Real.exp (-(L ^ 2 / 50)) ≤ BadAll.epsilon q)
    (hW : Real.exp (Real.exp 17 * L ^ 2 - M) ≤ BadAll.epsilon q)
    (hC : 19806 * L ^ 7 * δ ≤ BadAll.epsilon q)
    (hsize : ((n : ℝ) + 2) * L ≤ Real.sqrt (N : ℝ) / 2) :
    HBad (finLaw N) (fun v => BadAll.badSite N L M δ (ιc n v)) q :=
  BadAll.hbad_bulk (ιc n) (ιc_injective n) N L M δ q hL hδ0 hδ1 hq0 hq1 hO hW hC
    (bulk_of_size n N (by linarith) hsize)

/-- The size condition in the particle-number form `4 ((n + 2) L)² ≤ N`. -/
theorem size_of_sq_le {n N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : 4 * (((n : ℝ) + 2) * L) ^ 2 ≤ (N : ℝ)) :
    ((n : ℝ) + 2) * L ≤ Real.sqrt (N : ℝ) / 2 := by
  have hx : 0 ≤ ((n : ℝ) + 2) * L := mul_nonneg (by positivity) hL
  have h2 : Real.sqrt (4 * (((n : ℝ) + 2) * L) ^ 2) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt h
  have h3 : Real.sqrt (4 * (((n : ℝ) + 2) * L) ^ 2) = 2 * (((n : ℝ) + 2) * L) := by
    rw [show 4 * (((n : ℝ) + 2) * L) ^ 2 = (2 * (((n : ℝ) + 2) * L)) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) hx)
  linarith

/-! ## Parameters for each `q`, taken from `BadAll.exists_parameters` -/

/-- The scale `L(q)` of the triple supplied by `exists_parameters` (default `1` off `(0,1)`). -/
noncomputable def parL (q : ℝ) : ℝ :=
  if h : 0 < q ∧ q < 1 then Classical.choose (BadAll.exists_parameters h.1 h.2) else 1

/-- The weight level `M(q)` of the triple supplied by `exists_parameters`. -/
noncomputable def parM (q : ℝ) : ℝ :=
  if h : 0 < q ∧ q < 1 then
    Classical.choose (Classical.choose_spec (BadAll.exists_parameters h.1 h.2))
  else 0

/-- The near-collision scale `δ(q)` of the triple supplied by `exists_parameters`. -/
noncomputable def parD (q : ℝ) : ℝ :=
  if h : 0 < q ∧ q < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (BadAll.exists_parameters h.1 h.2)))
  else 1 / 2

theorem par_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 ≤ parL q ∧ 0 < parD q ∧ parD q < 1 ∧
      3 * Real.exp (-(parL q ^ 2 / 50)) ≤ BadAll.epsilon q ∧
      Real.exp (Real.exp 17 * parL q ^ 2 - parM q) ≤ BadAll.epsilon q ∧
      19806 * parL q ^ 7 * parD q ≤ BadAll.epsilon q := by
  have key := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (BadAll.exists_parameters hq0 hq1)))
  have hpos : 0 < q ∧ q < 1 := ⟨hq0, hq1⟩
  unfold parL parM parD
  rw [dite_eq_left hpos, dite_eq_left hpos, dite_eq_left hpos]
  exact key

/-- Finite bad-site bound on the centred square with the parameters `parL q, parM q, parD q`.
The only hypotheses are `0 < q < 1` and the size condition for `L(q) = parL q`. -/
theorem hbad_placed_chosen {n N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hsize : ((n : ℝ) + 2) * parL q ≤ Real.sqrt (N : ℝ) / 2) :
    HBad (finLaw N) (fun v => BadAll.badSite N (parL q) (parM q) (parD q) (ιc n v)) q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := par_spec hq0 hq1
  exact hbad_placed (parL q) (parM q) (parD q) q h1 h2 h3 hq0 hq1 h4 h5 h6 hsize

end Ginibre.Finite.Place
