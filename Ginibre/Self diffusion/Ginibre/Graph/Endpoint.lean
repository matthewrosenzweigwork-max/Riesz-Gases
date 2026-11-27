import Ginibre.Graph.Paths
import Ginibre.Finite.Place























open MeasureTheory

namespace Ginibre.Graph

namespace Endpoint

open Ginibre.Finite

/-- The threshold `n0(L, M) = ⌈4 M / L⌉₊ + 8` of the endpoint bound. -/
noncomputable def endpointN0 (L M : ℝ) : ℕ := ⌈4 * M / L⌉₊ + 8

theorem endpointN0_ge (L M : ℝ) : 8 ≤ endpointN0 L M := by
  unfold endpointN0
  omega

/-- Real part of the `0`-th disk centre of site `i` is `L i₁`. -/
theorem re_diskC_zero (L : ℝ) (i : ℤ × ℤ) : (BadFin.diskC L i 0).re = L * (i.1 : ℝ) := by
  rw [BadFin.diskC_re]
  simp

/-- Site bound: if the particle `p` lies in the disk `B(a_{ιc v}, L/5)` and `|G| ≤ M`, then
`(p.re + G)` lies within `L/5 + M` of `L (ιc v).1`. -/
theorem site_bound {n : ℕ} (L M : ℝ) (v : Box n) (p : ℂ) (G : ℝ)
    (hp : p ∈ BadFin.disk L (Place.ιc n v) 0) (hG : |G| ≤ M) :
    |(p.re + G) - L * ((Place.ιc n v).1 : ℝ)| ≤ L / 5 + M := by
  have hd : ‖p - BadFin.diskC L (Place.ιc n v) 0‖ < L / 5 := by
    have h := hp
    rw [BadFin.disk, Metric.mem_ball, dist_eq_norm] at h
    exact h
  have hre : |p.re - L * ((Place.ιc n v).1 : ℝ)| ≤ L / 5 := by
    have h1 := Complex.abs_re_le_norm (p - BadFin.diskC L (Place.ιc n v) 0)
    rw [Complex.sub_re, re_diskC_zero] at h1
    exact h1.trans hd.le
  calc |(p.re + G) - L * ((Place.ιc n v).1 : ℝ)|
      = |(p.re - L * ((Place.ιc n v).1 : ℝ)) + G| := by ring_nf
    _ ≤ |p.re - L * ((Place.ιc n v).1 : ℝ)| + |G| := abs_add_le _ _
    _ ≤ L / 5 + M := add_le_add hre hG

/-- Centred indices: for `s` in the left column and `t` in the right column of the `n`-square,
`(ιc t).1 - (ιc s).1 = n - 1` (as reals). -/
theorem ιc_fst_sub {n : ℕ} (hn : 1 ≤ n) (s t : Box n) (hs : s.1.val = 0) (ht : t.1.val = n - 1) :
    ((Place.ιc n t).1 : ℝ) - ((Place.ιc n s).1 : ℝ) = (n : ℝ) - 1 := by
  have h : (Place.ιc n t).1 - (Place.ιc n s).1 = (n : ℤ) - 1 := by
    simp only [Place.ιc]
    omega
  have h' : (((Place.ιc n t).1 - (Place.ιc n s).1 : ℤ) : ℝ) = (((n : ℤ) - 1 : ℤ) : ℝ) := by
    rw [h]
  push_cast at h'
  linarith

/-- The endpoint bound on one square and one sample point, for any family of disjoint
left-right paths of good sites. -/
theorem endpoint_bound {n : ℕ} (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hn : 4 * M / L + 8 ≤ (n : ℝ))
    (Good : Finset (Box n)) (p : Box n → ℂ) (G F : Box n → ℝ)
    (hp : ∀ v ∈ Good, p v ∈ BadFin.disk L (Place.ιc n v) 0)
    (hG : ∀ v ∈ Good, |G v| ≤ M)
    (hF : ∀ v ∈ Good, F v = (p v).re + G v)
    {k : ℕ} (P : DisjointPaths ((grid4 n).induce (↑Good : Set (Box n))) (colL Good) (colR Good) k)
    (i : Fin k) :
    (n : ℝ) * L / 2 ≤ |F (P.t i).1 - F (P.s i).1| := by
  have hs0 : (P.s i).1.1.val = 0 := (mem_colL Good (P.s i)).1 (P.hs i)
  have ht0 : (P.t i).1.1.val = n - 1 := (mem_colR Good (P.t i)).1 (P.ht i)
  have hsG : (P.s i).1 ∈ Good := Finset.mem_coe.1 (P.s i).2
  have htG : (P.t i).1 ∈ Good := Finset.mem_coe.1 (P.t i).2
  have h8 : (8 : ℝ) ≤ (n : ℝ) := by
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM) hL.le
    linarith
  have hn8 : 8 ≤ n := by exact_mod_cast h8
  have hn1 : 1 ≤ n := by omega
  have hsb : |F (P.s i).1 - L * ((Place.ιc n (P.s i).1).1 : ℝ)| ≤ L / 5 + M := by
    rw [hF _ hsG]
    exact site_bound L M _ (p (P.s i).1) (G (P.s i).1) (hp _ hsG) (hG _ hsG)
  have htb : |F (P.t i).1 - L * ((Place.ιc n (P.t i).1).1 : ℝ)| ≤ L / 5 + M := by
    rw [hF _ htG]
    exact site_bound L M _ (p (P.t i).1) (G (P.t i).1) (hp _ htG) (hG _ htG)
  have hdiff := ιc_fst_sub hn1 (P.s i).1 (P.t i).1 hs0 ht0
  have hlin : L * ((Place.ιc n (P.t i).1).1 : ℝ) - L * ((Place.ιc n (P.s i).1).1 : ℝ)
      = L * (n : ℝ) - L := by
    rw [← mul_sub, hdiff]
    ring
  have hnL : 4 * M + 8 * L ≤ (n : ℝ) * L := by
    have h1 := mul_le_mul_of_nonneg_right hn hL.le
    have h2 : 4 * M / L * L = 4 * M := div_mul_cancel₀ (4 * M) hL.ne'
    nlinarith [h1, h2]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsb
  obtain ⟨ht1, ht2⟩ := abs_le.1 htb
  have hfin : (n : ℝ) * L / 2 ≤ F (P.t i).1 - F (P.s i).1 := by
    linarith
  exact hfin.trans (le_abs_self _)

/-- **Endpoint bound `hend` for `coercive_link`.** Given bounded perturbations `G` and particle
positions `p` in the placed occupancy disks of the good sites, with `F = (p ·).re + G` on good
sites, the endpoint bound holds for every family of disjoint left-right good crossings at every
`n ≥ endpointN0 L M`. The shape matches the `hend` binder of `coercive_link`. -/
theorem hend_of_placed {Ωn : ℕ → Type*} (Bad : ∀ n, Box n → Set (Ωn n))
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (p : ∀ n, Ωn n → Box n → ℂ) (G F : ∀ n, Ωn n → Box n → ℝ)
    (hp : ∀ n, endpointN0 L M ≤ n → ∀ ω, ∀ v ∈ GoodAt (Bad n) ω,
      p n ω v ∈ BadFin.disk L (Place.ιc n v) 0)
    (hG : ∀ n, endpointN0 L M ≤ n → ∀ ω, ∀ v ∈ GoodAt (Bad n) ω, |G n ω v| ≤ M)
    (hF : ∀ n, endpointN0 L M ≤ n → ∀ ω, ∀ v ∈ GoodAt (Bad n) ω,
      F n ω v = (p n ω v).re + G n ω v) :
    ∀ n, endpointN0 L M ≤ n → ∀ ω (Q : DisjointPaths
      ((grid4 n).induce (↑(GoodAt (Bad n) ω) : Set (Box n)))
      (colL (GoodAt (Bad n) ω)) (colR (GoodAt (Bad n) ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F n ω (Q.t i).1 - F n ω (Q.s i).1| := by
  intro n hn ω Q i
  have hn' : 4 * M / L + 8 ≤ (n : ℝ) := by
    have h1 : ((endpointN0 L M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Nat.le_ceil (4 * M / L)
    unfold endpointN0 at h1
    push_cast at h1
    linarith
  exact endpoint_bound L M hL hM hn' (GoodAt (Bad n) ω) (p n ω) (G n ω) (F n ω)
    (hp n hn ω) (hG n hn ω) (hF n hn ω) Q i

end Endpoint

end Ginibre.Graph
