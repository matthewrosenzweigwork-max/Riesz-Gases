import Ginibre.Limit.RepSel
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Neighbour occupancy disks and the B8 weight bound over arbitrary sets of sites. -/

namespace Ginibre.Finite.SmallFix

open Ginibre.ConfSpace Ginibre.Limit.BadEvents Ginibre.Limit.RepSel

/-- Disk one at a site is centred at its eastern neighbour. -/
theorem diskC_east (L : ℝ) (i : ℤ × ℤ) :
    BadFin.diskC L i 1 = BadFin.diskC L (i + (1, 0)) 0 := by
  apply Complex.ext
  · simp [BadFin.diskC_re, mul_add]
  · simp [BadFin.diskC_im]

/-- Disk two at a site is centred at its northern neighbour. -/
theorem diskC_north (L : ℝ) (i : ℤ × ℤ) :
    BadFin.diskC L i 2 = BadFin.diskC L (i + (0, 1)) 0 := by
  apply Complex.ext
  · simp [BadFin.diskC_re]
  · simp [BadFin.diskC_im, mul_add]

theorem disk_east (L : ℝ) (i : ℤ × ℤ) :
    BadFin.disk L i 1 = BadFin.disk L (i + (1, 0)) 0 := by
  unfold BadFin.disk
  rw [diskC_east]

theorem disk_north (L : ℝ) (i : ℤ × ℤ) :
    BadFin.disk L i 2 = BadFin.disk L (i + (0, 1)) 0 := by
  unfold BadFin.disk
  rw [diskC_north]

private theorem siteRep_mem_of_occupied_disk {L : ℝ} {i : ℤ × ℤ} {ξ : Conf}
    (h : ξ.toMeasure (BadFin.disk L i 0) ≠ 0) :
    siteRep L i ξ ∈ BadFin.disk L i 0 ∧ 0 < ξ.toMeasure {siteRep L i ξ} :=
  ⟨rep_mem_ball h, rep_atom h⟩

/-- Goodness of the base site supplies the eastern representative. -/
theorem siteRep_east_of_not_bad {L M d : ℝ} {i : ℤ × ℤ} {ξ : Conf} (h : ξ ∉ bad L M d i) :
    siteRep L (i + (1, 0)) ξ ∈ BadFin.disk L i 1 ∧
      0 < ξ.toMeasure {siteRep L (i + (1, 0)) ξ} := by
  rw [disk_east]
  apply siteRep_mem_of_occupied_disk
  rw [← disk_east]
  exact fun hzero => h (Or.inl (Or.inl ⟨1, hzero⟩))

/-- Goodness of the base site supplies the northern representative. -/
theorem siteRep_north_of_not_bad {L M d : ℝ} {i : ℤ × ℤ} {ξ : Conf} (h : ξ ∉ bad L M d i) :
    siteRep L (i + (0, 1)) ξ ∈ BadFin.disk L i 2 ∧
      0 < ξ.toMeasure {siteRep L (i + (0, 1)) ξ} := by
  rw [disk_north]
  apply siteRep_mem_of_occupied_disk
  rw [← disk_north]
  exact fun hzero => h (Or.inl (Or.inl ⟨2, hzero⟩))

private theorem sum_wa_subtype_le (L : ℝ) (hL : 0 < L) (A : Set (ℤ × ℤ)) (z : ℂ)
    (s : Finset A) : ∑ i ∈ s, wa L (BadFin.siteC L i) z ≤ 17 := by
  simpa only [Finset.sum_map, Function.Embedding.subtype_apply] using
    BadFin.sum_wa_le L hL (s.map (Function.Embedding.subtype (· ∈ A))) z

/-- The weights are summable over any set of sites. -/
theorem summable_wa (L : ℝ) (hL : 0 < L) (A : Set (ℤ × ℤ)) (z : ℂ) :
    Summable fun i : A => wa L (BadFin.siteC L i) z :=
  summable_of_sum_le (fun i => (wa_pos L hL (BadFin.siteC L i) z).le) (sum_wa_subtype_le L hL A z)

/-- B8 (WSUP): the site weight sum is bounded by 17 even for infinite `A`. -/
theorem tsum_wa_le (L : ℝ) (hL : 0 < L) (A : Set (ℤ × ℤ)) (z : ℂ) :
    (∑' i : A, wa L (BadFin.siteC L i) z) ≤ 17 :=
  (summable_wa L hL A z).tsum_le_of_sum_le (sum_wa_subtype_le L hL A z)

/-- B8 (WSUP), expressed as a supremum over the finite subsets of `A`. -/
theorem iSup_sum_wa_le (L : ℝ) (hL : 0 < L) (A : Set (ℤ × ℤ)) (z : ℂ) :
    (⨆ s : Finset A, ∑ i ∈ s, wa L (BadFin.siteC L i) z) ≤ 17 :=
  ciSup_le (sum_wa_subtype_le L hL A z)

end Ginibre.Finite.SmallFix
