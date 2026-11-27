import Ginibre.Graph.Coercive
import Ginibre.Static.Normalise















open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ginibre.Graph

open Ginibre.Static

section Link

/-- `ofReal C * I = ofReal (C * I.toReal)` for a finite `I`, `C ≥ 0`. -/
theorem ofReal_mul_toReal {C : ℝ} (hC : 0 ≤ C) {I : ℝ≥0∞} (hI : I ≠ ⊤) :
    ENNReal.ofReal C * I = ENNReal.ofReal (C * I.toReal) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hI]

/-- **Real form of the normalisation** (`W = 16 L² Q`): if `Q_e(g) < ∞` and `L ≥ 0`, the real value
`W` of the window integral equals `16 L² · Q` with `Q = (action ν νs e (g,Dg,∇g)).toReal`, and the
window integral is finite. -/
theorem normalisation_real {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {κ : Kinematics Ω Ωs} {psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞}
    {ν : Measure Ω} {νs : Measure Ωs} [SFinite ν]
    (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    {Γ : Measure (ℂ × Ω)} (hmap : Measurable (shiftMap κ))
    (hprod : ProductFormula κ Γ (ENNReal.ofReal (1 / Real.pi)) ν) (hmark : MarkingId ν νs psum)
    (hmD : Measurable (κ.D g)) (hmg : Measurable fun p => ‖κ.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖κ.grad g p‖ₑ ^ 2)) (e a : ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hQ : action ν νs e (κ.trialOf g) ≠ ⊤) :
    (∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Ω),
        labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ) ≠ ⊤ ∧
    (∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Ω),
        labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ).toReal =
      16 * L ^ 2 * (action ν νs e (κ.trialOf g)).toReal := by
  rw [normalisation_sixteen H hg hmap hprod hmark hmD hmg hmP e a L hL]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]


open Classical in
/-- **Composed dependency-form assembly** (B14-B16): from the bad-site bound `HBad` at `q = 2⁻¹⁶`,
the endpoint bound (H-end), the per-edge Campbell bound in the Normalise integral form, the product
formula, the marking identity, the laboratory kinematics, the guard and finiteness of `Q_e(g)`,
conclude `1 ≤ 8192 · C_edge · Q_e(g)`.  All inputs are hypotheses; this is not a positivity claim
for the Ginibre process. -/
theorem coercive_link
    -- squares: sample spaces, laws, bad sites, site functions, good base
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] (P : ∀ n, Measure (Ωn n))
    [∀ n, IsProbabilityMeasure (P n)] (Bad : ∀ n, Box n → Set (Ωn n))
    (hB : ∀ n, HBad (P n) (Bad n) q0) (hFail : ∀ n, MeasurableSet (Fail (n / 4) (Bad n)))
    (F : ∀ n, Ωn n → Box n → ℝ) (GB : ∀ n, Ωn n → Box n × Box n → Prop)
    -- normalisation data: laboratory configurations, kinematics, laws
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {κ : Kinematics Ω Ωs} {psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞}
    {ν : Measure Ω} {νs : Measure Ωs} [SFinite ν]
    (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    {Γ : Measure (ℂ × Ω)} (hmap : Measurable (shiftMap κ))
    (hprod : ProductFormula κ Γ (ENNReal.ofReal (1 / Real.pi)) ν) (hmark : MarkingId ν νs psum)
    (hmD : Measurable (κ.D g)) (hmg : Measurable fun p => ‖κ.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖κ.grad g p‖ₑ ^ 2))
    (e a : ℂ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hQ : action ν νs e (κ.trialOf g) ≠ ⊤)
    -- thresholds and the three site-level hypotheses
    (n0 : ℕ) (hn0 : 8 ≤ n0)
    (hGB : ∀ n, n0 ≤ n → ∀ ω, ∀ ed ∈ EN n, ed.1 ∈ GoodAt (Bad n) ω → ed.2 ∈ GoodAt (Bad n) ω →
      GB n ω ed)
    (hend : ∀ n, n0 ≤ n → ∀ ω (Q : DisjointPaths
      ((grid4 n).induce (↑(GoodAt (Bad n) ω) : Set (Box n)))
      (colL (GoodAt (Bad n) ω)) (colR (GoodAt (Bad n) ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F n ω (Q.t i).1 - F n ω (Q.s i).1|)
    (hmeas : ∀ n, n0 ≤ n → ∀ ed ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GB n ω ed then (F n ω ed.2 - F n ω ed.1) ^ 2 else 0))
    -- per-edge Campbell bound, in the Normalise integral form
    (hcamp : ∀ n, n0 ≤ n → ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB n ω ed then (F n ω ed.2 - F n ω ed.1) ^ 2 else 0) ∂(P n) ≤
        ENNReal.ofReal C * ∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Ω),
          labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ) :
    1 ≤ 8192 * C * (action ν νs e (κ.trialOf g)).toReal := by
  obtain ⟨hfin, hW⟩ := normalisation_real H hg hmap hprod hmark hmD hmg hmP e a L hL.le hQ
  set W : ℝ := (∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Ω),
        labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ).toReal with hWdef
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hedge : ∀ n, n0 ≤ n → ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB n ω ed then (F n ω ed.2 - F n ω ed.1) ^ 2 else 0) ∂(P n) ≤ ENNReal.ofReal (C * W) :=
    fun n hn ed hed => (hcamp n hn ed hed).trans (by rw [ofReal_mul_toReal hC hfin])
  have h1 : L ^ 2 ≤ 512 * C * W :=
    coercive_from_hbad P Bad hB hFail F GB L C W hL hC hW0 n0 hn0 hGB hend hmeas hedge
  exact coercive_blueprint L C _ hL W hW h1

end Link

end Ginibre.Graph
