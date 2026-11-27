import Ginibre.Core.Rot
import Ginibre.Core.Transfer
import Ginibre.Finite.Edge
import Ginibre.Limit.RepSel

/-!
# T1a at the Ginibre objects, conditional on the B14 edge estimate

The input is the per-edge Campbell inequality in `RepSel.coercive_link_q0`.
The radius-`4L` window may be recentered using B15.
-/

namespace Ginibre.Static.T1a

open MeasureTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open Ginibre.Finite Ginibre.Graph Ginibre.Rotation
open Ginibre.Limit.BadInf Ginibre.Limit.RepSel
open GinibreLimit GinibrePalm
open scoped ENNReal

noncomputable section

/-- The frozen B14 constant at the same parameters as the bad-site family. -/
def edgeConstant : ℝ := Cedge (Place.parL q0) (Place.parD q0) (Place.parM q0)

theorem edgeConstant_pos : 0 < edgeConstant := by
  have hL := parL_q0_pos
  have hd := (Place.par_spec q0_pos q0_lt_one).2.1
  have hα := alpha_pos
  unfold edgeConstant Cedge R0
  positivity

/-- The fixed B17 witness supplied by B16. -/
def witness : ℝ := 1 / (8192 * edgeConstant)

theorem witness_pos : 0 < witness := by
  unfold witness
  positivity [edgeConstant_pos]

/-- The correction at the canonical representative in the centered `q0` square. -/
def correction (g : Conf → ℝ) (n : ℕ) (ω : Conf) (v : Box n) : ℝ :=
  g (kinD.shift (-(repQ0 n ω v)) (eraseAt ω (repQ0 n ω v)))

theorem Fq0_correction_eq_labF (g : Conf → ℝ) (n : ℕ) (ω : Conf) (v : Box n) :
    Fq0 (correction g) n ω v = labF kinD 1 g (repQ0 n ω v, eraseAt ω (repQ0 n ω v)) := by
  simp [Fq0, correction, labF, Complex.inner]

open Classical in
/-- B14 for the bounded finite-energy trials used by the link, with an indicated window centre.
A constant centre gives the binder of `coercive_link_q0` verbatim after specialization. -/
def EdgeCampbellAt (centre : ∀ n, Box n × Box n → ℂ) : Prop :=
  ∀ g ∈ Cdist, ∀ M : ℝ, (∀ η, |g η| ≤ M) → IsL2 palmLaw GinInst.νs (kinD.trialOf g) →
    ∀ n, Endpoint.endpointN0 (Place.parL q0) M ≤ n → ∀ ed ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GBq0 n ω ed then (Fq0 (correction g) n ω ed.2 - Fq0 (correction g) n ω ed.1) ^ 2 else 0)
        ∂(ginInf : Measure Conf) ≤
        ENNReal.ofReal edgeConstant *
          ∫⁻ q in Metric.ball (centre n ed) (4 * Place.parL q0) ×ˢ (Set.univ : Set Conf),
            labGradEnergy kinD GinInst.psum (labF kinD 1 g) q.1 q.2 ∂GinInst.ginGamma

/-- The B14 premise with the fixed window centre used in the coercivity link. -/
abbrev EdgeCampbell : Prop := EdgeCampbellAt (fun _ _ => 0)

/-- B15 identifies the per-edge windows and the single fixed window of the link. -/
theorem edgeCampbellAt_iff (centre : ∀ n, Box n × Box n → ℂ) :
    EdgeCampbellAt centre ↔ EdgeCampbell := by
  constructor <;> intro h g hg M hgM hL2 n hn ed hed <;>
    simpa only [ginNormalisation_Cdist hg 1 (centre n ed) (Place.parL q0) parL_q0_pos.le,
      ginNormalisation_Cdist hg 1 0 (Place.parL q0) parL_q0_pos.le] using
        h g hg M hgM hL2 n hn ed hed

/-- B16 in direction `1`, with the exact B14 input and the frozen edge constant. -/
theorem bounded_e1_of_edgeCampbell (hcamp : EdgeCampbell) :
    ∀ t ∈ l2Part palmLaw GinInst.νs (boundedPart (kinD.trials Cdist)),
      ENNReal.ofReal witness ≤ action palmLaw GinInst.νs 1 t := by
  intro t ht
  obtain ⟨⟨⟨g, hg, rfl⟩, M, hgM⟩, hL2⟩ := ht
  change (∀ η : Conf, |g η| ≤ M) at hgM
  have hM : 0 ≤ M :=
    (abs_nonneg (g (ofTuple (fun i : Fin 0 => Fin.elim0 i)))).trans (hgM _)
  have hmeas (n : ℕ) (v : Box n) : Measurable fun ω => correction g n ω v := by
    have hp : Measurable fun ω => repQ0 n ω v :=
      measurable_siteRep (Place.parL q0) (Place.ιc n v)
    have hr : Measurable fun ω => eraseAt ω (repQ0 n ω v) :=
      measurable_eraseAt.comp (hp.prodMk measurable_id)
    exact hg.1.comp (measurable_shiftD.comp (hp.neg.prodMk hr))
  have hQ : action palmLaw GinInst.νs 1 (kinD.trialOf g) ≠ ⊤ :=
    (action_lt_top hL2.2.1 hL2.2.2 1).ne
  have hreal := coercive_link_q0 M hM (correction g) hmeas
    (fun _ _ ω v _ => hgM (kinD.shift (-(repQ0 _ ω v)) (eraseAt ω (repQ0 _ ω v))))
    ginLabHypD (guard_kinD_Cdist hg) measurable_shiftMapD ginProductFormulaD GinInst.ginMarkingId
    (measurable_D_kinD hg) (measurable_gradSq_kinD hg) (measurable_psum_gradSq_kinD hg)
    1 0 edgeConstant edgeConstant_pos.le hQ (hcamp g hg M hgM hL2)
  have hle : witness ≤ (action palmLaw GinInst.νs 1 (kinD.trialOf g)).toReal := by
    unfold witness
    apply (div_le_iff₀ (by positivity [edgeConstant_pos])).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hreal
  calc
    ENNReal.ofReal witness ≤ ENNReal.ofReal (action palmLaw GinInst.νs 1 (kinD.trialOf g)).toReal :=
      ENNReal.ofReal_le_ofReal hle
    _ = _ := ENNReal.ofReal_toReal hQ

/-- B17 in dependency form. The same explicit witness is retained on all three measured graphs. -/
theorem t1a_of_edgeCampbell (hcamp : EdgeCampbell) :
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (kinD.trials Cdist)) witness ∧
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Cdist)) witness ∧
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)) witness ∧
    StaticPositiveDiffusionGuarded palmLaw GinInst.νs kinD Cdist ∧
    StaticPositiveDiffusionGuarded palmLaw GinInst.νs GinInst.kin Csector := by
  have hb := kinD_Cdist_hb_of_e1 (bounded_e1_of_edgeCampbell hcamp)
  have hΓ := posAt_graphTrials_kinD_Cdist witness_pos hb
  obtain ⟨hdist, hsector, hguard⟩ := transferW witness_pos hΓ
  exact ⟨hΓ, hdist, hsector, ⟨fun _ hg => guard_kinD_Cdist hg, witness, witness_pos, hΓ⟩, hguard⟩

/-- B18 at the physical sector graph. The P1 premise is the full-action bound on that graph. -/
theorem p1_not_z1
    (hP1 : StaticPositiveDiffusion palmLaw GinInst.νs
      (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector))) :
    ¬ Z1 palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)) :=
  not_Z1_of_staticPositiveDiffusionGuarded (κ := GinInst.kin) (C := Csector)
    ⟨fun _ hg => guard_kin_Csector hg, hP1⟩

end

end Ginibre.Static.T1a
