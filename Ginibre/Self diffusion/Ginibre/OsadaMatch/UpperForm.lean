import Ginibre.OsadaMatch.WindowCore

/-! The increasing upper-window construction in (2.10)–(2.11) and its
realization on the pinned Ginibre value space. -/

noncomputable section

namespace Ginibre.OsadaMatch

open Set MeasureTheory Topology
open Ginibre.Dirichlet Ginibre.Dyn Ginibre.Dyn.UnmarkedCore
open scoped NNReal

/-- The raw value and gradient graph of (2.8). -/
def rawUpperWindowGraph (R : ℕ+) : Set (H × K_R R) :=
  range (fun f : ↥(localWindowCore R) => (windowValue f, windowGradient f))

def upperWindowGraph (R : ℕ+) : Set (H × K_R R) :=
  closure (rawUpperWindowGraph R)

def embedWindow (R : ℕ+) (p : H × K_R R) : H × K :=
  (p.1, zeroExtend R p.2)

theorem embedWindow_closedEmbedding (R : ℕ+) : IsClosedEmbedding (embedWindow R) :=
  (isometry_id.prodMap (zeroExtend_isometry R)).isClosedEmbedding

theorem embed_upperWindowGraph (R : ℕ+) :
    embedWindow R '' upperWindowGraph R = closure (embedWindow R '' rawUpperWindowGraph R) :=
  ((embedWindow_closedEmbedding R).closure_image_eq _).symm

theorem embed_rawUpperWindowGraph (R : ℕ+) :
    embedWindow R '' rawUpperWindowGraph R =
      graphMap mu '' {f : D0Subtype mu | windowLocal R f.val} := by
  ext p
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨fullCoreOfWindow f, f.2.2.1, (windowPair_eq_graphMap f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    have hfull : f.val ∈ VanUpperForm.vanEnergyCore := by
      rw [VanUpperForm.vanEnergyCore_eq_D0]
      exact f.property
    let w : ↥(localWindowCore R) := ⟨f.val, mem_localWindowCore_iff.2 ⟨hfull, hf⟩⟩
    refine ⟨(windowValue w, windowGradient w), ⟨w, rfl⟩, ?_⟩
    exact (windowPair_eq_graphMap w).trans (congrArg (graphMap mu) (Subtype.ext rfl))

/-- The upper closed window carriers are increasing when placed in the full gradient space. -/
theorem monotone_embed_upperWindowGraph :
    Monotone (fun R => embedWindow R '' upperWindowGraph R) := by
  intro R S h
  change embedWindow R '' upperWindowGraph R ⊆ embedWindow S '' upperWindowGraph S
  rw [embed_upperWindowGraph, embed_upperWindowGraph, embed_rawUpperWindowGraph,
    embed_rawUpperWindowGraph]
  exact closure_mono (image_mono fun _ hf => windowLocal_mono h hf)

/-- The literal (2.11) closure in the full value and gradient space. -/
def upperGraph : Set (H × K) :=
  closure (⋃ R : ℕ+, embedWindow R '' upperWindowGraph R)

theorem iUnion_embed_rawUpperWindowGraph :
    (⋃ R : ℕ+, embedWindow R '' rawUpperWindowGraph R) = VanUpperForm.vanPreGraph := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨R, _, ⟨f, rfl⟩, rfl⟩
    exact ⟨⟨f.val, (mem_localWindowCore_iff.1 f.2).1⟩, (windowPair_eq_graphMap f).symm⟩
  · rintro ⟨f, rfl⟩
    have hf : f.val ∈ ⋃ R : ℕ+, localWindowCore R :=
      (congrArg (fun s : Set _ => f.val ∈ s) iUnion_localWindowCore).mpr f.property
    rw [mem_iUnion] at hf
    obtain ⟨R, hR⟩ := hf
    let w : ↥(localWindowCore R) := ⟨f.val, hR⟩
    exact ⟨R, (windowValue w, windowGradient w), ⟨w, rfl⟩, windowPair_eq_graphMap w⟩

theorem upperGraph_eq_closure_vanPreGraph : upperGraph = closure VanUpperForm.vanPreGraph := by
  rw [upperGraph, ← iUnion_embed_rawUpperWindowGraph]
  simp_rw [embed_upperWindowGraph]
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    exact iUnion_subset fun R => closure_mono (subset_iUnion (fun S => embedWindow S '' rawUpperWindowGraph S) R)
  · exact closure_mono (iUnion_mono fun _ => subset_closure)

/-- The literal upper construction gives the exact gradient graph of the pinned form. -/
theorem upperGraph_eq_T_graph :
    upperGraph = (UnmarkedForm.T.graph : Set (H × K)) :=
  upperGraph_eq_closure_vanPreGraph.trans VanUpperForm.vanUpper_graph_eq

theorem embed_upperWindowGraph_subset (R : ℕ+) :
    embedWindow R '' upperWindowGraph R ⊆ (UnmarkedForm.T.graph : Set (H × K)) := by
  rw [← upperGraph_eq_T_graph]
  exact (subset_iUnion (fun S => embedWindow S '' upperWindowGraph S) R).trans subset_closure

/-- The upper window closure is single-valued in the restricted gradient space. -/
theorem upperWindowGraph_singleValued {R : ℕ+} {u : H} {g h : K_R R}
    (hg : (u, g) ∈ upperWindowGraph R) (hh : (u, h) ∈ upperWindowGraph R) :
    g = h := by
  have hg' : (u, zeroExtend R g) ∈ UnmarkedForm.T.graph :=
    embed_upperWindowGraph_subset R (mem_image_of_mem _ hg)
  have hh' : (u, zeroExtend R h) ∈ UnmarkedForm.T.graph :=
    embed_upperWindowGraph_subset R (mem_image_of_mem _ hh)
  have hu := LinearPMap.mem_domain_of_mem_graph hg'
  exact (zeroExtend_isometry R).injective
    (((LinearPMap.image_iff hu).2 hg').trans ((LinearPMap.image_iff hu).2 hh').symm)

/-- The Hilbert realization uses the second coordinate weighted by the inverse of √2. -/
private abbrev Weighted := WithLp 2 (H × K)

private def unweightUpper : Weighted →L[ℝ] (H × K) :=
  ((ContinuousLinearMap.fst ℝ H K).prod
    (Real.sqrt 2 • ContinuousLinearMap.snd ℝ H K)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H K).toContinuousLinearMap

def upperFormSubspace : Submodule ℝ Weighted :=
  UnmarkedForm.formSubspace.copy (unweightUpper ⁻¹' upperGraph) (by
    rw [upperGraph_eq_T_graph, UnmarkedForm.graph_grad]
    rfl)

theorem upperFormSubspace_eq : upperFormSubspace = UnmarkedForm.formSubspace :=
  Submodule.copy_eq _ _ _

abbrev UpperFormSpace := ↥upperFormSubspace

instance upperFormSpace_complete : CompleteSpace UpperFormSpace :=
  (isClosed_closure.preimage unweightUpper.continuous).completeSpace_coe

/-- A literal upper-form vector and its unscaled gradient. -/
def upperPair : UpperFormSpace →L[ℝ] (H × K) :=
  unweightUpper.comp upperFormSubspace.subtypeL

theorem range_upperPair : range upperPair = upperGraph := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · intro hp
    have hT : p ∈ (coreGraph mu).topologicalClosure := by
      rw [upperGraph_eq_T_graph, UnmarkedForm.graph_grad] at hp
      exact hp
    let u := UnmarkedForm.ofGraph p hT
    let v : UpperFormSpace := ⟨u.val, by rw [upperFormSubspace_eq]; exact u.property⟩
    exact ⟨v, Prod.ext (UnmarkedForm.i_ofGraph p hT) (UnmarkedForm.grad_ofGraph p hT)⟩

private def upperValue : UpperFormSpace →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H K).comp upperPair

private def upperGrad : UpperFormSpace →L[ℝ] K :=
  (ContinuousLinearMap.snd ℝ H K).comp upperPair

private def upperEnergy : UpperFormSpace →ₗ[ℝ] UpperFormSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (1 / 2 : ℝ) * inner ℝ (upperGrad u) (upperGrad v))
    (by intros; simp [inner_add_left, mul_add])
    (by intros; simp [real_inner_smul_left, mul_left_comm])
    (by intros; simp [inner_add_right, mul_add])
    (by intros; simp [real_inner_smul_right, mul_left_comm])

private def toPinned (u : UpperFormSpace) : UnmarkedForm.FormSpace :=
  ⟨u.val, upperFormSubspace_eq ▸ u.property⟩

private def fromPinned (u : UnmarkedForm.FormSpace) : UpperFormSpace :=
  ⟨u.val, upperFormSubspace_eq.symm ▸ u.property⟩

/-- The closed form of (2.11), with its own domain realized from the literal upper graph. -/
def upperForm : ClosedForm H UpperFormSpace where
  incl := upperValue
  injective := by
    intro u v h
    have he : toPinned u = toPinned v := UnmarkedForm.i_injective
      (show UnmarkedForm.i (toPinned u) = UnmarkedForm.i (toPinned v) from h)
    exact Subtype.ext (congrArg (fun w : UnmarkedForm.FormSpace => w.val) he)
  dense := by
    have he : range upperValue = range UnmarkedForm.i := by
      ext v
      exact ⟨fun ⟨u, hu⟩ => ⟨toPinned u, hu⟩, fun ⟨u, hu⟩ => ⟨fromPinned u, hu⟩⟩
    rw [DenseRange, he]
    exact UnmarkedForm.denseRange_i
  energy := upperEnergy
  nonneg u := UnmarkedFormAux.E_nonneg (toPinned u)
  graph_inner u v := UnmarkedFormAux.graph_inner (toPinned u) (toPinned v)

theorem upperForm_energy_eq (u v : UpperFormSpace) :
    upperForm.energy u v = (1 / 2 : ℝ) * inner ℝ (upperPair u).2 (upperPair v).2 :=
  rfl

def upperCoreEmbed (f : D0Subtype mu) : UpperFormSpace :=
  fromPinned (UnmarkedForm.coreEmbed f)

theorem upperForm_energy_on_core (f g : D0Subtype mu) :
    upperForm.energy (upperCoreEmbed f) (upperCoreEmbed g) =
      ∫ ξ, carré f.val g.val ξ ∂mu :=
  VanUpperForm.vanUpper_energy_on_core f g

private theorem upperForm_resolvent_eq (a : ℝ) (ha : 0 < a) (f : H) :
    upperForm.resolvent a ha f = GinForm.ginForm.resolvent a ha f := by
  have hsolve : toPinned (upperForm.solve a ha f) = GinForm.ginForm.solve a ha f := by
    apply GinForm.ginForm.solve_unique ha
    intro v
    exact upperForm.solve_spec a ha f (fromPinned v)
  exact congrArg GinForm.ginForm.incl hsolve

/-- Both semigroups act by the same operator on the same L² carrier, including at time zero.
This is the operator equality used to move a positive-time source association binder. -/
theorem upperForm_semigroup_eq (t : ℝ≥0) :
    upperForm.semigroup t = GinForm.ginForm.semigroup t := by
  have hg := GinForm.ginForm.isAssociated
  have hu : upperForm.IsAssociated GinForm.ginForm.semigroup :=
    ⟨hg.zero, hg.add, hg.bound, hg.symm, hg.strong, fun a ha f =>
      (hg.laplace a ha f).trans (upperForm_resolvent_eq a ha f).symm⟩
  exact congrFun (upperForm.associated_unique upperForm.isAssociated hu) t

/-- Increase a closed upper window without changing the full value/gradient pair. -/
theorem upperWindowGraph_lift {R S : ℕ+} (hRS : R ≤ S) {u : H} {g : K_R R}
    (hg : (u, g) ∈ upperWindowGraph R) :
    ∃ h : K_R S, (u, h) ∈ upperWindowGraph S ∧ zeroExtend S h = zeroExtend R g := by
  obtain ⟨p, hp, he⟩ := monotone_embed_upperWindowGraph hRS (mem_image_of_mem (embedWindow R) hg)
  have hu : p.1 = u := congrArg Prod.fst he
  exact ⟨p.2, by simpa only [← hu, Prod.mk.eta] using hp, congrArg Prod.snd he⟩

/-- The window norm uses the same normalization as the full energy in (2.10). -/
theorem upperWindow_energy_eq_full (R : ℕ+) (g h : K_R R) :
    (1 / 2 : ℝ) * inner ℝ g h = (1 / 2 : ℝ) * inner ℝ (zeroExtend R g) (zeroExtend R h) := by
  rw [show inner ℝ (zeroExtend R g) (zeroExtend R h) =
    inner ℝ g h from (zeroExtendLinear R).inner_map_map g h]

/-- Same pairings after changing the window on both entries. -/
theorem upperWindow_energy_compatible {R S : ℕ+} {g g' : K_R R} {h h' : K_R S}
    (he : zeroExtend S h = zeroExtend R g) (he' : zeroExtend S h' = zeroExtend R g') :
    (1 / 2 : ℝ) * inner ℝ g g' = (1 / 2 : ℝ) * inner ℝ h h' := by
  rw [upperWindow_energy_eq_full R, upperWindow_energy_eq_full S, he, he']

/-- The bounded local core has the same upper closure. This is the boundedness
part of transporting a source certificate stated on the core of [OT]. -/
theorem closure_bounded_localGraph_eq_upperGraph :
    closure (graphMap mu '' {f : D0Subtype mu | f.val ∈ Ginibre.Core.OsadaSource.osadaBoundedCore}) =
      upperGraph := by
  rw [closure_boundedCoreGraph_eq, upperGraph_eq_closure_vanPreGraph,
    VanUpperForm.vanPreGraph_eq_coreGraph]

end Ginibre.OsadaMatch
