import Ginibre.Dirichlet.MarkovResolvent

/-! The compatible `L¹`, `L²` and `L∞` realizations of the closed form operators. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- The three endpoint spaces, indexed independently of their Lean norm instances. -/
inductive LpEndpoint where
  | one
  | two
  | top

namespace LpEndpoint

abbrev exponent : LpEndpoint → ℝ≥0∞
  | one => 1
  | two => 2
  | top => ⊤

instance (p : LpEndpoint) : Fact (1 ≤ p.exponent) :=
  ⟨by cases p <;> simp [exponent]⟩

end LpEndpoint

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

private abbrev EndLp (p : ℝ≥0∞) [Fact (1 ≤ p)] := Lp ℝ p μ →L[ℝ] Lp ℝ p μ

/-- Inclusion of the essentially bounded classes into square-integrable classes. -/
def lpTopToLp2 : Lp ℝ ⊤ μ →ₗ[ℝ] Lp ℝ 2 μ :=
  Submodule.inclusion (show Lp.LpSubmodule ℝ ℝ ⊤ μ ≤ Lp.LpSubmodule ℝ ℝ 2 μ from
    Lp.antitone le_top)

@[simp] theorem coeFn_lpTopToLp2 (f : Lp ℝ ⊤ μ) : ⇑(lpTopToLp2 f) = ⇑f := rfl

private def liftTopLinear (T : EndLp (μ := μ) 2)
    (hT : ∀ f : Lp ℝ 2 μ, eLpNorm (T f) ⊤ μ ≤ eLpNorm f ⊤ μ) :
    Lp ℝ ⊤ μ →ₗ[ℝ] Lp ℝ ⊤ μ where
  toFun f := ⟨(T (lpTopToLp2 f)).1, (hT (lpTopToLp2 f)).trans_lt (Lp.eLpNorm_lt_top f)⟩
  map_add' f g := by
    apply Subtype.ext
    change (T (lpTopToLp2 (f + g))).1 = (T (lpTopToLp2 f) + T (lpTopToLp2 g)).1
    rw [map_add, map_add]
  map_smul' c f := by
    apply Subtype.ext
    change (T (lpTopToLp2 (c • f))).1 = (c • T (lpTopToLp2 f)).1
    rw [map_smul, map_smul]

private def liftTop (T : EndLp (μ := μ) 2)
    (hT : ∀ f : Lp ℝ 2 μ, eLpNorm (T f) ⊤ μ ≤ eLpNorm f ⊤ μ) : EndLp (μ := μ) ⊤ :=
  (liftTopLinear T hT).mkContinuous 1 (fun f => by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top (liftTopLinear T hT f))
      (Lp.eLpNorm_ne_top f)).mpr (hT (lpTopToLp2 f)))

private theorem liftTop_opNorm_le (T : EndLp (μ := μ) 2)
    (hT : ∀ f : Lp ℝ 2 μ, eLpNorm (T f) ⊤ μ ≤ eLpNorm f ⊤ μ) : ‖liftTop T hT‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top (liftTop T hT f))
    (Lp.eLpNorm_ne_top f)).mpr (hT (lpTopToLp2 f))

private def liftOneCore (T : EndLp (μ := μ) 2) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ :=
  (lp2ToLp1 μ).comp T.toLinearMap

private def liftOne (T : EndLp (μ := μ) 2) : EndLp (μ := μ) 1 :=
  (liftOneCore T).extendOfNorm (lp2ToLp1 μ)

private theorem liftOne_comp (T : EndLp (μ := μ) 2)
    (hT : ∀ f, ‖lp2ToLp1 μ (T f)‖ ≤ ‖lp2ToLp1 μ f‖) (f : Lp ℝ 2 μ) :
    liftOne T (lp2ToLp1 μ f) = lp2ToLp1 μ (T f) :=
  LinearMap.extendOfNorm_eq denseRange_lp2ToLp1
    ⟨1, fun x => by rw [one_mul]; exact hT x⟩ f

private theorem liftOne_opNorm_le (T : EndLp (μ := μ) 2)
    (hT : ∀ f, ‖lp2ToLp1 μ (T f)‖ ≤ ‖lp2ToLp1 μ f‖) : ‖liftOne T‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le denseRange_lp2ToLp1 zero_le_one
    (fun x => by rw [one_mul]; exact hT x)

variable (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)

/-- The semigroup on each endpoint. At exponent one this is the extension from L155. -/
def semigroupLp (p : LpEndpoint) (t : ℝ≥0) : EndLp (μ := μ) p.exponent :=
  match p with
  | .one => F.semigroupL1 hF t
  | .two => F.semigroup t
  | .top => liftTop (F.semigroup t) (F.semigroup_eLpNorm_top_le hF t)

/-- The normalized resolvent (a R_a) on each endpoint. -/
def normalizedResolventLp (p : LpEndpoint) (a : ℝ) (ha : 0 < a) : EndLp (μ := μ) p.exponent :=
  match p with
  | .one => liftOne (F.normalizedResolvent a ha)
  | .two => F.normalizedResolvent a ha
  | .top => liftTop (F.normalizedResolvent a ha) (F.normalizedResolvent_eLpNorm_top_le hF ha)

/-- The unnormalized resolvent, with a real scalar on each real (L^p) space. -/
def resolventLp (p : LpEndpoint) (a : ℝ) (ha : 0 < a) : EndLp (μ := μ) p.exponent :=
  a⁻¹ • F.normalizedResolventLp hF p a ha

/-- Operators agree on common inputs, expressed in the common space of a.e. classes. -/
def LpCompatible (p : LpEndpoint) (T : EndLp (μ := μ) 2)
    (U : EndLp (μ := μ) p.exponent) : Prop :=
  ∀ (f : Lp ℝ p.exponent μ) (g : Lp ℝ 2 μ), f.1 = g.1 → (U f).1 = (T g).1

namespace LpCompatible

omit [IsFiniteMeasure μ] in
theorem ae_apply {p : LpEndpoint} {T : EndLp (μ := μ) 2}
    {U : EndLp (μ := μ) p.exponent} (hc : LpCompatible p T U)
    {f : Lp ℝ p.exponent μ} {g : Lp ℝ 2 μ} (he : f =ᵐ[μ] g) :
    U f =ᵐ[μ] T g := by
  have h : f.1 = g.1 := AEEqFun.ext he
  change ⇑(U f).1 =ᵐ[μ] ⇑(T g).1
  rw [hc f g h]

/-- A compatible continuous linear realization is determined by the Hilbert one. -/
theorem unique {p : LpEndpoint} {T : EndLp (μ := μ) 2}
    {U V : EndLp (μ := μ) p.exponent} (hU : LpCompatible p T U) (hV : LpCompatible p T V) :
    U = V := by
  cases p with
  | one =>
    apply ContinuousLinearMap.ext
    intro f
    have he : IsClosed {f : Lp ℝ 1 μ | U f = V f} := isClosed_eq U.continuous V.continuous
    refine (denseRange_lp2ToLp1 (μ := μ)).induction_on (p := fun f => U f = V f) f he ?_
    intro g
    exact Subtype.ext ((hU (lp2ToLp1 μ g) g rfl).trans (hV (lp2ToLp1 μ g) g rfl).symm)
  | two =>
    apply ContinuousLinearMap.ext
    intro f
    exact Subtype.ext ((hU f f rfl).trans (hV f f rfl).symm)
  | top =>
    apply ContinuousLinearMap.ext
    intro f
    exact Subtype.ext ((hU f (lpTopToLp2 f) rfl).trans (hV f (lpTopToLp2 f) rfl).symm)

omit [IsFiniteMeasure μ] in
private theorem identity (p : LpEndpoint) : LpCompatible (μ := μ) p 1 1 := fun _ _ h => h

omit [IsFiniteMeasure μ] in
private theorem comp {p : LpEndpoint} {T S : EndLp (μ := μ) 2}
    {U V : EndLp (μ := μ) p.exponent} (hU : LpCompatible p T U) (hV : LpCompatible p S V) :
    LpCompatible p (T * S) (U * V) :=
  fun f g h => hU (V f) (S g) (hV f g h)

omit [IsFiniteMeasure μ] in
private theorem sub {p : LpEndpoint} {T S : EndLp (μ := μ) 2}
    {U V : EndLp (μ := μ) p.exponent} (hU : LpCompatible p T U) (hV : LpCompatible p S V) :
    LpCompatible p (T - S) (U - V) := by
  intro f g h
  change (U f).1 - (V f).1 = (T g).1 - (S g).1
  rw [hU f g h, hV f g h]

omit [IsFiniteMeasure μ] in
private theorem smul {p : LpEndpoint} {T : EndLp (μ := μ) 2}
    {U : EndLp (μ := μ) p.exponent} (c : ℝ) (hU : LpCompatible p T U) :
    LpCompatible p (c • T) (c • U) := by
  intro f g h
  change c • (U f).1 = c • (T g).1
  rw [hU f g h]

end LpCompatible

theorem semigroupLp_compatible (p : LpEndpoint) (t : ℝ≥0) :
    LpCompatible p (F.semigroup t) (F.semigroupLp hF p t) := by
  intro f g h
  cases p with
  | one =>
    have e : f = lp2ToLp1 μ g := Subtype.ext h
    subst f
    exact congrArg Subtype.val (F.semigroupL1_lp2ToLp1 hF t g)
  | two => cases Subtype.ext h; rfl
  | top =>
    have e : lpTopToLp2 f = g := Subtype.ext h
    subst g
    rfl

theorem normalizedResolventLp_compatible (p : LpEndpoint) (a : ℝ) (ha : 0 < a) :
    LpCompatible p (F.normalizedResolvent a ha) (F.normalizedResolventLp hF p a ha) := by
  intro f g h
  cases p with
  | one =>
    have e : f = lp2ToLp1 μ g := Subtype.ext h
    subst f
    exact congrArg Subtype.val
      (liftOne_comp _ (F.normalizedResolvent_l1_contract hF ha) g)
  | two => cases Subtype.ext h; rfl
  | top =>
    have e : lpTopToLp2 f = g := Subtype.ext h
    subst g
    rfl

omit [IsFiniteMeasure μ] in
private theorem inv_smul_normalizedResolvent (a : ℝ) (ha : 0 < a) :
    a⁻¹ • F.normalizedResolvent a ha = F.resolvent a ha := by
  rw [normalizedResolvent, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

theorem resolventLp_compatible (p : LpEndpoint) (a : ℝ) (ha : 0 < a) :
    LpCompatible p (F.resolvent a ha) (F.resolventLp hF p a ha) := by
  rw [← F.inv_smul_normalizedResolvent a ha]
  exact LpCompatible.smul a⁻¹ (F.normalizedResolventLp_compatible hF p a ha)

theorem semigroupLp_opNorm_le (p : LpEndpoint) (t : ℝ≥0) : ‖F.semigroupLp hF p t‖ ≤ 1 := by
  cases p with
  | one =>
    change ‖F.semigroupL1 hF t‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by simpa only [one_mul] using F.semigroupL1_contract hF t x)
  | two => exact F.semigroup_opNorm_le t
  | top => exact liftTop_opNorm_le _ _

theorem normalizedResolventLp_opNorm_le (p : LpEndpoint) (a : ℝ) (ha : 0 < a) :
    ‖F.normalizedResolventLp hF p a ha‖ ≤ 1 := by
  cases p with
  | one => exact liftOne_opNorm_le _ (F.normalizedResolvent_l1_contract hF ha)
  | two =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖a • F.resolvent a ha f‖ ≤ 1 * ‖f‖
    rw [norm_smul, Real.norm_of_nonneg ha.le, one_mul]
    exact F.resolvent_bound a ha f
  | top => exact liftTop_opNorm_le _ _

theorem resolventLp_opNorm_le (p : LpEndpoint) (a : ℝ) (ha : 0 < a) :
    ‖F.resolventLp hF p a ha‖ ≤ a⁻¹ := by
  rw [resolventLp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ha.le) (F.normalizedResolventLp_opNorm_le hF p a ha)

open private posPart_eq_of_ae_nonneg lp2ToLp1_posPart from Ginibre.Dirichlet.MarkovResolvent

private theorem LpCompatible.positive {p : LpEndpoint} {T : EndLp (μ := μ) 2}
    {U : EndLp (μ := μ) p.exponent} (hc : LpCompatible p T U)
    (hT : ∀ g : Lp ℝ 2 μ, 0 ≤ᵐ[μ] g → 0 ≤ᵐ[μ] T g)
    (f : Lp ℝ p.exponent μ) (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] U f := by
  have onCommon (x : Lp ℝ p.exponent μ) (g : Lp ℝ 2 μ) (he : x.1 = g.1)
      (hg : 0 ≤ᵐ[μ] g) : 0 ≤ᵐ[μ] U x := by
    change 0 ≤ᵐ[μ] (⇑(U x).1)
    rw [hc x g he]
    exact hT g hg
  cases p with
  | one =>
    have hclosed : IsClosed {x : Lp ℝ 1 μ | 0 ≤ U (Lp.posPart x)} := by
      change IsClosed ((fun x : Lp ℝ 1 μ => U (Lp.posPart x)) ⁻¹' Ici (0 : Lp ℝ 1 μ))
      exact isClosed_Ici.preimage (U.continuous.comp Lp.continuous_posPart)
    have h : 0 ≤ U (Lp.posPart f) := by
      refine (denseRange_lp2ToLp1 (μ := μ)).induction_on
        (p := fun x => 0 ≤ U (Lp.posPart x)) f hclosed ?_
      intro g
      rw [← lp2ToLp1_posPart]
      apply (Lp.coeFn_nonneg _).mp
      apply onCommon _ (Lp.posPart g) rfl
      filter_upwards [Lp.coeFn_posPart g] with x hx
      change 0 ≤ (Lp.posPart g) x
      rw [hx]
      exact le_max_right _ _
    rw [posPart_eq_of_ae_nonneg f hf] at h
    exact (Lp.coeFn_nonneg _).mpr h
  | two => exact onCommon f f rfl hf
  | top => exact onCommon f (lpTopToLp2 f) rfl hf

theorem semigroupLp_ae_nonneg (p : LpEndpoint) (t : ℝ≥0)
    {f : Lp ℝ p.exponent μ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] F.semigroupLp hF p t f :=
  (F.semigroupLp_compatible hF p t).positive (fun _ => F.semigroup_ae_nonneg hF t) f hf

theorem normalizedResolventLp_ae_nonneg (p : LpEndpoint) {a : ℝ} (ha : 0 < a)
    {f : Lp ℝ p.exponent μ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] F.normalizedResolventLp hF p a ha f :=
  (F.normalizedResolventLp_compatible hF p a ha).positive
    (fun _ => F.normalizedResolvent_ae_nonneg hF ha) f hf

include hF in
/-- Both families are the unique compatible positive contractions on the endpoint spaces. -/
theorem subMarkov_Lp (p : LpEndpoint) (t : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (∃! U : EndLp (μ := μ) p.exponent,
      LpCompatible p (F.semigroup t) U ∧ ‖U‖ ≤ 1 ∧
        ∀ f : Lp ℝ p.exponent μ, 0 ≤ᵐ[μ] f → 0 ≤ᵐ[μ] U f) ∧
    (∃! U : EndLp (μ := μ) p.exponent,
      LpCompatible p (F.normalizedResolvent a ha) U ∧ ‖U‖ ≤ 1 ∧
        ∀ f : Lp ℝ p.exponent μ, 0 ≤ᵐ[μ] f → 0 ≤ᵐ[μ] U f) := by
  have hs := F.semigroupLp_compatible hF p t
  have hr := F.normalizedResolventLp_compatible hF p a ha
  exact ⟨⟨_, ⟨hs, F.semigroupLp_opNorm_le hF p t,
    fun _ => F.semigroupLp_ae_nonneg hF p t⟩, fun _ h => h.1.unique hs⟩,
    ⟨_, ⟨hr, F.normalizedResolventLp_opNorm_le hF p a ha,
    fun _ => F.normalizedResolventLp_ae_nonneg hF p ha⟩, fun _ h => h.1.unique hr⟩⟩

theorem semigroupLp_zero (p : LpEndpoint) : F.semigroupLp hF p 0 = 1 := by
  apply (F.semigroupLp_compatible hF p 0).unique
  rw [F.semigroup_zero]
  exact LpCompatible.identity p

theorem semigroupLp_add (p : LpEndpoint) (s t : ℝ≥0) :
    F.semigroupLp hF p (s + t) = F.semigroupLp hF p s * F.semigroupLp hF p t := by
  apply (F.semigroupLp_compatible hF p (s + t)).unique
  rw [F.semigroup_add]
  exact (F.semigroupLp_compatible hF p s).comp (F.semigroupLp_compatible hF p t)

theorem resolventLp_equation (p : LpEndpoint) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    F.resolventLp hF p a ha - F.resolventLp hF p b hb =
      (b - a) • (F.resolventLp hF p a ha * F.resolventLp hF p b hb) := by
  have hA := F.resolventLp_compatible hF p a ha
  have hB := F.resolventLp_compatible hF p b hb
  apply (hA.sub hB).unique
  rw [F.resolvent_equation ha hb]
  exact (hA.comp hB).smul (b - a)

theorem resolventLp_commute (p : LpEndpoint) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Commute (F.resolventLp hF p a ha) (F.resolventLp hF p b hb) := by
  have hA := F.resolventLp_compatible hF p a ha
  have hB := F.resolventLp_compatible hF p b hb
  show _ * _ = _ * _
  apply (hA.comp hB).unique
  rw [(F.resolvent_commute ha hb).eq]
  exact hB.comp hA

theorem norm_resolventLp_sub_le (p : LpEndpoint) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖F.resolventLp hF p a ha - F.resolventLp hF p b hb‖ ≤ |a - b| / (a * b) := by
  rw [F.resolventLp_equation hF p ha hb, norm_smul, Real.norm_eq_abs]
  calc
    |b - a| * ‖F.resolventLp hF p a ha * F.resolventLp hF p b hb‖
      ≤ |b - a| * (‖F.resolventLp hF p a ha‖ * ‖F.resolventLp hF p b hb‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
    _ ≤ |b - a| * (a⁻¹ * b⁻¹) := by
      gcongr
      · exact F.resolventLp_opNorm_le hF p a ha
      · exact F.resolventLp_opNorm_le hF p b hb
    _ = |a - b| / (a * b) := by rw [abs_sub_comm, div_eq_mul_inv, mul_inv]

/-- The semigroup and resolvent algebra and norm bound, uniformly over the three endpoints. -/
theorem semigroup_resolvent_Lp (p : LpEndpoint) :
    F.semigroupLp hF p 0 = 1 ∧
    (∀ s t, F.semigroupLp hF p (s + t) = F.semigroupLp hF p s * F.semigroupLp hF p t) ∧
    ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      F.resolventLp hF p a ha - F.resolventLp hF p b hb =
        (b - a) • (F.resolventLp hF p a ha * F.resolventLp hF p b hb) ∧
      Commute (F.resolventLp hF p a ha) (F.resolventLp hF p b hb) ∧
      ‖F.resolventLp hF p a ha - F.resolventLp hF p b hb‖ ≤ |a - b| / (a * b) :=
  ⟨F.semigroupLp_zero hF p, F.semigroupLp_add hF p, fun _ _ ha hb =>
    ⟨F.resolventLp_equation hF p ha hb, F.resolventLp_commute hF p ha hb,
      F.norm_resolventLp_sub_le hF p ha hb⟩⟩

/-- The same positive normalization factor, cast into the kernel-mass scalar type. -/
theorem ofReal_one_div_rate (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (1 / a) = (ENNReal.ofReal a)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos ha]

theorem one_div_rate_toReal (a : ℝ) (ha : 0 < a) :
    ((ENNReal.ofReal a)⁻¹).toReal = 1 / a := by
  rw [← ofReal_one_div_rate a ha, ENNReal.toReal_ofReal (by positivity)]

theorem one_div_rate_ne_top (a : ℝ) (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ ≠ ⊤ := by
  rw [← ofReal_one_div_rate a ha]
  exact ENNReal.ofReal_ne_top

section Pairing

omit [IsFiniteMeasure μ] in
private theorem integrable_lpPair (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    Integrable (fun x => f x * g x) μ := by
  have h := (L1.integrable_coeFn f).smul_essSup (Lp.aestronglyMeasurable g)
    (by rw [← eLpNormEssSup, ← eLpNorm_exponent_top (Lp.aestronglyMeasurable g)];
        exact Lp.eLpNorm_ne_top g)
  exact h

/-- The integral pairing with a fixed essentially bounded class, as a continuous functional. -/
def lpPair (g : Lp ℝ ⊤ μ) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x * g x ∂μ
      map_add' f h := by
        calc
          (∫ x, (f + h) x * g x ∂μ) = ∫ x, (f x * g x + h x * g x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f h] with x hx
            rw [hx, Pi.add_apply, add_mul]
          _ = _ := integral_add (integrable_lpPair f g) (integrable_lpPair h g)
      map_smul' c f := by
        calc
          (∫ x, (c • f) x * g x ∂μ) = ∫ x, c • (f x * g x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with x hx
            rw [hx, Pi.smul_apply, smul_mul_assoc]
          _ = _ := integral_smul c _ } ‖g‖ (fun f => by
    calc
      ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖g‖ * ‖f x‖ ∂μ := by
        apply integral_mono_ae (integrable_lpPair f g).norm
          ((L1.integrable_coeFn f).norm.const_mul ‖g‖)
        filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp g)] with x hx
        rw [norm_mul, mul_comm ‖g‖]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖g‖ * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm])

omit [IsFiniteMeasure μ] in
theorem lpPair_apply (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g f = ∫ x, f x * g x ∂μ := rfl

private theorem lpPair_lp2ToLp1 (f : Lp ℝ 2 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g (lp2ToLp1 μ f) = ⟪f, lpTopToLp2 g⟫ := by
  rw [lpPair_apply, L2.inner_def, coeFn_lp2ToLp1]
  apply integral_congr_ae
  exact .of_forall (fun _ => by simp [RCLike.inner_apply, mul_comm])

private theorem LpCompatible.dual {T : EndLp (μ := μ) 2}
    {U : EndLp (μ := μ) 1} {W : EndLp (μ := μ) ⊤}
    (hU : LpCompatible .one T U) (hW : LpCompatible .top T W)
    (hT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g (U f) = lpPair (W g) f := by
  refine (denseRange_lp2ToLp1 (μ := μ)).induction_on
    (p := fun f => lpPair g (U f) = lpPair (W g) f) f
    (isClosed_eq ((lpPair g).continuous.comp U.continuous) (lpPair (W g)).continuous) ?_
  intro x
  have hU' : U (lp2ToLp1 μ x) = lp2ToLp1 μ (T x) := Subtype.ext (hU _ _ rfl)
  have hW' : lpTopToLp2 (W g) = T (lpTopToLp2 g) := Subtype.ext (hW _ _ rfl)
  rw [hU', lpPair_lp2ToLp1, lpPair_lp2ToLp1, hW', hT]

theorem semigroupLp_dual (t : ℝ≥0) (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g (F.semigroupLp hF .one t f) = lpPair (F.semigroupLp hF .top t g) f :=
  LpCompatible.dual (F.semigroupLp_compatible hF .one t) (F.semigroupLp_compatible hF .top t)
    (F.semigroup_symm t) f g

theorem resolventLp_dual {a : ℝ} (ha : 0 < a) (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g (F.resolventLp hF .one a ha f) = lpPair (F.resolventLp hF .top a ha g) f :=
  LpCompatible.dual (F.resolventLp_compatible hF .one a ha) (F.resolventLp_compatible hF .top a ha)
    (F.resolvent_symm a ha) f g

theorem normalizedResolventLp_dual {a : ℝ} (ha : 0 < a) (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    lpPair g (F.normalizedResolventLp hF .one a ha f) =
      lpPair (F.normalizedResolventLp hF .top a ha g) f := by
  refine LpCompatible.dual (F.normalizedResolventLp_compatible hF .one a ha)
    (F.normalizedResolventLp_compatible hF .top a ha) (fun x y => ?_) f g
  simp only [normalizedResolvent, smul_apply, real_inner_smul_left,
    real_inner_smul_right, F.resolvent_symm]

end Pairing

theorem semigroupLp_continuous_one (f : Lp ℝ 1 μ) :
    Continuous (fun t => F.semigroupLp hF .one t f) :=
  F.semigroupL1_continuous hF f

theorem semigroupLp_continuous_two (f : Lp ℝ 2 μ) :
    Continuous (fun t => F.semigroupLp hF .two t f) :=
  F.semigroup_continuous f

/-- Weak-star time continuity tested by each integrable class. -/
theorem semigroupLp_continuous_top (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    Continuous (fun t => lpPair (F.semigroupLp hF .top t g) f) := by
  simp_rw [← F.semigroupLp_dual hF]
  exact (lpPair g).continuous.comp (F.semigroupLp_continuous_one hF f)

section Laplace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem laplaceOrbit_integrable (S : ℝ≥0 → X →L[ℝ] X) (hS : ∀ t, ‖S t‖ ≤ 1)
    (hC : ∀ f, Continuous (fun t => S t f)) {a : ℝ} (ha : 0 < a) (f : X) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) • S t.toNNReal f) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖f‖).mono'
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((hC f).comp continuous_real_toNNReal)).aestronglyMeasurable
  · exact .of_forall fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using (S t.toNNReal).le_of_opNorm_le (hS _) f)
        (Real.exp_pos _).le

private def laplaceOrbit (S : ℝ≥0 → X →L[ℝ] X) (hS : ∀ t, ‖S t‖ ≤ 1)
    (hC : ∀ f, Continuous (fun t => S t f)) {a : ℝ} (ha : 0 < a) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun f := ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • S t.toNNReal f
      map_add' f g := by
        simp only [map_add, smul_add]
        exact integral_add (laplaceOrbit_integrable S hS hC ha f)
          (laplaceOrbit_integrable S hS hC ha g)
      map_smul' c f := by
        simp only [RingHom.id_apply, map_smul]
        simp_rw [smul_comm (Real.exp _) c]
        exact integral_smul c _ } a⁻¹ (fun f => by
    change ‖∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • S t.toNNReal f‖ ≤ a⁻¹ * ‖f‖
    have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ‖Real.exp (-a * t) • S t.toNNReal f‖ ≤ Real.exp (-a * t) * ‖f‖ := by
      apply ae_of_all
      intro t
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using (S t.toNNReal).le_of_opNorm_le (hS _) f)
        (Real.exp_pos _).le
    refine (norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖f‖) hbound).trans_eq ?_
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp [one_div])

open private lp2ToLp1_bound from Ginibre.Dirichlet.MarkovResolvent

private def lp2ToLp1CLM : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (lp2ToLp1 μ).mkContinuous _ lp2ToLp1_bound

theorem integrableOn_laplace_semigroupLp_one {a : ℝ} (ha : 0 < a) (f : Lp ℝ 1 μ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) • F.semigroupLp hF .one t.toNNReal f) (Ioi 0) :=
  laplaceOrbit_integrable (F.semigroupLp hF .one) (F.semigroupLp_opNorm_le hF .one)
    (F.semigroupLp_continuous_one hF) ha f

theorem laplace_semigroupLp_one {a : ℝ} (ha : 0 < a) (f : Lp ℝ 1 μ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • F.semigroupLp hF .one t.toNNReal f =
      F.resolventLp hF .one a ha f := by
  let A : EndLp (μ := μ) 1 := laplaceOrbit (F.semigroupLp hF .one)
    (F.semigroupLp_opNorm_le hF .one) (F.semigroupLp_continuous_one hF) ha
  change A f = _
  refine (denseRange_lp2ToLp1 (μ := μ)).induction_on
    (p := fun f => A f = F.resolventLp hF .one a ha f) f
    (isClosed_eq A.continuous (F.resolventLp hF .one a ha).continuous) ?_
  intro g
  change (∫ t in Ioi (0 : ℝ),
      Real.exp (-a * t) • F.semigroupL1 hF t.toNNReal (lp2ToLp1 μ g)) = _
  simp_rw [F.semigroupL1_lp2ToLp1 hF]
  have hR : F.resolventLp hF .one a ha (lp2ToLp1 μ g) = lp2ToLp1 μ (F.resolvent a ha g) :=
    Subtype.ext (F.resolventLp_compatible hF .one a ha _ _ rfl)
  rw [hR]
  change (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • lp2ToLp1CLM (F.semigroup t.toNNReal g)) =
    lp2ToLp1CLM (F.resolvent a ha g)
  calc
    _ = ∫ t in Ioi (0 : ℝ), lp2ToLp1CLM (Real.exp (-a * t) • F.semigroup t.toNNReal g) :=
      integral_congr_ae (.of_forall fun t => (lp2ToLp1CLM.map_smul _ _).symm)
    _ = _ := by rw [lp2ToLp1CLM.integral_comp_comm (F.integrableOn_laplace_semigroup ha g),
      F.laplace_semigroup ha]

theorem laplace_semigroupLp_two {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 μ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • F.semigroupLp hF .two t.toNNReal f =
      F.resolventLp hF .two a ha f := by
  change (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • F.semigroup t.toNNReal f) = _
  rw [F.laplace_semigroup ha]
  exact (Subtype.ext (F.resolventLp_compatible hF .two a ha f f rfl)).symm

theorem integrableOn_laplace_semigroupLp_top {a : ℝ} (ha : 0 < a)
    (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) *
      lpPair (F.semigroupLp hF .top t.toNNReal g) f) (Ioi 0) := by
  have h := (lpPair g).integrable_comp (F.integrableOn_laplace_semigroupLp_one hF ha f)
  apply h.congr
  apply ae_of_all
  intro t
  dsimp only
  rw [← F.semigroupLp_dual hF]
  exact (lpPair g).map_smul _ _

/-- Weak-star Laplace identity, with a scalar integral against each (L^1) test. -/
theorem laplace_semigroupLp_top {a : ℝ} (ha : 0 < a) (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * lpPair (F.semigroupLp hF .top t.toNNReal g) f =
      lpPair (F.resolventLp hF .top a ha g) f := by
  simp_rw [← F.semigroupLp_dual hF, ← F.resolventLp_dual hF ha]
  calc
    _ = ∫ t in Ioi (0 : ℝ), lpPair g (Real.exp (-a * t) • F.semigroupLp hF .one t.toNNReal f) :=
      integral_congr_ae (.of_forall fun t => ((lpPair g).map_smul _ _).symm)
    _ = _ := by rw [(lpPair g).integral_comp_comm (F.integrableOn_laplace_semigroupLp_one hF ha f),
      F.laplace_semigroupLp_one hF ha]

end Laplace

/-- Rates for the resolvent limit at infinity. -/
abbrev LpRate := {a : ℝ // 0 < a}

private theorem tendsto_lpRate_val : Tendsto (fun a : LpRate => a.val) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let a : LpRate := ⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop a] with c hc
  exact (le_max_right (1 : ℝ) b).trans hc

private theorem tendsto_of_dense_contractions {ι Y X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {l : Filter ι} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, ‖A i‖ ≤ 1) {j : Y → X} (hj : DenseRange j)
    (h : ∀ y, Tendsto (fun i => A i (j y)) l (𝓝 (j y))) (x : X) :
    Tendsto (fun i => A i x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy⟩ := hj.exists_dist_lt x (ε := ε / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (h y)) (ε / 3) (by positivity)] with i hi
  have hc : dist (A i x) (A i (j y)) ≤ dist x (j y) := by
    simpa only [dist_eq_norm, ← map_sub, one_mul] using (A i).le_of_opNorm_le (hA i) (x - j y)
  have ht := dist_triangle4 (A i x) (A i (j y)) (j y) x
  linarith [dist_comm x (j y)]

theorem tendsto_normalizedResolventLp_two (f : Lp ℝ 2 μ) :
    Tendsto (fun a : LpRate => F.normalizedResolventLp hF .two a.val a.property f)
      atTop (𝓝 f) := by
  apply tendsto_of_dense_contractions (fun a : LpRate => F.normalizedResolventLp_opNorm_le hF .two a.val a.property)
    (F.resolvent_denseRange zero_lt_one)
  intro y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let z := F.resolvent 1 zero_lt_one y
  have hlim : Tendsto (fun a : LpRate => a.val⁻¹ * ‖z - y‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_lpRate_val).mul_const ‖z - y‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) hlim
  have hs := F.resolvent_shift a.property zero_lt_one y
  change F.resolvent a.val a.property (y + (a.val - 1) • z) = z at hs
  simp only [map_add, sub_smul, one_smul, map_sub, map_smul] at hs
  have hd : a.val • F.resolvent a.val a.property z - z = F.resolvent a.val a.property (z - y) := by
    rw [map_sub]
    linear_combination (norm := abel) hs
  change ‖a.val • F.resolvent a.val a.property z - z‖ ≤ a.val⁻¹ * ‖z - y‖
  rw [hd, ← div_eq_inv_mul, le_div_iff₀ a.property, mul_comm]
  exact F.resolvent_bound a.val a.property (z - y)

theorem tendsto_normalizedResolventLp_one (f : Lp ℝ 1 μ) :
    Tendsto (fun a : LpRate => F.normalizedResolventLp hF .one a.val a.property f)
      atTop (𝓝 f) := by
  apply tendsto_of_dense_contractions (fun a : LpRate =>
      F.normalizedResolventLp_opNorm_le hF .one a.val a.property) denseRange_lp2ToLp1
  intro y
  have he (a : LpRate) :
      F.normalizedResolventLp hF .one a.val a.property (lp2ToLp1 μ y) =
        lp2ToLp1CLM (F.normalizedResolventLp hF .two a.val a.property y) :=
    Subtype.ext (F.normalizedResolventLp_compatible hF .one a.val a.property _ _ rfl)
  simp_rw [he]
  exact lp2ToLp1CLM.continuous.continuousAt.tendsto.comp (F.tendsto_normalizedResolventLp_two hF y)

/-- The normalized (L^infty) resolvent converges to the identity against each (L^1) test. -/
theorem tendsto_normalizedResolventLp_top (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    Tendsto (fun a : LpRate => lpPair (F.normalizedResolventLp hF .top a.val a.property g) f)
      atTop (𝓝 (lpPair g f)) := by
  simp_rw [← F.normalizedResolventLp_dual hF]
  exact (lpPair g).continuous.continuousAt.tendsto.comp (F.tendsto_normalizedResolventLp_one hF f)

/-- At the finite endpoints all limits and the Laplace integral are strong in the value space. -/
theorem semigroup_resolventLp_finite (p : LpEndpoint) (hp : p.exponent ≠ ⊤)
    (f : Lp ℝ p.exponent μ) :
    Continuous (fun t => F.semigroupLp hF p t f) ∧
    Tendsto (fun a : LpRate => F.normalizedResolventLp hF p a.val a.property f) atTop (𝓝 f) ∧
    ∀ (a : ℝ) (ha : 0 < a),
      IntegrableOn (fun t : ℝ => Real.exp (-a * t) • F.semigroupLp hF p t.toNNReal f) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • F.semigroupLp hF p t.toNNReal f =
        F.resolventLp hF p a ha f := by
  cases p with
  | one => exact ⟨F.semigroupLp_continuous_one hF f, F.tendsto_normalizedResolventLp_one hF f,
      fun _ ha => ⟨F.integrableOn_laplace_semigroupLp_one hF ha f, F.laplace_semigroupLp_one hF ha f⟩⟩
  | two => exact ⟨F.semigroupLp_continuous_two hF f, F.tendsto_normalizedResolventLp_two hF f,
      fun _ ha => ⟨F.integrableOn_laplace_semigroup ha f, F.laplace_semigroupLp_two hF ha f⟩⟩
  | top => exact (hp rfl).elim

/-- At the infinite endpoint the time and rate limits and the Laplace formula are tested in
the (L¹) pairing. -/
theorem semigroup_resolventLp_top (f : Lp ℝ 1 μ) (g : Lp ℝ ⊤ μ) :
    Continuous (fun t => lpPair (F.semigroupLp hF .top t g) f) ∧
    Tendsto (fun a : LpRate => lpPair (F.normalizedResolventLp hF .top a.val a.property g) f)
      atTop (𝓝 (lpPair g f)) ∧
    ∀ (a : ℝ) (ha : 0 < a),
      IntegrableOn (fun t : ℝ => Real.exp (-a * t) *
        lpPair (F.semigroupLp hF .top t.toNNReal g) f) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * lpPair (F.semigroupLp hF .top t.toNNReal g) f =
        lpPair (F.resolventLp hF .top a ha g) f :=
  ⟨F.semigroupLp_continuous_top hF f g, F.tendsto_normalizedResolventLp_top hF f g,
    fun _ ha => ⟨F.integrableOn_laplace_semigroupLp_top hF ha f g, F.laplace_semigroupLp_top hF ha f g⟩⟩

end Ginibre.Dirichlet.ClosedForm
