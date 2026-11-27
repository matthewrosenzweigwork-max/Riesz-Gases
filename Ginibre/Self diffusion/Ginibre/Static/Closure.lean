import Ginibre.Static.Logic























namespace Ginibre.Static

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {ν : Measure Ω} {νs : Measure Ωs}

/-! ## `L²` trials and their classes in `H3` -/

/-- A trial with all three components in `L²`. -/
def IsL2 (ν : Measure Ω) (νs : Measure Ωs) (t : Trial Ω Ωs) : Prop :=
  MemLp t.val 2 ν ∧ MemLp t.D 2 ν ∧ MemLp t.grad 2 νs

/-- The `L²` part of a trial class. -/
def l2Part (ν : Measure Ω) (νs : Measure Ωs) (T : Set (Trial Ω Ωs)) : Set (Trial Ω Ωs) :=
  {t | t ∈ T ∧ IsL2 ν νs t}

lemma l2Part_subset (T : Set (Trial Ω Ωs)) : l2Part ν νs T ⊆ T := fun _ h => h.1

lemma l2Part_mono {T T' : Set (Trial Ω Ωs)} (h : T ⊆ T') : l2Part ν νs T ⊆ l2Part ν νs T' :=
  fun _ ht => ⟨h ht.1, ht.2⟩

/-- The `H3` class of an `L²` trial. -/
def Trial.toH3 (t : Trial Ω Ωs) (h : IsL2 ν νs t) : H3 ν νs :=
  (h.1.toLp t.val, h.2.1.toLp t.D, h.2.2.toLp t.grad)

lemma action_toH3 (t : Trial Ω Ωs) (h : IsL2 ν νs t) (a : ℂ) :
    action ν νs a (t.toH3 h).toTrial = action ν νs a t :=
  action_congr_ae (MemLp.coeFn_toLp h.2.1) (MemLp.coeFn_toLp h.2.2) a

lemma toH3_mem_trialGraph {T : Set (Trial Ω Ωs)} {t : Trial Ω Ωs} (ht : t ∈ T)
    (h : IsL2 ν νs t) : t.toH3 h ∈ trialGraph ν νs T :=
  ⟨t, ht, MemLp.coeFn_toLp h.1, MemLp.coeFn_toLp h.2.1, MemLp.coeFn_toLp h.2.2⟩

/-- Every element of the graph is the class of an `L²` trial of the class. -/
lemma exists_of_mem_trialGraph {T : Set (Trial Ω Ωs)} {x : H3 ν νs}
    (hx : x ∈ trialGraph ν νs T) : ∃ t ∈ T, ∃ h : IsL2 ν νs t, t.toH3 h = x := by
  obtain ⟨t, ht, h1, h2, h3⟩ := hx
  have hL : IsL2 ν νs t :=
    ⟨(Lp.memLp x.1).ae_eq h1, (Lp.memLp x.2.1).ae_eq h2, (Lp.memLp x.2.2).ae_eq h3⟩
  refine ⟨t, ht, hL, Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))⟩
  · exact (MemLp.coeFn_toLp hL.1).trans h1.symm
  · exact (MemLp.coeFn_toLp hL.2.1).trans h2.symm
  · exact (MemLp.coeFn_toLp hL.2.2).trans h3.symm



lemma lintegral_enorm_sq_Lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : Lp E 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The action of an `H3` element as an `L²` distance: `Q_a(x) = ‖a·1 − G‖² + ‖H‖²`. -/
lemma action_toTrial_eq_enorm [IsFiniteMeasure ν] (x : H3 ν νs) (a : ℂ) :
    action ν νs a x.toTrial = ‖Lp.const 2 ν a - x.2.1‖ₑ ^ 2 + ‖x.2.2‖ₑ ^ 2 := by
  rw [← lintegral_enorm_sq_Lp, ← lintegral_enorm_sq_Lp]
  unfold action H3.toTrial
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (Lp.const 2 ν a) x.2.1, Lp.coeFn_const 2 ν a] with η h1 h2
  rw [h1, Pi.sub_apply, h2]
  rfl


theorem continuous_action_toTrial [IsFiniteMeasure ν] (a : ℂ) :
    Continuous fun x : H3 ν νs => action ν νs a x.toTrial := by
  simp_rw [action_toTrial_eq_enorm]
  have hG : Continuous fun x : H3 ν νs => x.2.1 := continuous_fst.comp continuous_snd
  have hH : Continuous fun x : H3 ν νs => x.2.2 := continuous_snd.comp continuous_snd
  have hc : Continuous fun _ : H3 ν νs => Lp.const 2 ν a := continuous_const
  exact ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp (hc.sub hG))).add
    ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp hH))

lemma isClosed_le_action [IsFiniteMeasure ν] (c : ℝ≥0∞) (a : ℂ) :
    IsClosed {x : H3 ν νs | c ≤ action ν νs a x.toTrial} :=
  isClosed_le continuous_const (continuous_action_toTrial a)

/-! ## Span versus set (L7-DEFS open item 3) -/

/-- The span hypothesis: the span of the core triples lies in the closure of the *set* of core
triples.  Under it, the relaxed graph is the closure of the set (`relaxedGraph_eq_closure`). -/
def GraphSpanClosed (ν : Measure Ω) (νs : Measure Ωs) (T : Set (Trial Ω Ωs)) : Prop :=
  (Submodule.span ℝ (trialGraph ν νs T) : Set (H3 ν νs)) ⊆ closure (trialGraph ν νs T)

theorem relaxedGraph_eq_closure {T : Set (Trial Ω Ωs)} (h : GraphSpanClosed ν νs T) :
    (relaxedGraph ν νs (trialGraph ν νs T) : Set (H3 ν νs)) = closure (trialGraph ν νs T) := by
  unfold relaxedGraph
  rw [Submodule.topologicalClosure_coe]
  refine le_antisymm ?_ (closure_mono Submodule.subset_span)
  exact closure_minimal h isClosed_closure

/-- A linear trial class: contains `0` and is closed under componentwise sums and real scalar
multiples. -/
def IsLinearClass (T : Set (Trial Ω Ωs)) : Prop :=
  (0 : Trial Ω Ωs) ∈ T ∧
  (∀ t ∈ T, ∀ s ∈ T, (⟨t.val + s.val, t.D + s.D, t.grad + s.grad⟩ : Trial Ω Ωs) ∈ T) ∧
  (∀ c : ℝ, ∀ t ∈ T, (⟨c • t.val, c • t.D, c • t.grad⟩ : Trial Ω Ωs) ∈ T)

/-- For a linear class the graph is a submodule of `H3`. -/
def graphSubmodule {T : Set (Trial Ω Ωs)} (hT : IsLinearClass T) : Submodule ℝ (H3 ν νs) where
  carrier := trialGraph ν νs T
  zero_mem' := ⟨0, hT.1, Lp.coeFn_zero ℝ 2 ν, Lp.coeFn_zero ℂ 2 ν, Lp.coeFn_zero ℂ 2 νs⟩
  add_mem' := by
    rintro x y ⟨t, ht, h1, h2, h3⟩ ⟨s, hs, k1, k2, k3⟩
    exact ⟨_, hT.2.1 t ht s hs, (Lp.coeFn_add x.1 y.1).trans (h1.add k1),
      (Lp.coeFn_add x.2.1 y.2.1).trans (h2.add k2), (Lp.coeFn_add x.2.2 y.2.2).trans (h3.add k3)⟩
  smul_mem' := by
    rintro c x ⟨t, ht, h1, h2, h3⟩
    exact ⟨_, hT.2.2 c t ht, (Lp.coeFn_smul c x.1).trans (h1.const_smul c),
      (Lp.coeFn_smul c x.2.1).trans (h2.const_smul c),
      (Lp.coeFn_smul c x.2.2).trans (h3.const_smul c)⟩

/-- **Span versus set, proved for a linear class.** -/
theorem graphSpanClosed_of_isLinearClass {T : Set (Trial Ω Ωs)} (hT : IsLinearClass T) :
    GraphSpanClosed ν νs T := by
  have : Submodule.span ℝ (trialGraph ν νs T) = graphSubmodule (ν := ν) (νs := νs) hT :=
    Submodule.span_eq (graphSubmodule hT)
  intro x hx
  rw [this] at hx
  exact subset_closure hx

/-- `gradient` is additive on functions differentiable at the point. -/
lemma gradient_add_of_differentiableAt {f g : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  unfold gradient
  have : (fun y => f y + g y) = f + g := rfl
  rw [this, fderiv_add hf hg, map_add]

/-- `gradient` is real-homogeneous on functions differentiable at the point. -/
lemma gradient_smul_of_differentiableAt {f : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (c : ℝ) : gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  have : (fun y => c * f y) = c • f := rfl
  rw [this, fderiv_const_smul hf c, map_smul]

omit [MeasurableSpace Ω] [MeasurableSpace Ωs] in
/-- **Linearity of a kinematic core.**  If `C` contains `0`, is closed under `+` and real
scalar multiplication, and every `g ∈ C` is differentiable along translations and single-particle
moves at `0`, then its trial class is linear (the derivatives `D`, `∇` are linear on `C`). -/
theorem isLinearClass_trials (κ : Kinematics Ω Ωs) {C : Set (Ω → ℝ)} (h0 : (0 : Ω → ℝ) ∈ C)
    (hadd : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C) (hsmul : ∀ c : ℝ, ∀ g ∈ C, c • g ∈ C)
    (hdD : ∀ g ∈ C, ∀ η, DifferentiableAt ℝ (fun a : ℂ => g (κ.shift a η)) 0)
    (hdG : ∀ g ∈ C, ∀ p, DifferentiableAt ℝ (fun h : ℂ => g (κ.move p h)) 0) :
    IsLinearClass (κ.trials C) := by
  refine ⟨κ.zero_mem_trials h0, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g + h, hadd g hg h hh, ?_⟩
    simp only [Kinematics.trialOf, Trial.mk.injEq, true_and]
    constructor
    · funext η
      exact gradient_add_of_differentiableAt (hdD g hg η) (hdD h hh η)
    · funext p
      exact gradient_add_of_differentiableAt (hdG g hg p) (hdG h hh p)
  · rintro c _ ⟨g, hg, rfl⟩
    refine ⟨c • g, hsmul c g hg, ?_⟩
    simp only [Kinematics.trialOf, Trial.mk.injEq, true_and]
    constructor
    · funext η
      exact gradient_smul_of_differentiableAt (hdD g hg η) c
    · funext p
      exact gradient_smul_of_differentiableAt (hdG g hg p) c

/-! ## B4a: infimum over the relaxed graph = infimum over the core -/

/-- Every element of the relaxed graph obeys any lower bound valid on the `L²` core trials. -/
theorem le_action_of_mem_graphTrials [IsFiniteMeasure ν] {T : Set (Trial Ω Ωs)}
    (hspan : GraphSpanClosed ν νs T) {c : ℝ≥0∞} {a : ℂ}
    (hc : ∀ t ∈ l2Part ν νs T, c ≤ action ν νs a t) :
    ∀ s ∈ graphTrials ν νs T, c ≤ action ν νs a s := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ closure (trialGraph ν νs T) := by
    rw [← relaxedGraph_eq_closure hspan]; exact hx
  have hsub : trialGraph ν νs T ⊆ {x : H3 ν νs | c ≤ action ν νs a x.toTrial} := by
    intro y hy
    obtain ⟨t, ht, hL, rfl⟩ := exists_of_mem_trialGraph hy
    show c ≤ action ν νs a (t.toH3 hL).toTrial
    rw [action_toH3]
    exact hc t ⟨ht, hL⟩
  exact closure_minimal hsub (isClosed_le_action c a) hx'

/-- **B4a.** `inf_Γ Q_a = inf_{L² core trials} Q_a`, under the span hypothesis. -/
theorem coeff_graphTrials_eq [IsFiniteMeasure ν] {T : Set (Trial Ω Ωs)}
    (hspan : GraphSpanClosed ν νs T) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a = coeff ν νs (l2Part ν νs T) a := by
  apply le_antisymm
  · exact le_coeff_iff.2 fun t ht => coeff_graphTrials_le ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 a
  · exact le_coeff_iff.2 (le_action_of_mem_graphTrials hspan fun t ht => coeff_le_action ht a)

/-- **B4a for a linear class.** -/
theorem coeff_graphTrials_eq_of_isLinearClass [IsFiniteMeasure ν] {T : Set (Trial Ω Ωs)}
    (hT : IsLinearClass T) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a = coeff ν νs (l2Part ν νs T) a :=
  coeff_graphTrials_eq (graphSpanClosed_of_isLinearClass hT) a



/-- The bounded part of a class: trials with a bounded value. -/
def boundedPart (T : Set (Trial Ω Ωs)) : Set (Trial Ω Ωs) :=
  {t | t ∈ T ∧ ∃ M : ℝ, ∀ η, |t.val η| ≤ M}

omit [MeasurableSpace Ω] [MeasurableSpace Ωs] in
lemma boundedPart_subset (T : Set (Trial Ω Ωs)) : boundedPart T ⊆ T := fun _ h => h.1

/-- **Truncation data** (to be supplied by the Ginibre instance from T-Trunc, with
`trunc k g = χ_k ∘ g` and `Tb = boundedPart T`): maps `trunc k` sending trials of `T` into `Tb`,
preserving `L²`, and converging to the original trial in the graph norm of `H3`. -/
structure Truncation (ν : Measure Ω) (νs : Measure Ωs) (T Tb : Set (Trial Ω Ωs)) where
  /-- the truncation maps `t ↦ χ_k ∘ t` -/
  trunc : ℕ → Trial Ω Ωs → Trial Ω Ωs
  /-- truncations of core trials are bounded core trials -/
  trunc_mem : ∀ k, ∀ t ∈ T, trunc k t ∈ Tb
  /-- truncation preserves `L²` -/
  trunc_isL2 : ∀ k, ∀ t ∈ T, IsL2 ν νs t → IsL2 ν νs (trunc k t)
  /-- graph-norm convergence `(χ_k ∘ g, D(χ_k ∘ g), ∇(χ_k ∘ g)) → (g, Dg, ∇g)` in `H3` -/
  tendsto : ∀ t (ht : t ∈ T) (h : IsL2 ν νs t),
    Tendsto (fun k => (trunc k t).toH3 (trunc_isL2 k t ht h)) atTop (𝓝 (t.toH3 h))

/-- Non-vacuity of the structure: if `T ⊆ Tb`, the identity is a truncation. -/
def Truncation.ofSubset {T Tb : Set (Trial Ω Ωs)} (h : T ⊆ Tb) : Truncation ν νs T Tb where
  trunc := fun _ t => t
  trunc_mem := fun _ _ ht => h ht
  trunc_isL2 := fun _ _ _ hL => hL
  tendsto := fun _ _ _ => tendsto_const_nhds

/-- A lower bound passes from the truncations to the trial (continuity of `Q_a`). -/
theorem le_action_of_truncation [IsFiniteMeasure ν] {T Tb : Set (Trial Ω Ωs)}
    (tr : Truncation ν νs T Tb) {c : ℝ≥0∞} {a : ℂ} {t : Trial Ω Ωs} (ht : t ∈ l2Part ν νs T)
    (hk : ∀ k, c ≤ action ν νs a (tr.trunc k t)) : c ≤ action ν νs a t := by
  have hmem := (isClosed_le_action (νs := νs) c a).mem_of_tendsto (tr.tendsto t ht.1 ht.2)
    (Eventually.of_forall fun k => by
      show c ≤ action ν νs a ((tr.trunc k t).toH3 _).toTrial
      rw [action_toH3]; exact hk k)
  simpa [action_toH3] using hmem

/-- **Truncation reduction.** A lower bound `c` valid for every `L²` trial of the bounded class
`Tb` holds on the whole relaxed graph `Γ` of `T` (span hypothesis + truncation data). -/
theorem lowerBound_graphTrials_of_truncation [IsFiniteMeasure ν] {T Tb : Set (Trial Ω Ωs)}
    (hspan : GraphSpanClosed ν νs T) (tr : Truncation ν νs T Tb) {c : ℝ≥0∞} {a : ℂ}
    (hb : ∀ t ∈ l2Part ν νs Tb, c ≤ action ν νs a t) :
    ∀ s ∈ graphTrials ν νs T, c ≤ action ν νs a s :=
  le_action_of_mem_graphTrials hspan fun t ht => le_action_of_truncation tr ht fun k =>
    hb _ ⟨tr.trunc_mem k t ht.1, tr.trunc_isL2 k t ht.1 ht.2⟩

/-- **`d_Γ = d_b`.** With `Tb ⊆ T` (e.g. `Tb = boundedPart T`), the infimum over the relaxed
graph equals the infimum over the `L²` bounded trials. -/
theorem coeff_graphTrials_eq_bounded [IsFiniteMeasure ν] {T Tb : Set (Trial Ω Ωs)}
    (hspan : GraphSpanClosed ν νs T) (tr : Truncation ν νs T Tb) (hsub : Tb ⊆ T) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a = coeff ν νs (l2Part ν νs Tb) a := by
  rw [coeff_graphTrials_eq hspan]
  apply le_antisymm (coeff_mono (l2Part_mono hsub) a)
  exact le_coeff_iff.2 fun t ht => le_action_of_truncation tr ht fun k =>
    coeff_le_action (show tr.trunc k t ∈ l2Part ν νs Tb from
      ⟨tr.trunc_mem k t ht.1, tr.trunc_isL2 k t ht.1 ht.2⟩) a

/-- **Conditional transfer (T-Transfer ↓).** If `d₀ > 0` bounds `Q_e` below on every `L²`
bounded trial for every unit `e`, then `StaticPositiveDiffusion` holds on `Γ`.  The bounded
lower bound is a hypothesis; nothing here proves it for Ginibre. -/
theorem staticPositiveDiffusion_graph_of_bounded [IsFiniteMeasure ν] {T Tb : Set (Trial Ω Ωs)}
    (hspan : GraphSpanClosed ν νs T) (tr : Truncation ν νs T Tb) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hb : ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ l2Part ν νs Tb, ENNReal.ofReal d₀ ≤ action ν νs e t) :
    StaticPositiveDiffusion ν νs (graphTrials ν νs T) := by
  unfold StaticPositiveDiffusion
  exact ⟨d₀, hd₀, fun e he => lowerBound_graphTrials_of_truncation hspan tr (hb e he)⟩

end

end Ginibre.Static
