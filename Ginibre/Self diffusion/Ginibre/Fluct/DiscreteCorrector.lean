import Ginibre.Dyn.RootedCondKernel
import Ginibre.Fluct.PhysicalTightness
import Ginibre.Fluct.RootedHistory

/-! The unit-step martingale approximation of the rooted Ginibre tag. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.Dyn
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.CharacteristicBrownian (coord)
open Ginibre.Dirichlet.DiffusionUniqueness (ev past)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient history_eval measurable_history)
open JointCovariance (JointPath rootKernel)

namespace Ginibre.Fluct

def squareMatrixEntry (ij : Fin 2 × Fin 2) : ℝ := if ij.1 = ij.2 then d else 0

def StepApproximation : Prop :=
  ∃ m : JointPath → ℂ, Measurable[past (X := TaggedCore.Lab) 1] m ∧ MemLp m 2 root ∧
    (∀ k : ℕ, ∀ A : Set JointPath, MeasurableSet[pairPast (k : ℝ≥0)] A →
      (∫ w in A, m (SegmentLaw.centeredFuture (k : ℝ≥0) w) ∂rootCompleted) = 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ w,
      ‖X (n : ℝ≥0) w - X 0 w -
        ∑ k ∈ Finset.range n, m (SegmentLaw.centeredFuture (k : ℝ≥0) w)‖^2 ∂root)
      atTop (𝓝 0) ∧
    ∃ c : Fin 2 × Fin 2 → Conf → ℝ, ∀ ij,
      Measurable (c ij) ∧ Integrable (c ij) palmLaw ∧
      (∫ η, c ij η ∂palmLaw) = squareMatrixEntry ij ∧
      ∀ k : ℕ, ∀ A : Set JointPath, MeasurableSet[pairPast (k : ℝ≥0)] A →
        (∫ w in A,
          coord ij.1 (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) *
          coord ij.2 (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) ∂rootCompleted) =
        ∫ w in A, c ij (Y (k : ℝ≥0) w) ∂rootCompleted

namespace DiscreteCorrector

private theorem rawPast_le (s : ℝ≥0) :
    past (X := TaggedCore.Lab) s ≤ ContinuousMap.measurableSpace :=
  iSup_le fun r : Iic s => (ContinuousMap.measurable_eval r.val).comap_le

theorem measurable_centeredFuture_past (s t : ℝ≥0) :
    Measurable[past (X := TaggedCore.Lab) (s+t), past (X := TaggedCore.Lab) t]
      (SegmentLaw.centeredFuture s) := by
  apply measurable_history
  intro r hr
  have evalRaw (a : ℝ≥0) (ha : a ≤ s+t) :
      Measurable[past (X := TaggedCore.Lab) (s+t)] (ev (X := TaggedCore.Lab) a) :=
    Measurable.of_comap_le (le_iSup (fun u : Iic (s+t) =>
      MeasurableSpace.comap (ev (X := TaggedCore.Lab) u.val) inferInstance) ⟨a, ha⟩)
  have hp := evalRaw (s+r) (add_le_add le_rfl hr)
  have hq := evalRaw s le_self_add
  simpa only [Function.comp_def, SegmentLaw.centeredFuture, JointCovariance.rootPath,
    JointCovariance.displacementPath, Ginibre.Dirichlet.DiffusionReversal.shift, ev,
    ContinuousMap.coe_mk, add_zero, Pi.sub_apply] using (hp.fst.sub hq.fst).prodMk hp.snd

theorem measurePreserving_centeredFuture (s : ℝ≥0) :
    MeasurePreserving (SegmentLaw.centeredFuture s) root root :=
  ⟨SegmentLaw.measurable_centeredFuture s,
    SegmentLaw.rootLaw_centeredFuture MarkedIdentity.ginInf_marked_competitor s⟩

/-- The real linear coordinate projection used in the contract. -/
def coordinate (i : Fin 2) : ℂ →L[ℝ] ℝ :=
  if i = 0 then Complex.reCLM else Complex.imCLM

theorem coordinate_apply (i : Fin 2) (z : ℂ) : coordinate i z = coord i z := by
  by_cases h : i = 0 <;> simp [coordinate, coord, h]

theorem coord_memLp (i : Fin 2) {m : JointPath → ℂ} (hm : MemLp m 2 root) :
    MemLp (fun w => coord i (m w)) 2 root := by
  simpa [Function.comp_def, coordinate_apply] using (coordinate i).comp_memLp' hm

private theorem integrable_coord_product {m : JointPath → ℂ} (hm : MemLp m 2 root)
    (ij : Fin 2 × Fin 2) : Integrable (fun w => coord ij.1 (m w) * coord ij.2 (m w)) root :=
  (coord_memLp ij.1 hm).integrable_mul (coord_memLp ij.2 hm)

/-- Conditional covariance of a square-integrable step against the pinned Palm rows. -/
def covarianceRow (m : JointPath → ℂ) (ij : Fin 2 × Fin 2) (η : Conf) : ℝ :=
  ∫ w, coord ij.1 (m w) * coord ij.2 (m w) ∂rootKernel η

/-- The row covariance is Borel and integrable. Its mean is the raw rooted step
second moment, and the same row represents every shifted conditional covariance. -/
theorem covarianceRow_spec {m : JointPath → ℂ} (hm : Measurable m)
    (hL2 : MemLp m 2 root) (ij : Fin 2 × Fin 2) :
    Measurable (covarianceRow m ij) ∧ Integrable (covarianceRow m ij) palmLaw ∧
      (∫ η, covarianceRow m ij η ∂palmLaw) =
        (∫ w, coord ij.1 (m w) * coord ij.2 (m w) ∂root) ∧
      ∀ s : ℝ≥0, ∀ A : Set JointPath, MeasurableSet[pairPast s] A →
        (∫ w in A, coord ij.1 (m (SegmentLaw.centeredFuture s w)) *
          coord ij.2 (m (SegmentLaw.centeredFuture s w)) ∂rootCompleted) =
        ∫ w in A, covarianceRow m ij (Y s w) ∂rootCompleted := by
  let g := fun w => coord ij.1 (m w) * coord ij.2 (m w)
  have hg : Measurable g :=
    ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp hm).mul
      ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp hm)
  have hgi : Integrable g (rootKernel ∘ₘ palmLaw) := integrable_coord_product hL2 ij
  have hrow : Measurable (covarianceRow m ij) :=
    (hg.stronglyMeasurable.integral_kernel (κ := rootKernel)).measurable
  have hnorm := Measure.integrable_integral_norm_of_integrable_comp hgi
  have hrowi : Integrable (covarianceRow m ij) palmLaw :=
    hnorm.mono hrow.aestronglyMeasurable
      (Eventually.of_forall fun w => (norm_integral_le_integral_norm g).trans (le_abs_self _))
  refine ⟨hrow, hrowi, ?_, fun s => (ginInf_jointHistoryL1 s g hg hgi).2⟩
  have hprod := (Measure.integrable_compProd_snd_iff hgi.aestronglyMeasurable).mpr hgi
  calc
    _ = ∫ p : Conf × JointPath, g p.2 ∂(palmLaw ⊗ₘ rootKernel) :=
      (Measure.integral_compProd hprod).symm
    _ = ∫ w, g w ∂root := by
      change _ = ∫ w, g w ∂(rootKernel ∘ₘ palmLaw)
      rw [← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]

private theorem rawPast_mono {s t : ℝ≥0} (hst : s ≤ t) :
    past (X := TaggedCore.Lab) s ≤ past (X := TaggedCore.Lab) t :=
  iSup_le fun r => le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl

private theorem rootCompleted_trim :
    rootCompleted.trim (le_eventuallyMeasurableSpace :
      ContinuousMap.measurableSpace ≤ ambient root) = root := by
  ext A hA
  rw [trim_measurableSet_eq _ hA]
  exact Measure.completion_apply root A

private theorem completed_setIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : JointPath → E} (hf : StronglyMeasurable f) {A : Set JointPath} (hA : MeasurableSet A) :
    (∫ w in A, f w ∂rootCompleted) = ∫ w in A, f w ∂root :=
  (setIntegral_trim le_eventuallyMeasurableSpace hf hA).trans
    (congrArg (fun μ : Measure JointPath => ∫ w in A, f w ∂μ) rootCompleted_trim)

/-- A raw-past version exists for the L² limit of raw unit-history variables. -/
theorem exists_raw_unit_version
    {u : ℕ → Lp ℂ 2 root} {v : Lp ℂ 2 root}
    (hu : ∀ n, ∃ f : JointPath → ℂ, Measurable[past (X := TaggedCore.Lab) 1] f ∧ u n =ᵐ[root] f)
    (hv : Tendsto u atTop (𝓝 v)) :
    ∃ m : JointPath → ℂ, Measurable[past (X := TaggedCore.Lab) 1] m ∧
      MemLp m 2 root ∧ v =ᵐ[root] m := by
  have hmem (n : ℕ) : u n ∈ lpMeas ℂ ℝ (past (X := TaggedCore.Lab) 1) 2 root := by
    obtain ⟨f, hfm, hfu⟩ := hu n
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f, hfm.stronglyMeasurable, hfu⟩
  have hv' := (isClosed_aestronglyMeasurable (F := ℂ) (μ := root)
    (p := (2 : ℝ≥0∞)) (rawPast_le 1)).mem_of_tendsto hv
    (Eventually.of_forall fun n => mem_lpMeas_iff_aestronglyMeasurable.mp (hmem n))
  obtain ⟨m, hm, hvm⟩ := hv'
  exact ⟨m, hm.measurable, MemLp.ae_eq hvm (Lp.memLp v), hvm⟩

abbrev StepMeanZero (m : JointPath → ℂ) : Prop :=
  ∀ k : ℕ, ∀ A : Set JointPath, MeasurableSet[pairPast (k : ℝ≥0)] A →
    (∫ w in A, m (SegmentLaw.centeredFuture (k : ℝ≥0) w) ∂rootCompleted) = 0

def coordStep (m : JointPath → ℂ) (i : Fin 2) (k : ℕ) (w : JointPath) : ℝ :=
  coord i (m (SegmentLaw.centeredFuture (k : ℝ≥0) w))

private theorem coordStep_memLp {m : JointPath → ℂ} (hL2 : MemLp m 2 root) (i : Fin 2) (k : ℕ) :
    MemLp (coordStep m i k) 2 root :=
  (coord_memLp i hL2).comp_measurePreserving (measurePreserving_centeredFuture k)

private theorem coordStep_measurable {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (i : Fin 2) (k : ℕ) :
    Measurable[past (X := TaggedCore.Lab) ((k : ℝ≥0) + 1)] (coordStep m i k) :=
  (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord i).comp
    (hm.comp (measurable_centeredFuture_past k 1))

private theorem coordStep_condExp_zero {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hz : StepMeanZero m) (i : Fin 2) (k : ℕ) :
    root[coordStep m i k | past (X := TaggedCore.Lab) (k : ℝ≥0)] =ᵐ[root] 0 := by
  have hP := rawPast_le (k : ℝ≥0)
  have hf := (coordStep_memLp hL2 i k).integrable (by norm_num)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hP hf (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro A hA _
  have hx : StronglyMeasurable (fun w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) :=
    (((hm.mono (rawPast_le 1) le_rfl).comp (SegmentLaw.measurable_centeredFuture _))).stronglyMeasurable
  have he : MeasurableSet[pairPast (k : ℝ≥0)] A := le_eventuallyMeasurableSpace A hA
  have hZ := hz k A he
  rw [completed_setIntegral_eq hx (hP A hA)] at hZ
  have hi := (hL2.comp_measurePreserving (measurePreserving_centeredFuture k)).integrable (by norm_num)
  simp_rw [coordStep, ← coordinate_apply]
  have hI := (coordinate i).integral_comp_comm (hi.integrableOn (s := A))
  rw [Function.comp_def] at hI
  rw [hI, hZ, map_zero]
  simp

/-- Distinct shifted coordinates of a square-integrable unit-step innovation are
orthogonal. The past test for the later increment is the completed pair past. -/
theorem cross_time_zero {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hz : StepMeanZero m) (i j : Fin 2) {k l : ℕ} (hkl : k < l) :
    (∫ w, coordStep m i k w * coordStep m j l w ∂root) = 0 := by
  have hkl' : (k : ℝ≥0) + 1 ≤ (l : ℝ≥0) := by exact_mod_cast Nat.succ_le_of_lt hkl
  have hpred := ((coordStep_measurable hm i k).mono (rawPast_mono hkl') le_rfl).stronglyMeasurable
  have hI := (coordStep_memLp hL2 i k).integrable_mul (coordStep_memLp hL2 j l)
  have hpull := condExp_mul_of_stronglyMeasurable_left hpred hI
    ((coordStep_memLp hL2 j l).integrable (by norm_num))
  rw [← integral_condExp (rawPast_le (l : ℝ≥0))]
  apply integral_eq_zero_of_ae
  filter_upwards [hpull, coordStep_condExp_zero hm hL2 hz j l] with w hw hw'
  change root[coordStep m i k * coordStep m j l | past (X := TaggedCore.Lab) (l : ℝ≥0)] w = 0
  rw [hw, Pi.mul_apply, hw', Pi.zero_apply, mul_zero]

private theorem same_time_covariance {m : JointPath → ℂ} (hm : Measurable m)
    (i j : Fin 2) (k : ℕ) :
    (∫ w, coordStep m i k w * coordStep m j k w ∂root) =
      ∫ w, coord i (m w) * coord j (m w) ∂root :=
  by
    let g := fun w => coord i (m w) * coord j (m w)
    have hg : Measurable g :=
      ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp hm).mul
        ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp hm)
    change (∫ w, g (SegmentLaw.centeredFuture k w) ∂root) = _
    rw [← integral_map (SegmentLaw.measurable_centeredFuture _).aemeasurable
      hg.aestronglyMeasurable, (measurePreserving_centeredFuture k).map_eq]

private theorem inner_real_of_ae {f g : Lp ℝ 2 root} {x y : JointPath → ℝ}
    (hf : f =ᵐ[root] x) (hg : g =ᵐ[root] y) :
    inner ℝ f g = ∫ w, x w * y w ∂root := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with w hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

private theorem norm_sq_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {f : Lp E 2 μ} {x : Ω → E} (hf : f =ᵐ[μ] x) :
    ‖f‖^2 = ∫ w, ‖x w‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae (hf.mono fun _ hw => by rw [hw, real_inner_self_eq_norm_sq])

/-- Finite-partial-sum covariance of a unit-step martingale innovation. -/
theorem martingaleCovariance_sum {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hz : StepMeanZero m) (i j : Fin 2) (n : ℕ) :
    (∫ w, (∑ k ∈ Finset.range n, coordStep m i k w) *
        (∑ k ∈ Finset.range n, coordStep m j k w) ∂root) =
      n * (∫ w, coord i (m w) * coord j (m w) ∂root) := by
  let f (i : Fin 2) (k : ℕ) := (coordStep_memLp hL2 i k).toLp (coordStep m i k)
  let S (i : Fin 2) (n : ℕ) := ∑ k ∈ Finset.range n, f i k
  have hco (i : Fin 2) : S i n =ᵐ[root] fun w => ∑ k ∈ Finset.range n, coordStep m i k w := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h (k : ℕ) : f i k =ᵐ[root] coordStep m i k := MemLp.coeFn_toLp _
    filter_upwards [eventuallyEq_sum (s := Finset.range n) fun k _ => h k] with w hw
    simpa only [Finset.sum_apply] using hw
  rw [← inner_real_of_ae (hco i) (hco j)]
  simp only [S, sum_inner, inner_sum]
  calc
    _ = ∑ k ∈ Finset.range n, ∫ w, coord i (m w) * coord j (m w) ∂root := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_eq_single_of_mem k hk]
      · rw [inner_real_of_ae (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
        exact same_time_covariance (hm.mono (rawPast_le 1) le_rfl) i j k
      · intro l _ hl
        rw [inner_real_of_ae (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
        rcases lt_or_gt_of_ne hl with h | h
        · exact cross_time_zero hm hL2 hz i j h
        · simpa only [mul_comm] using cross_time_zero hm hL2 hz j i h
    _ = _ := by simp

private theorem countedRoot_eq : SegmentLaw.root = root :=
  (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1

/-- The displacement at any fixed time is square integrable under the counted root law. -/
theorem physicalDisp_memLp (t : ℝ≥0) : MemLp (fun w => X t w - X 0 w) 2 root := by
  have hx := (T6Final.ginInf_E4Full.2.1 1 norm_one t).1
  have hy := (T6Final.ginInf_E4Full.2.1 Complex.I Complex.norm_I t).1
  rw [countedRoot_eq] at hx hy
  apply (memLp_two_iff_integrable_sq_norm
    (SegmentLaw.measurable_disp 0 t).aestronglyMeasurable).mpr
  convert hx.add hy using 1
  funext w
  change ‖SegmentLaw.disp 0 t w‖ ^ 2 =
    (VarianceT3.proj 1 0 t w)^2 + (VarianceT3.proj Complex.I 0 t w)^2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [VarianceT3.proj, Complex.inner, pow_two]

private theorem E4_covariance_entry (t : ℝ≥0) (i j : Fin 2) :
    VarianceT3.covMatrix t i j =
      ∫ w, coord i (X t w - X 0 w) * coord j (X t w - X 0 w) ∂root := by
  have h := T6Final.ginInf_E4Full.2.2.2.1 t
  have hz (i : Fin 2) : (∫ w, VarianceT3.coord i (SegmentLaw.disp 0 t w) ∂SegmentLaw.root) = 0 := by
    have hc (z : ℂ) : VarianceT3.coord i z = coordinate i z := by
      rw [coordinate_apply]
      rfl
    simp_rw [hc]
    rw [(coordinate i).integral_comp_comm h.1, h.2.1, map_zero]
  change (∫ w, (VarianceT3.coord i (SegmentLaw.disp 0 t w) -
      ∫ z, VarianceT3.coord i (SegmentLaw.disp 0 t z) ∂SegmentLaw.root) *
    (VarianceT3.coord j (SegmentLaw.disp 0 t w) -
      ∫ z, VarianceT3.coord j (SegmentLaw.disp 0 t z) ∂SegmentLaw.root) ∂SegmentLaw.root) = _
  rw [hz i, hz j, countedRoot_eq]
  simp only [sub_zero]
  rfl

/-- Along integer times, the normalized physical coordinate covariance is the
ordinary static coefficient times the identity. -/
theorem physical_covariance_tendsto (ij : Fin 2 × Fin 2) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ w, coord ij.1 (X (n : ℝ≥0) w - X 0 w) *
      coord ij.2 (X (n : ℝ≥0) w - X 0 w) ∂root) atTop (𝓝 (squareMatrixEntry ij)) := by
  have h := T6Final.ginInf_E4Full.2.2.2.2.2.2
  have hp := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h ij.1) ij.2
  have ht := hp.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  simpa [Function.comp_def, E4_covariance_entry, one_div, Ginibre.Static.DS0.Sigma,
    squareMatrixEntry, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using ht

/-- The sublinear squared-error condition for a candidate unit-step innovation. -/
abbrev StepError (m : JointPath → ℂ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ w,
    ‖X (n : ℝ≥0) w - X 0 w -
      ∑ k ∈ Finset.range n, m (SegmentLaw.centeredFuture (k : ℝ≥0) w)‖^2 ∂root) atTop (𝓝 0)

private theorem abs_coordinate_le (i : Fin 2) (z : ℂ) : |coordinate i z| ≤ ‖z‖ := by
  by_cases h : i = 0
  · simpa [coordinate, h] using Complex.abs_re_le_norm z
  · simpa [coordinate, h] using Complex.abs_im_le_norm z

private def coordinateLp (i : Fin 2) : Lp ℂ 2 root →L[ℝ] Lp ℝ 2 root :=
  (coordinate i).compLpL 2 root

private theorem coordinateLp_norm_le (i : Fin 2) (u : Lp ℂ 2 root) :
    ‖coordinateLp i u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hu : coordinateLp i u =ᵐ[root] fun w => coordinate i (u w) :=
    (coordinate i).coeFn_compLpL u
  rw [norm_sq_of_ae hu, norm_sq_of_ae (EventuallyEq.rfl (f := ⇑u))]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)) ?_
  exact Eventually.of_forall fun w => pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using abs_coordinate_le i (u w)) _

private theorem inner_diff_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b p q : ℕ → H} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (hp : Tendsto (fun n => ‖a n - p n‖) atTop (𝓝 0))
    (hq : Tendsto (fun n => ‖b n - q n‖) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ (a n) (b n) - inner ℝ (p n) (q n)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0)
  have hbound : ∀ᶠ n in atTop, ‖p n‖ ≤ C + 1 := by
    filter_upwards [hp.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    calc
      ‖p n‖ = ‖a n + (p n - a n)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖a n‖ + ‖p n - a n‖ := norm_add_le _ _
      _ ≤ C + 1 := by rw [norm_sub_rev]; exact add_le_add (ha n) hn.le
  have hlim : Tendsto (fun n => ‖a n - p n‖ * C + (C+1) * ‖b n - q n‖) atTop (𝓝 0) := by
    simpa using (hp.mul_const C).add (hq.const_mul (C+1))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hbound] with n hn
  have he : inner ℝ (a n) (b n) - inner ℝ (p n) (q n) =
      inner ℝ (a n - p n) (b n) + inner ℝ (p n) (b n - q n) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

private theorem inv_sqrt_nat_sq (n : ℕ) : ((Real.sqrt (n : ℝ))⁻¹)^2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Any step meeting the martingale and squared-error conditions has exactly the
ordinary physical covariance. This uses the closed E4 limit and no mixing input. -/
theorem step_mean_covariance {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hz : StepMeanZero m) (hε : StepError m) (ij : Fin 2 × Fin 2) :
    (∫ w, coord ij.1 (m w) * coord ij.2 (m w) ∂root) = squareMatrixEntry ij := by
  let g := fun (k : ℕ) w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w)
  let scale (n : ℕ) := (Real.sqrt (n : ℝ))⁻¹
  let f (k : ℕ) := (hL2.comp_measurePreserving (measurePreserving_centeredFuture k)).toLp (g k)
  let D (n : ℕ) := (physicalDisp_memLp (n : ℝ≥0)).toLp
    (fun w => X (n : ℝ≥0) w - X 0 w)
  let M (n : ℕ) := ∑ k ∈ Finset.range n, f k
  let U (n : ℕ) := scale n • D n
  let W (n : ℕ) := scale n • M n
  have hD (n : ℕ) : D n =ᵐ[root] (fun w => X (n : ℝ≥0) w - X 0 w) := MemLp.coeFn_toLp _
  have hM (n : ℕ) : M n =ᵐ[root] (fun w => ∑ k ∈ Finset.range n, g k w) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h (k : ℕ) : f k =ᵐ[root] g k := MemLp.coeFn_toLp _
    filter_upwards [eventuallyEq_sum (s := Finset.range n) fun k _ => h k] with w hw
    simpa only [Finset.sum_apply] using hw
  have hU (n : ℕ) : ‖U n‖ ≤ 2 := by
    have hu := (T6Final.ginInf_E4Full.2.2.2.1 (n : ℝ≥0)).2.2.2
    have hn : 0 ≤ scale n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show U n = scale n • D n from rfl, norm_smul, mul_pow, Real.norm_of_nonneg hn,
      inv_sqrt_nat_sq n, norm_sq_of_ae (hD n)]
    rw [VarianceT3.planarVar, countedRoot_eq] at hu
    have hle : (∫ w, ‖X (n : ℝ≥0) w - X 0 w‖^2 ∂root) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    cases n with
    | zero => norm_num
    | succ n =>
      have h : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_comm 2, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
      norm_num
  have hE : Tendsto (fun n => ‖U n - W n‖) atTop (𝓝 0) := by
    have hsq (n : ℕ) : ‖U n - W n‖^2 = (n : ℝ)⁻¹ * ∫ w,
      ‖X (n : ℝ≥0) w - X 0 w - ∑ k ∈ Finset.range n, g k w‖^2 ∂root := by
      have he : D n - M n =ᵐ[root] (fun w =>
          X (n : ℝ≥0) w - X 0 w - ∑ k ∈ Finset.range n, g k w) :=
        (Lp.coeFn_sub _ _).trans ((hD n).sub (hM n))
      change ‖scale n • D n - scale n • M n‖^2 = _
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (by dsimp [scale]; positivity),
        inv_sqrt_nat_sq n, norm_sq_of_ae he]
    have h := (Real.continuous_sqrt.tendsto 0).comp hε
    rw [Real.sqrt_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change Real.sqrt ((n : ℝ)⁻¹ * ∫ w,
      ‖X (n : ℝ≥0) w - X 0 w - ∑ k ∈ Finset.range n, g k w‖^2 ∂root) = _
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let a (i : Fin 2) (n : ℕ) := coordinateLp i (U n)
  let b (i : Fin 2) (n : ℕ) := coordinateLp i (W n)
  have hsub (i : Fin 2) : Tendsto (fun n => ‖a i n - b i n‖) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze hE (fun _ => norm_nonneg _) ?_
    intro n
    change ‖coordinateLp i (U n) - coordinateLp i (W n)‖ ≤ _
    rw [← map_sub]
    exact coordinateLp_norm_le _ _
  have hlim := inner_diff_tendsto
    (fun n => (coordinateLp_norm_le ij.1 (U n)).trans (hU n))
    (fun n => (coordinateLp_norm_le ij.2 (U n)).trans (hU n))
    (hsub ij.1) (hsub ij.2)
  have hscaled (i j : Fin 2) (n : ℕ) (f : Lp ℂ 2 root) (v : JointPath → ℂ)
      (hf : f =ᵐ[root] v) :
      inner ℝ (coordinateLp i (scale n • f)) (coordinateLp j (scale n • f)) =
        (n : ℝ)⁻¹ * ∫ w, coord i (v w) * coord j (v w) ∂root := by
    have hh (j : Fin 2) : coordinateLp j f =ᵐ[root] fun w => coord j (v w) :=
      ((coordinate j).coeFn_compLpL f).trans
        (hf.mono fun w hw => by
          change coordinate j (f w) = coord j (v w)
          rw [hw, coordinate_apply])
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_real_of_ae (hh i) (hh j), ← mul_assoc, ← pow_two, inv_sqrt_nat_sq n]
  have ha (n : ℕ) : inner ℝ (a ij.1 n) (a ij.2 n) =
      (n : ℝ)⁻¹ * ∫ w, coord ij.1 (X (n : ℝ≥0) w - X 0 w) *
        coord ij.2 (X (n : ℝ≥0) w - X 0 w) ∂root :=
    hscaled _ _ n _ _ (hD n)
  have hb (n : ℕ) (hn : n ≠ 0) : inner ℝ (b ij.1 n) (b ij.2 n) =
      ∫ w, coord ij.1 (m w) * coord ij.2 (m w) ∂root := by
    have hco (i : Fin 2) (w : JointPath) :
        coord i (∑ k ∈ Finset.range n, g k w) = ∑ k ∈ Finset.range n, coordStep m i k w := by
      simp only [← coordinate_apply, coordStep]
      exact map_sum (coordinate i) _ _
    change inner ℝ (coordinateLp ij.1 (scale n • M n)) (coordinateLp ij.2 (scale n • M n)) = _
    rw [hscaled _ _ n _ _ (hM n)]
    simp_rw [hco]
    rw [martingaleCovariance_sum hm hL2 hz, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]
  have haLim : Tendsto (fun n => inner ℝ (a ij.1 n) (a ij.2 n)) atTop (𝓝 (squareMatrixEntry ij)) := by
    simpa only [ha] using physical_covariance_tendsto ij
  change Tendsto (fun n => inner ℝ (a ij.1 n) (a ij.2 n) -
    inner ℝ (b ij.1 n) (b ij.2 n)) atTop (𝓝 0) at hlim
  have hbLim := haLim.sub hlim
  have hb' : Tendsto (fun n => inner ℝ (b ij.1 n) (b ij.2 n)) atTop (𝓝 (squareMatrixEntry ij)) := by
    simpa using hbLim
  have hc : Tendsto (fun n => inner ℝ (b ij.1 n) (b ij.2 n)) atTop
      (𝓝 (∫ w, coord ij.1 (m w) * coord ij.2 (m w) ∂root)) := by
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_atTop.mpr ⟨1, fun n hn => (hb n (by omega)).symm⟩)
  exact tendsto_nhds_unique hc hb'

/-- The scalar rate of the discrete generator at step size one. -/
def stepRate (r : ℝ) : ℝ := 1 - Real.exp (-r)

private theorem stepRate_pos {r : ℝ} (hr : 0 < r) : 0 < stepRate r :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))

private theorem stepRate_le (r : ℝ) : stepRate r ≤ r := by
  have h := Real.one_sub_le_exp_neg r
  unfold stepRate
  linarith

/-- The discrete resolvent multiplier on the half-inverse spectral measure. -/
def stepRatio (ε r : ℝ) : ℝ := stepRate r / (ε + stepRate r)

private theorem stepRatio_bounds {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    0 ≤ stepRatio ε r ∧ stepRatio ε r ≤ 1 := by
  have ha := stepRate_pos hr
  have hd : 0 < ε + stepRate r := by linarith
  exact ⟨div_nonneg ha.le hd.le, (div_le_one hd).mpr (by linarith)⟩

/-- Scalar spectral weight for the squared regularization error. -/
def regularizedWeight (ε r : ℝ) : ℝ := ε * (stepRatio ε r)^2 / r

theorem regularizedWeight_bound {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    0 ≤ regularizedWeight ε r ∧ regularizedWeight ε r ≤ 1/4 := by
  unfold regularizedWeight stepRatio
  refine ⟨by positivity, ?_⟩
  let a := stepRate r
  have ha : 0 < a := stepRate_pos hr
  have har : a ≤ r := stepRate_le r
  have hd : 0 < ε + a := by linarith
  change ε * (a / (ε + a))^2 / r ≤ 1/4
  rw [div_pow, ← mul_div_assoc, div_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hd) hr)]
  have hk : 4 * ε * a ≤ (ε + a)^2 := by nlinarith [sq_nonneg (ε - a)]
  have h₁ := mul_le_mul_of_nonneg_left har (show 0 ≤ (ε+a)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hk ha.le
  linarith [h₂.trans h₁]

/-- Square root of the spectral weight of the one-step martingale difference. -/
def innovationWeight (ε r : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.exp (-(2*r))) / r) * stepRatio ε r

theorem innovationWeight_bound {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    0 ≤ innovationWeight ε r ∧ innovationWeight ε r ≤ Real.sqrt 2 := by
  unfold innovationWeight
  have h := stepRatio_bounds hε hr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.1, ?_⟩
  calc
    _ ≤ Real.sqrt ((1 - Real.exp (-(2*r))) / r) * 1 :=
      mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hr).mpr (stepRate_le (2*r)))

private theorem ae_rate_pos (e : ℂ) : ∀ᵐ r ∂PalmVarianceCoefficient.sigma e, 0 < r := by
  rw [ae_iff]
  rw [show {a : ℝ | ¬ 0 < a} = Iic 0 by ext a; exact not_lt]
  exact PalmVarianceCoefficient.sigma_nonpositive_null e

private theorem continuousAt_stepRatio_zero {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun ε => stepRatio ε r) 0 := by
  unfold stepRatio
  exact continuousAt_const.div (continuousAt_id.add continuousAt_const)
    (by simpa using (stepRate_pos hr).ne')

private theorem stepRatio_zero {r : ℝ} (hr : 0 < r) : stepRatio 0 r = 1 := by
  simp [stepRatio, (stepRate_pos hr).ne']

/-- The rate integral for ε times the squared resolvent norm tends to zero on
the actual half-inverse spectral measure in every direction. -/
theorem regularizedWeight_tendsto (e : ℂ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r, regularizedWeight (ε n) r ∂PalmVarianceCoefficient.sigma e)
      atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (regularizedWeight (ε n)) := by
    unfold regularizedWeight stepRatio stepRate
    fun_prop
  have hbound (n : ℕ) : ∀ᵐ r ∂PalmVarianceCoefficient.sigma e,
      ‖regularizedWeight (ε n) r‖ ≤ (1/4 : ℝ) := by
    filter_upwards [ae_rate_pos e] with r hr
    obtain ⟨h₁, h₂⟩ := regularizedWeight_bound (hε n) hr
    simpa [Real.norm_of_nonneg h₁] using h₂
  have hpoint : ∀ᵐ r ∂PalmVarianceCoefficient.sigma e,
      Tendsto (fun n => regularizedWeight (ε n) r) atTop (𝓝 ((0 : ℝ → ℝ) r)) := by
    filter_upwards [ae_rate_pos e] with r hr
    have H : Tendsto (fun n => stepRatio (ε n) r) atTop (𝓝 1) := by
      simpa [Function.comp_def, stepRatio_zero hr] using
        (continuousAt_stepRatio_zero hr).tendsto.comp hlim
    simpa [regularizedWeight] using (hlim.mul (H.pow 2)).div_const r
  simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ => (1/4 : ℝ)) (fun n => (hm n).aestronglyMeasurable) (integrable_const _) hbound hpoint

/-- The innovation multipliers converge in weighted squared norm on the actual
half-inverse spectral measure. -/
theorem innovationWeight_tendsto (e : ℂ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r, (innovationWeight (ε n) r -
      innovationWeight 0 r)^2 ∂PalmVarianceCoefficient.sigma e) atTop (𝓝 0) := by
  have hm (n : ℕ) :
      Measurable (fun r => (innovationWeight (ε n) r - innovationWeight 0 r)^2) := by
    unfold innovationWeight stepRatio stepRate
    fun_prop
  have hbound (n : ℕ) : ∀ᵐ r ∂PalmVarianceCoefficient.sigma e,
      ‖(innovationWeight (ε n) r - innovationWeight 0 r)^2‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_rate_pos e] with r hr
    obtain ⟨h₁, h₂⟩ := innovationWeight_bound (hε n) hr
    obtain ⟨h₃, h₄⟩ := innovationWeight_bound (ε := 0) le_rfl hr
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← sq_abs (innovationWeight (ε n) r - innovationWeight 0 r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) _
  have hpoint : ∀ᵐ r ∂PalmVarianceCoefficient.sigma e,
      Tendsto (fun n => (innovationWeight (ε n) r - innovationWeight 0 r)^2)
        atTop (𝓝 ((0 : ℝ → ℝ) r)) := by
    filter_upwards [ae_rate_pos e] with r hr
    have H : Tendsto (fun n => stepRatio (ε n) r) atTop (𝓝 (stepRatio 0 r)) :=
      (continuousAt_stepRatio_zero hr).tendsto.comp hlim
    have H' : Tendsto (fun n => innovationWeight (ε n) r) atTop (𝓝 (innovationWeight 0 r)) :=
      H.const_mul _
    simpa using (H'.sub_const (innovationWeight 0 r)).pow 2
  simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ => (2 : ℝ)) (fun n => (hm n).aestronglyMeasurable) (integrable_const _) hbound hpoint

/-- Environment evaluation pushes the counted path probability to the reduced Palm law. -/
theorem measurePreserving_Y (s : ℝ≥0) : MeasurePreserving (Y s) root palmLaw :=
  ⟨(ContinuousMap.measurable_eval s).snd, RootedEndpoints.ginInf_rootLaw.2.2.1 s⟩

/-- The projected physical environment row agrees with the pinned relative semigroup
on evaluations of every L² observable. -/
theorem rootKernel_eval_semigroup (t : ℝ≥0) (f : RelativeForm.V) :
    (fun η => ∫ w, f (Y t w) ∂rootKernel η) =ᵐ[palmLaw] RelativeForm.semigroup t f := by
  have hk : RelativeDomainProjection.K t = rootKernel.map (Y t) := by
    unfold RelativeDomainProjection.K Ginibre.Dirichlet.DiffusionUniqueness.pt
      RelativeDomainProjection.envKernel
    exact (Kernel.map_comp_right _ RelativeDomainProjection.measurable_envPath
      (show Measurable (ev t) from ContinuousMap.measurable_eval t)).symm
  have hr (η : Conf) : (∫ w, f (Y t w) ∂rootKernel η) =
      Ginibre.Dirichlet.ClosedForm.act (RelativeDomainProjection.K t) f η := by
    unfold Ginibre.Dirichlet.ClosedForm.act
    rw [hk, Kernel.map_apply _ (measurePreserving_Y t).measurable,
      integral_map (measurePreserving_Y t).measurable.aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable]
  have hR : (fun η => ∫ w, f (Y t w) ∂rootKernel η) =ᵐ[palmLaw]
      fun η => Ginibre.Dirichlet.ClosedForm.act (RelativeDomainProjection.K t) f η :=
    Eventually.of_forall hr
  exact hR.trans (EnvironmentRowIdentification.kernelRepresents t f).symm

/-- The physical relative semigroup gives the conditional future environment
observable on the larger completed pair history. -/
theorem environment_conditional (s t : ℝ≥0) (f : RelativeForm.V)
    (A : Set JointPath) (hA : MeasurableSet[pairPast s] A) :
    (∫ w in A, f (Y (s+t) w) ∂rootCompleted) =
      ∫ w in A, (RelativeForm.semigroup t f) (Y s w) ∂rootCompleted := by
  let g := fun w => f (Y t w)
  have hg : Measurable g := (Lp.stronglyMeasurable f).measurable.comp (measurePreserving_Y t).measurable
  have hgi := (measurePreserving_Y t).integrable_comp_of_integrable
    ((Lp.memLp f).integrable (by norm_num))
  calc
    _ = ∫ w in A, (∫ v, g v ∂rootKernel (Y s w)) ∂rootCompleted :=
      (ginInf_jointHistoryL1 s g hg hgi).2 A hA
    _ = _ := by
      have hrow := (measurePreserving_Y s).quasiMeasurePreserving.ae_eq_comp
        (rootKernel_eval_semigroup t f)
      exact integral_congr_ae (ae_restrict_of_ae
        (show _ =ᵐ[rootCompleted] _ from hrow))

private theorem integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ w, (a w - b w)^2 ∂μ) =
      (∫ w, a w^2 ∂μ) + (∫ w, b w^2 ∂μ) - 2 * (∫ w, a w * b w ∂μ) := by
  have h₁ : Integrable (fun w => a w^2) μ := ha.integrable_sq
  have h₂ : Integrable (fun w => b w^2) μ := hb.integrable_sq
  have h₃ := ha.integrable_mul hb
  have hexp (w : Ω) : (a w - b w)^2 = a w^2 + b w^2 - 2 * (a w * b w) := by ring
  simp_rw [hexp]
  exact (integral_sub (h₁.add h₂) (h₃.const_mul 2)).trans
    (by
      change (∫ w, a w^2 + b w^2 ∂μ) - (∫ w, 2 * (a w * b w) ∂μ) = _
      rw [integral_add h₁ h₂, integral_const_mul])

/-- The one-step difference of a potential and its predictor has the usual
stationary reversible variance identity on the physical pair law. -/
theorem innovation_secondMoment (f : RelativeForm.V) :
    (∫ w, (f (Y 1 w) - RelativeForm.semigroup 1 f (Y 0 w))^2 ∂root) =
      ‖f‖^2 - ‖RelativeForm.semigroup 1 f‖^2 := by
  let p := RelativeForm.semigroup 1 f
  let a := fun w => f (Y 1 w)
  let b := fun w => p (Y 0 w)
  have ha : MemLp a 2 root := (Lp.memLp f).comp_measurePreserving (measurePreserving_Y 1)
  have hb : MemLp b 2 root := (Lp.memLp p).comp_measurePreserving (measurePreserving_Y 0)
  have hcross : (∫ w, a w * b w ∂root) = ‖p‖^2 := by
    have h := (EnvironmentRowIdentification.ginInf_twoTimeIdentification.2.2.2
      p f 0 1 zero_le).2
    rw [tsub_zero] at h
    rw [← real_inner_self_eq_norm_sq]
    simpa [a, b, p, mul_comm, Y, RootedSDE.Y] using h
  have ha' : (∫ w, (a w)^2 ∂root) = ‖f‖^2 := by
    have h := norm_sq_of_ae (EventuallyEq.rfl (f := ⇑f) (l := ae palmLaw))
    simp only [Real.norm_eq_abs, sq_abs] at h
    change (∫ w, (f (Y 1 w))^2 ∂root) = _
    rw [← integral_map (measurePreserving_Y 1).measurable.aemeasurable
       ((Lp.stronglyMeasurable f).measurable.pow_const 2).aestronglyMeasurable,
      (measurePreserving_Y 1).map_eq, ← h]
  have hb' : (∫ w, (b w)^2 ∂root) = ‖p‖^2 := by
    have h := norm_sq_of_ae (EventuallyEq.rfl (f := ⇑p) (l := ae palmLaw))
    simp only [Real.norm_eq_abs, sq_abs] at h
    change (∫ w, (p (Y 0 w))^2 ∂root) = _
    rw [← integral_map (measurePreserving_Y 0).measurable.aemeasurable
       ((Lp.stronglyMeasurable p).measurable.pow_const 2).aestronglyMeasurable,
      (measurePreserving_Y 0).map_eq, ← h]
  rw [integral_sq_sub ha hb, ha', hb', hcross]
  ring

private theorem rootedBrownian :
    RootedSDE.BrownianFamily root past (fun (_ : Unit) => RootedSDE.BRoot) := by
  change RootedSDE.BrownianFamily RootLaw.rootLaw past _
  rw [← show RootedSDE.root = RootLaw.rootLaw from countedRoot_eq]
  exact T6Final.ginInf_E3.2.2.2.2.1

/-- The Brownian part of the first physical unit displacement integrates to zero
against every raw initial-past event. -/
theorem driver_unit_setIntegral_zero (i : Fin 2) (A : Set JointPath)
    (hA : MeasurableSet[past (X := TaggedCore.Lab) 0] A) :
    (∫ w in A, coord i (RootedSDE.BRoot 1 w) ∂root) = 0 := by
  let I : Finset Unit := Finset.univ
  let j : I × Fin 2 := (⟨(), Finset.mem_univ _⟩, i)
  let U (w : JointPath) (j : I × Fin 2) :=
    coord j.2 (RootedSDE.BRoot 1 w - RootedSDE.BRoot 0 w)
  have hU : Measurable U := measurable_pi_iff.mpr fun j =>
    (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp
      ((rootedBrownian.1 () 1).1.sub (rootedBrownian.1 () 0).1)
  have hmap : (root.restrict A).map U =
      root A • Ginibre.Dirichlet.CharacteristicBrownian.gaussianProduct (ι := I × Fin 2) 1 := by
    simpa only [tsub_zero] using rootedBrownian.2.2 I 0 1 zero_le A hA
  have hp : (root.restrict A).map (fun w => U w j) =
      root A • gaussianReal 0 1 := by
    have hmeas : Measurable (fun q : I × Fin 2 → ℝ => q j) := measurable_pi_apply _
    change (root.restrict A).map ((fun q => q j) ∘ U) = _
    rw [← Measure.map_map hmeas hU, hmap, Measure.map_smul (root A) hmeas.aemeasurable]
    congr 1
    exact (measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) j).map_eq
  have hz : (fun w => U w j) =ᵐ[root.restrict A] fun w => coord i (RootedSDE.BRoot 1 w) := by
    filter_upwards [ae_restrict_of_ae rootedBrownian.2.1] with w hw
    simp [U, j, (hw ()).1]
  rw [integral_congr_ae hz.symm]
  have hproj : Measurable (fun w => U w j) := (measurable_pi_apply j).comp hU
  calc
    _ = ∫ x : ℝ, x ∂(root.restrict A).map (fun w => U w j) :=
      (integral_map hproj.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
    _ = _ := by rw [hp, integral_smul_measure, integral_id_gaussianReal, smul_zero]

private theorem coord_inner_basis (i : Fin 2) (z : ℂ) :
    coord i z = inner ℝ (PalmVarianceCoefficient.basisDir i) z := by
  fin_cases i <;> simp [coord, PalmVarianceCoefficient.basisDir, Complex.inner]

private theorem driver_unit_integrable (i : Fin 2) :
    MemLp (fun w => coord i (RootedSDE.BRoot 1 w)) 2 root := by
  let e := PalmVarianceCoefficient.basisDir i
  have he : ‖e‖ = 1 := by fin_cases i <;> simp [e, PalmVarianceCoefficient.basisDir]
  have h := (T6Final.ginInf_rootedDriverMoments e he 1).1
  have hm : Measurable (fun w => coord i (RootedSDE.BRoot 1 w)) :=
    (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord i).comp
      (rootedBrownian.1 () 1).1
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply h.congr
  filter_upwards [PhysicalEndpointVariance.ae_driver_eq_physical e 1] with w hw
  rw [coord_inner_basis, hw]
  rfl

private theorem driver_unit_condExp_zero (i : Fin 2) :
    root[(fun w => coord i (RootedSDE.BRoot 1 w)) | past (X := TaggedCore.Lab) 0] =ᵐ[root] 0 := by
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (rawPast_le 0)
    ((driver_unit_integrable i).integrable (by norm_num))
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro A hA _
  rw [driver_unit_setIntegral_zero i A hA]
  simp

/-- The ordinary relative-form predictor for the force part of a unit step. -/
def unitForecast (e : ℂ) : RelativeForm.V :=
  ∫ s in (0 : ℝ)..1, RelativeForm.semigroup s.toNNReal (RelativeForm.forceLp e)

private abbrev unitTime : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private instance : IsFiniteMeasure unitTime where
  measure_univ_lt_top := by simp [unitTime, Real.volume_Ioc]

private theorem forecast_pairing_force (f : RelativeForm.V) (e : ℂ) :
    (∫ w, f (Y 0 w) * RootedReversal.Acoord e 1 w ∂root) =
      inner ℝ f (unitForecast e) := by
  let g : ℝ × JointPath → ℝ := fun p => f (Y 0 p.2) * Force2.bDir e (Y p.1.toNNReal p.2)
  have hmY : Measurable (fun p : ℝ × JointPath => Y p.1.toNNReal p.2) :=
    FullEnvironmentIdentification.measurable_Y.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable g :=
    ((Lp.stronglyMeasurable f).measurable.comp ((measurePreserving_Y 0).measurable.comp
      measurable_snd)).mul ((RootedReversal.measurable_bDir e).comp hmY)
  have h0 : MemLp (fun w => f (Y 0 w)) 2 root :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_Y 0)
  have h1 (r : ℝ) : MemLp (fun w => Force2.bDir e (Y r.toNNReal w)) 2 root :=
    (Force2.bDir_memLp e).comp_measurePreserving (measurePreserving_Y r.toNNReal)
  have hg : Integrable g (unitTime.prod root) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun r => h0.integrable_mul (h1 r), ?_⟩
    let C := ((∫ w, (f (Y 0 w))^2 ∂root) + ∫ η, (Force2.bDir e η)^2 ∂palmLaw) / 2
    apply (integrable_const C).mono'
    · exact (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [] with s
      have he : (∫ w, (Force2.bDir e (Y s.toNNReal w))^2 ∂root) =
          ∫ η, (Force2.bDir e η)^2 ∂palmLaw := by
        rw [← integral_map (measurePreserving_Y _).measurable.aemeasurable
          ((RootedReversal.measurable_bDir e).pow_const 2).aestronglyMeasurable,
          (measurePreserving_Y _).map_eq]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ ≤ ∫ w, ((f (Y 0 w))^2 + (Force2.bDir e (Y s.toNNReal w))^2) / 2 ∂root := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((h0.integrable_sq.add (h1 s).integrable_sq).div_const 2) ?_
          refine Eventually.of_forall fun w => ?_
          dsimp [g]
          rw [abs_mul, ← sq_abs (f (Y 0 w)), ← sq_abs (Force2.bDir e _)]
          nlinarith [sq_nonneg (|f (Y 0 w)| - |Force2.bDir e (Y s.toNNReal w)|)]
        _ = C := by rw [integral_div, integral_add h0.integrable_sq (h1 s).integrable_sq, he]
  have hent (s : ℝ) : (∫ w, g (s,w) ∂root) =
      inner ℝ f (RelativeForm.semigroup s.toNNReal (RelativeForm.forceLp e)) := by
    have h := (EnvironmentRowIdentification.ginInf_twoTimeIdentification.2.2.2
      f (RelativeForm.forceLp e) 0 s.toNNReal zero_le).2
    rw [tsub_zero] at h
    have hb := (measurePreserving_Y s.toNNReal).quasiMeasurePreserving.ae_eq_comp
      ((Force2.bDir_memLp e).coeFn_toLp)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hb] with w hw
    change f (Y 0 w) * Force2.bDir e (Y s.toNNReal w) =
      f (Y 0 w) * RelativeForm.forceLp e (Y s.toNNReal w)
    exact congrArg (fun x => f (Y 0 w) * x) hw.symm
  have hint : Integrable (fun s : ℝ => RelativeForm.semigroup s.toNNReal (RelativeForm.forceLp e))
      unitTime :=
    by
      have hc : Continuous (fun s : ℝ => RelativeForm.semigroup s.toNNReal (RelativeForm.forceLp e)) :=
        (RelativeForm.relativeForm.semigroup_continuous _).comp continuous_real_toNNReal
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ w, ∫ s, g (s,w) ∂unitTime ∂root := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      change f (Y 0 w) * (∫ r in (0 : ℝ)..1, Force2.bDir e (Y r.toNNReal w)) =
        ∫ s, g (s,w) ∂unitTime
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    _ = ∫ s, (∫ w, g (s,w) ∂root) ∂unitTime := (integral_integral_swap hg).symm
    _ = _ := by
      simp_rw [hent]
      rw [unitForecast, intervalIntegral.integral_of_le zero_le_one]
      exact (innerSL ℝ f).integral_comp_comm hint

/-- Pairing the physical relative predictor with any L² function of the initial
environment gives the exact pairing with the first displacement. -/
theorem unitForecast_pairing (f : RelativeForm.V) (i : Fin 2) :
    (∫ w, f (Y 0 w) * coord i (X 1 w - X 0 w) ∂root) =
      inner ℝ f (unitForecast (PalmVarianceCoefficient.basisDir i)) := by
  let e := PalmVarianceCoefficient.basisDir i
  let F := fun w => f (Y 0 w)
  let B := fun w => coord i (RootedSDE.BRoot 1 w)
  let A := RootedReversal.Acoord e 1
  have hf : MemLp F 2 root := (Lp.memLp f).comp_measurePreserving (measurePreserving_Y 0)
  have hb : MemLp B 2 root := driver_unit_integrable i
  have ha : MemLp A 2 root :=
    (memLp_two_iff_integrable_sq (RootedReversal.measurable_Acoord _ _).aestronglyMeasurable).mpr
      (PhysicalEndpointVariance.integrable_forceSecond _ _)
  have hsplit : (fun w => coord i (X 1 w - X 0 w)) =ᵐ[root] fun w => B w + A w := by
    filter_upwards [PhysicalEndpointVariance.ae_driver_eq_physical e 1] with w hw
    unfold PhysicalEndpointVariance.driver at hw
    change inner ℝ e (X 1 w - X 0 w) - A w = inner ℝ e (RootedSDE.BRoot 1 w) at hw
    simpa only [coord_inner_basis, e, B] using sub_eq_iff_eq_add.mp hw
  have hpred : StronglyMeasurable[past (X := TaggedCore.Lab) 0] F :=
    ((Lp.stronglyMeasurable f).measurable.comp
      (history_eval (ev (X := TaggedCore.Lab)) (show (0 : ℝ≥0) ≤ 0 from le_rfl)).snd).stronglyMeasurable
  have hFzero : (∫ w, F w * B w ∂root) = 0 := by
    rw [← integral_condExp (rawPast_le 0)]
    apply integral_eq_zero_of_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hpred (hf.integrable_mul hb)
      (hb.integrable (by norm_num)), driver_unit_condExp_zero i] with w hw hz
    change root[F * B | past (X := TaggedCore.Lab) 0] w = 0
    rw [hw, Pi.mul_apply, show root[B | past (X := TaggedCore.Lab) 0] w = 0 from hz, mul_zero]
  calc
    _ = ∫ w, F w * B w + F w * A w ∂root := by
      apply integral_congr_ae
      filter_upwards [hsplit] with w hw
      rw [hw, mul_add]
    _ = _ := by
      change (∫ w, (F * B + F * A) w ∂root) = _
      rw [integral_add' (hf.integrable_mul hb) (hf.integrable_mul ha)]
      change (∫ w, F w * B w ∂root) + (∫ w, F w * A w ∂root) = _
      rw [hFzero, zero_add]
      exact forecast_pairing_force f e



private def unitDisp (i : Fin 2) (w : JointPath) : ℝ := coord i (X 1 w - X 0 w)

private theorem unitDisp_measurable (i : Fin 2) : Measurable (unitDisp i) :=
  (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord _).comp
    (SegmentLaw.measurable_disp 0 1)

private theorem unitDisp_memLp (i : Fin 2) : MemLp (unitDisp i) 2 root :=
  coord_memLp _ (physicalDisp_memLp 1)

/-- The full unit-displacement row has the pinned integrated-force predictor. -/
theorem unitForecast_row (i : Fin 2) :
    (fun η => ∫ w, coord i (X 1 w - X 0 w) ∂rootKernel η) =ᵐ[palmLaw]
      unitForecast (PalmVarianceCoefficient.basisDir i) := by
  let u := unitForecast (PalmVarianceCoefficient.basisDir i)
  let g := unitDisp i
  let R := fun η => ∫ w, g w ∂rootKernel η
  have hg := unitDisp_measurable i
  have hgi := (unitDisp_memLp i).integrable (by norm_num)
  have hR : Integrable R palmLaw :=
    (Measure.integrable_integral_norm_of_integrable_comp
      (show Integrable g (rootKernel ∘ₘ palmLaw) from hgi)).mono
      (hg.stronglyMeasurable.integral_kernel (κ := rootKernel)).aestronglyMeasurable
      (Eventually.of_forall fun η => (norm_integral_le_integral_norm g).trans (le_abs_self _))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hR.integrableOn)
    (fun _ _ _ => ((Lp.memLp u).integrable (by norm_num)).integrableOn)
  intro C hC _
  let W := Y 0 ⁻¹' C
  have hW : MeasurableSet W := (measurePreserving_Y 0).measurable hC
  have hbind : root.restrict W = rootKernel ∘ₘ (palmLaw.restrict C) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.bind_apply hA rootKernel.aemeasurable]
    exact (RootedCondKernel.ginInf_rootedCondKernel.2.2 C A hC hA).symm
  have hgp : Integrable g (rootKernel ∘ₘ (palmLaw.restrict C)) := by
    rw [← hbind]
    exact hgi.integrableOn
  have hprod := (Measure.integrable_compProd_snd_iff hgp.aestronglyMeasurable).mpr hgp
  let h : Conf → ℝ := C.indicator (fun _ => 1)
  have hhm : Measurable h := measurable_const.indicator hC
  have hhL : MemLp h 2 palmLaw := (memLp_const (1 : ℝ)).indicator hC
  let f := hhL.toLp h
  have hpair := unitForecast_pairing f i
  have hfR := (measurePreserving_Y 0).quasiMeasurePreserving.ae_eq_comp hhL.coeFn_toLp
  have hl : (∫ w, f (Y 0 w) * g w ∂root) = ∫ w in W, g w ∂root := by
    rw [← integral_indicator hW]
    apply integral_congr_ae
    filter_upwards [hfR] with w hw
    change f (Y 0 w) = h (Y 0 w) at hw
    rw [hw]
    by_cases hx : Y 0 w ∈ C <;> simp [W, h, hx]
  have hh : inner ℝ f u = ∫ η in C, u η ∂palmLaw := by
    rw [L2.inner_def, ← integral_indicator hC]
    apply integral_congr_ae
    filter_upwards [hhL.coeFn_toLp] with η hη
    change f η = h η at hη
    rw [Real.inner_apply, hη]
    by_cases hx : η ∈ C <;> simp [h, hx]
  calc
    (∫ η in C, R η ∂palmLaw) = ∫ p : Conf × JointPath, g p.2
        ∂(palmLaw.restrict C ⊗ₘ rootKernel) := (Measure.integral_compProd hprod).symm
    _ = ∫ w in W, g w ∂root := by
      rw [hbind, ← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    _ = _ := hl.symm.trans (hpair.trans hh)

/-- The first physical unit displacement, shifted to any later history, has the
same semigroup predictor on the larger completed pair history. -/
theorem unitDisp_conditional (i : Fin 2) (s : ℝ≥0) (A : Set JointPath)
    (hA : MeasurableSet[pairPast s] A) :
    (∫ w in A, coord i (X (s+1) w - X s w) ∂rootCompleted) =
      ∫ w in A, unitForecast (PalmVarianceCoefficient.basisDir i) (Y s w) ∂rootCompleted := by
  let g := unitDisp i
  have hg : Measurable g := unitDisp_measurable i
  have hgi : Integrable g root := (unitDisp_memLp i).integrable (by norm_num)
  have hdisp (w : JointPath) : g (SegmentLaw.centeredFuture s w) =
      coord i (X (s+1) w - X s w) := by
    simp [g, unitDisp, X, RootedSDE.X, SegmentLaw.centeredFuture, JointCovariance.rootPath,
      JointCovariance.displacementPath, Ginibre.Dirichlet.DiffusionReversal.shift]
  simp_rw [← hdisp]
  rw [(ginInf_jointHistoryL1 s g hg hgi).2 A hA]
  have hr := (measurePreserving_Y s).quasiMeasurePreserving.ae_eq_comp (unitForecast_row i)
  exact integral_congr_ae (ae_restrict_of_ae (show _ =ᵐ[rootCompleted] _ from hr))


section Operator

open Ginibre.Dirichlet.BoundedResolventSpectrum
  (UnitInterval formCfc heatFunction heatFunction_bounds heatFunction_posCoord
    semigroup_eq_cfc formCfc_add formCfc_sub formCfc_mul formCfc_smul formCfc_one
    norm_formCfc_le norm_sq_formCfc decay measurable_decay spectralMeasure scalarMeasure
    scalarMeasure_zero)

private abbrev relForm := RelativeForm.relativeForm
private abbrev SpectralTest := C(UnitInterval, ℝ)

private theorem heat_continuousOn : ContinuousOn
    (fun t : ℝ => heatFunction t.toNNReal) (Ioi 0) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let S : Set (ℝ × UnitInterval) := (Ioi 0) ×ˢ univ
  have hd : ContinuousOn (fun p : ℝ × UnitInterval => (p.2 : ℝ) / p.1) S :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.div continuous_fst.continuousOn
      (fun p hp => (show 0 < p.1 from hp.1).ne')
  have h := (Real.continuous_exp.comp continuous_fst).continuousOn.mul
    ((expNegInvGlue.contDiff (n := ⊤)).continuous.comp_continuousOn hd)
  apply h.congr
  intro p hp
  have ht : 0 < p.1 := hp.1
  have ht₀ : p.1.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  simp [Function.uncurry, heatFunction, ht₀, Real.coe_toNNReal _ ht.le]

private theorem heat_integrable :
    Integrable (fun t : ℝ => heatFunction t.toNNReal) unitTime := by
  refine Integrable.of_bound (heat_continuousOn.mono (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
    |>.aestronglyMeasurable measurableSet_Ioc) 1 (Eventually.of_forall fun t => ?_)
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun r => ?_
  obtain ⟨h₁, h₂⟩ := heatFunction_bounds t.toNNReal r
  simpa [Real.norm_of_nonneg h₁] using h₂

private def unitHeat : SpectralTest :=
  ∫ t, heatFunction t.toNNReal ∂unitTime

private def cfcAt (x : RelativeForm.V) : SpectralTest →L[ℝ] RelativeForm.V :=
  LinearMap.mkContinuous {
    toFun f := formCfc relForm f x
    map_add' f g := by rw [formCfc_add]; rfl
    map_smul' c f := by rw [formCfc_smul]; rfl
  } ‖x‖ (fun f => by
    change ‖formCfc relForm f x‖ ≤ _
    rw [mul_comm]
    exact norm_formCfc_le _ _ _ (norm_nonneg f) (ContinuousMap.norm_coe_le_norm f))

/-- The time-averaged physical predictor is the compact spectral integral of the pinned semigroup. -/
private theorem unitForecast_eq_cfc (e : ℂ) :
    unitForecast e = formCfc relForm unitHeat (RelativeForm.forceLp e) := by
  rw [unitForecast, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [semigroup_eq_cfc]
  exact (cfcAt (RelativeForm.forceLp e)).integral_comp_comm heat_integrable

private def regularizingDenom (ε : ℝ) : SpectralTest :=
  (ContinuousMap.const UnitInterval (1+ε)) - heatFunction 1

private theorem regularizingDenom_pos {ε : ℝ} (hε : 0 < ε) (r : UnitInterval) :
    0 < regularizingDenom ε r := by
  change 0 < 1+ε-heatFunction 1 r
  linarith [(heatFunction_bounds 1 r).2]

private def potentialFunction {ε : ℝ} (hε : 0 < ε) : SpectralTest :=
  ⟨fun r => unitHeat r / regularizingDenom ε r, unitHeat.continuous.div (regularizingDenom ε).continuous
    (fun r => (regularizingDenom_pos hε r).ne')⟩

/-- Regularized unit-step potential on the literal dD2a value space. -/
def regularizedPotential (e : ℂ) (ε : ℝ) (hε : 0 < ε) : RelativeForm.V :=
  formCfc relForm (potentialFunction hε) (RelativeForm.forceLp e)

/-- The regularized Poisson equation for the pinned discrete predictor. -/
theorem regularizedPotential_eq (e : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (1+ε) • regularizedPotential e ε hε - RelativeForm.semigroup 1 (regularizedPotential e ε hε) =
      unitForecast e := by
  have hmul : regularizingDenom ε * potentialFunction hε = unitHeat := by
    ext r
    change regularizingDenom ε r * (unitHeat r / regularizingDenom ε r) = unitHeat r
    field_simp [(regularizingDenom_pos hε r).ne']
  have hden : formCfc relForm (regularizingDenom ε) =
      (1+ε) • (1 : RelativeForm.V →L[ℝ] RelativeForm.V) - RelativeForm.semigroup 1 := by
    unfold regularizingDenom
    rw [show ContinuousMap.const UnitInterval (1+ε) = (1+ε) • (1 : SpectralTest) by ext x; simp,
      formCfc_sub, formCfc_smul, formCfc_one, ← semigroup_eq_cfc]
  rw [unitForecast_eq_cfc, ← hmul, formCfc_mul, hden]
  rfl

private theorem unitHeat_apply {r : UnitInterval} (hr : 0 < (r : ℝ)) (hd : 0 < decay r) :
    unitHeat r = stepRate (decay r) / decay r := by
  change (ContinuousMap.evalCLM ℝ r) (∫ t, heatFunction t.toNNReal ∂unitTime) = _
  rw [← (ContinuousMap.evalCLM ℝ r).integral_comp_comm heat_integrable]
  change (∫ t, heatFunction t.toNNReal r ∂unitTime) = _
  have he : (fun t : ℝ => heatFunction t.toNNReal r) =ᵐ[unitTime]
      fun t => Real.exp (-(t * decay r)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [heatFunction_posCoord _ _ hr, Real.coe_toNNReal _ ht.1.le, neg_mul]
  rw [integral_congr_ae he]
  change (∫ t in Ioc (0 : ℝ) 1, Real.exp (-(t * decay r))) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let f := fun t => Real.exp (-(t * decay r)) / -(decay r)
  have hdif (t : ℝ) : HasDerivAt f (Real.exp (-(t * decay r))) t := by
    have h := ((hasDerivAt_id t).mul_const (decay r)).neg.exp.div_const (-(decay r))
    have h' : Real.exp (-(t * decay r)) * -(1 * decay r) / -(decay r) =
        Real.exp (-(t * decay r)) := by
      rw [one_mul, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hd.ne')]
    rw [← h']
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdif t)
    ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
  dsimp [f, stepRate]
  simp only [one_mul, zero_mul, neg_zero, Real.exp_zero]
  field_simp
  ring

private theorem potentialFunction_apply {ε : ℝ} (hε : 0 < ε) {r : UnitInterval}
    (hr : 0 < (r : ℝ)) (hd : 0 < decay r) :
    potentialFunction hε r = stepRatio ε (decay r) / decay r := by
  change unitHeat r / (1+ε-heatFunction 1 r) = _
  rw [unitHeat_apply hr hd, heatFunction_posCoord _ _ hr, NNReal.coe_one, neg_one_mul]
  unfold stepRatio stepRate
  have he : 1+ε-Real.exp (-decay r) = ε+(1-Real.exp (-decay r)) := by ring
  rw [he, div_div, div_div, mul_comm (decay r)]


private theorem forceSpectralIntegral (e : ℂ) (g : SpectralTest) {G : ℝ → ℝ}
    (hg : Measurable G)
    (he : ∀ r : UnitInterval, 0 < (r : ℝ) → 0 < decay r → g r = G (decay r)) :
    (∫ r, g r ∂scalarMeasure relForm (RelativeForm.forceLp e)) =
      ∫ r, r * G r ∂PalmVarianceCoefficient.sigma e := by
  rw [← PalmVarianceCoefficient.integral_forceSigma]
  unfold PalmVarianceCoefficient.forceSigma spectralMeasure
  rw [integral_map measurable_decay.aemeasurable hg.aestronglyMeasurable]
  have h₁ : ∀ᵐ (r : UnitInterval) ∂(scalarMeasure relForm (RelativeForm.forceLp e)), 0 < (r : ℝ) := by
    rw [ae_iff]
    rw [show {r : UnitInterval | ¬ 0 < (r : ℝ)} = {r : UnitInterval | (r : ℝ) = 0} by
      ext r
      exact not_lt.trans ⟨fun h => le_antisymm h r.2.1, fun h => h.le⟩]
    exact scalarMeasure_zero relForm (RelativeForm.forceLp e)
  have h₂ : ∀ᵐ (r : UnitInterval) ∂(scalarMeasure relForm (RelativeForm.forceLp e)), 0 < decay r := by
    have ha : ∀ᵐ (r : ℝ) ∂(PalmVarianceCoefficient.forceSigma e), 0 < r := by
      rw [ae_iff]
      rw [show {r : ℝ | ¬ 0 < r} = Iic 0 by ext r; exact not_lt]
      exact PalmVarianceCoefficient.forceSigma_nonpositive_null e
    exact ae_of_ae_map measurable_decay.aemeasurable ha
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with r hr hrd
  exact he r hr hrd

/-- The scaled squared potential norm uses the half-inverse spectral measure
and its near-zero control, on the actual closed relative form. -/
theorem regularizedPotential_scaled_sq (e : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ε * ‖regularizedPotential e ε hε‖^2 =
      ∫ r, regularizedWeight ε r ∂PalmVarianceCoefficient.sigma e := by
  rw [regularizedPotential, norm_sq_formCfc, ← integral_const_mul]
  let g : SpectralTest := ε • (potentialFunction hε)^2
  let G := fun r => ε * (stepRatio ε r / r)^2
  have hm : Measurable G := by unfold G stepRatio stepRate; fun_prop
  have he (r : UnitInterval) (hr : 0 < (r : ℝ)) (hd : 0 < decay r) :
      g r = G (decay r) := by
    change ε * (potentialFunction hε r)^2 = _
    rw [potentialFunction_apply hε hr hd]
  change (∫ r, g r ∂scalarMeasure relForm (RelativeForm.forceLp e)) = _
  rw [forceSpectralIntegral e g hm he]
  apply integral_congr_ae
  filter_upwards [ae_rate_pos e] with r hr
  change r * (ε * (stepRatio ε r / r)^2) = ε * (stepRatio ε r)^2 / r
  field_simp

theorem regularizedPotential_scaled_tendsto (e : ℂ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ε n * ‖regularizedPotential e (ε n) (hε n)‖^2) atTop (𝓝 0) := by
  simpa only [regularizedPotential_scaled_sq] using
    regularizedWeight_tendsto e (fun n => (hε n).le) hlim

/-- The variance of the difference between two regularized potential innovations
is the squared spectral distance between their innovation multipliers. -/
theorem regularizedPotential_energy_dist (e : ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let u := regularizedPotential e ε hε - regularizedPotential e δ hδ
    ‖u‖^2 - ‖RelativeForm.semigroup 1 u‖^2 =
      ∫ r, (innovationWeight ε r - innovationWeight δ r)^2 ∂PalmVarianceCoefficient.sigma e := by
  intro u
  let p := potentialFunction hε - potentialFunction hδ
  have hu : u = formCfc relForm p (RelativeForm.forceLp e) := by
    rw [show p = potentialFunction hε - potentialFunction hδ from rfl, formCfc_sub]
    rfl
  have hp : RelativeForm.semigroup 1 u = formCfc relForm ((heatFunction 1) * p)
      (RelativeForm.forceLp e) := by
    change relForm.semigroup 1 u = _
    rw [hu, formCfc_mul, semigroup_eq_cfc]
    rfl
  rw [hp, hu, norm_sq_formCfc, norm_sq_formCfc]
  have hi (f : SpectralTest) :
      Integrable (fun r => (f r)^2) (scalarMeasure relForm (RelativeForm.forceLp e)) := by
    have hm : AEStronglyMeasurable (fun r => (f r)^2)
        (scalarMeasure relForm (RelativeForm.forceLp e)) := (f.continuous.pow 2).aestronglyMeasurable
    refine Integrable.of_bound hm (‖f‖^2) (Eventually.of_forall fun r => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f r) _
  rw [← integral_sub (hi p) (hi (heatFunction 1 * p))]
  let g : SpectralTest := p^2 - (heatFunction 1 * p)^2
  let G := fun r : ℝ => (1 - Real.exp (-(2*r))) *
    (stepRatio ε r / r - stepRatio δ r / r)^2
  have hm : Measurable G := by unfold G stepRatio stepRate; fun_prop
  have he (r : UnitInterval) (hr : 0 < (r : ℝ)) (hd : 0 < decay r) :
      g r = G (decay r) := by
    have hsq : (Real.exp (-decay r))^2 = Real.exp (-(2*decay r)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    change (potentialFunction hε r - potentialFunction hδ r)^2 -
      (heatFunction 1 r * (potentialFunction hε r - potentialFunction hδ r))^2 = _
    rw [potentialFunction_apply hε hr hd, potentialFunction_apply hδ hr hd,
      heatFunction_posCoord _ _ hr, NNReal.coe_one, neg_one_mul, mul_pow, hsq]
    dsimp only [G]
    ring
  change (∫ r, g r ∂scalarMeasure relForm (RelativeForm.forceLp e)) = _
  rw [forceSpectralIntegral e g hm he]
  apply integral_congr_ae
  filter_upwards [ae_rate_pos e] with r hr
  have hn : 0 ≤ (1 - Real.exp (-(2*r))) / r := by
    apply div_nonneg _ hr.le
    exact (stepRate_pos (show 0 < 2*r by positivity)).le
  dsimp [G, innovationWeight]
  rw [← mul_sub, mul_pow, Real.sq_sqrt hn]
  field_simp

end Operator


section Innovation

private abbrev RealPathL2 := Lp ℝ 2 root

private def evalLp (t : ℝ≥0) : RelativeForm.V →ₗᵢ[ℝ] RealPathL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (Y t) (measurePreserving_Y t)

private theorem evalLp_ae (t : ℝ≥0) (f : RelativeForm.V) :
    evalLp t f =ᵐ[root] fun w => f (Y t w) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_Y t)

/-- The L² difference between a unit-step environmental observation and its predictor. -/
def innovationLp : RelativeForm.V →L[ℝ] Lp ℝ 2 root :=
  (evalLp 1).toContinuousLinearMap -
    (evalLp 0).toContinuousLinearMap.comp (RelativeForm.semigroup 1)

theorem innovationLp_ae (f : RelativeForm.V) :
    innovationLp f =ᵐ[root] fun w => f (Y 1 w) - RelativeForm.semigroup 1 f (Y 0 w) := by
  change (evalLp 1 f - evalLp 0 (RelativeForm.semigroup 1 f)) =ᵐ[root] _
  exact (Lp.coeFn_sub _ _).trans ((evalLp_ae 1 f).sub (evalLp_ae 0 _))

theorem innovationLp_norm_sq (f : RelativeForm.V) :
    ‖innovationLp f‖^2 = ‖f‖^2 - ‖RelativeForm.semigroup 1 f‖^2 := by
  rw [norm_sq_of_ae (innovationLp_ae f)]
  simpa only [Real.norm_eq_abs, sq_abs] using innovation_secondMoment f

private theorem innovationWeight_dist_bound (e : ℂ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (∫ r, (innovationWeight ε r - innovationWeight δ r)^2 ∂PalmVarianceCoefficient.sigma e) ≤
      2 * ((∫ r, (innovationWeight ε r - innovationWeight 0 r)^2 ∂PalmVarianceCoefficient.sigma e) +
        (∫ r, (innovationWeight δ r - innovationWeight 0 r)^2 ∂PalmVarianceCoefficient.sigma e)) := by
  have hi {a : ℝ} (ha : 0 ≤ a) :
      Integrable (fun r => (innovationWeight a r - innovationWeight 0 r)^2)
        (PalmVarianceCoefficient.sigma e) := by
    have hm : Measurable (fun r => (innovationWeight a r - innovationWeight 0 r)^2) := by
      unfold innovationWeight stepRatio stepRate
      fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable 2
    filter_upwards [ae_rate_pos e] with r hr
    have h₁ := innovationWeight_bound ha hr
    have h₂ := innovationWeight_bound (ε := 0) le_rfl hr
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← sq_abs (innovationWeight a r - innovationWeight 0 r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h₁.1, h₂.2],
      by linarith [h₂.1, h₁.2]⟩) _
  have hint : Integrable (fun r => 2 * ((innovationWeight ε r - innovationWeight 0 r)^2 +
      (innovationWeight δ r - innovationWeight 0 r)^2)) (PalmVarianceCoefficient.sigma e) :=
    ((hi hε).add (hi hδ)).const_mul 2
  calc
    _ ≤ ∫ r, 2 * ((innovationWeight ε r - innovationWeight 0 r)^2 +
        (innovationWeight δ r - innovationWeight 0 r)^2) ∂PalmVarianceCoefficient.sigma e := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hint
      exact Eventually.of_forall fun r => by
        nlinarith [sq_nonneg (innovationWeight ε r + innovationWeight δ r - 2*innovationWeight 0 r)]
    _ = _ := by rw [integral_const_mul, integral_add (hi hε) (hi hδ)]

/-- The actual one-step L² innovations of the regularized potentials form a
Cauchy sequence for every positive regularization schedule tending to zero. -/
theorem cauchy_regularizedInnovation (e : ℂ) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    CauchySeq (fun n => innovationLp (regularizedPotential e (ε n) (hε n))) := by
  let G := fun n => ∫ r, (innovationWeight (ε n) r - innovationWeight 0 r)^2
    ∂PalmVarianceCoefficient.sigma e
  have hG : Tendsto G atTop (𝓝 0) :=
    innovationWeight_tendsto e (fun n => (hε n).le) hlim
  apply Metric.cauchySeq_iff.mpr
  intro a ha
  have ha' : (0 : ℝ) < a^2 / 4 := by positivity
  have he : ∀ᶠ n in atTop, G n < a^2 / 4 := hG.eventually_lt_const ha'
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) ha.le, ← map_sub, innovationLp_norm_sq,
    regularizedPotential_energy_dist e (hε n) (hε m)]
  have h := innovationWeight_dist_bound e (hε n).le (hε m).le
  exact h.trans_lt (by linarith [hN n hn, hN m hm])

end Innovation


section PathStep

private theorem raw_eval {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[past (X := TaggedCore.Lab) t] (ev (X := TaggedCore.Lab) s) :=
  Measurable.of_comap_le (le_iSup (fun r : Iic t =>
    MeasurableSpace.comap (ev (X := TaggedCore.Lab) r.val) inferInstance) ⟨s, hst⟩)

private theorem integrable_completed {E : Type*} [NormedAddCommGroup E]
    {f : JointPath → E} (hf : Integrable f root) : Integrable f rootCompleted := by
  apply integrable_of_integrable_trim le_eventuallyMeasurableSpace
  exact rootCompleted_trim.symm ▸ hf

private def unitDispLp (i : Fin 2) : RealPathL2 := (unitDisp_memLp i).toLp (unitDisp i)

/-- The regularized real martingale step as an L² class. -/
def stepLp (i : Fin 2) (ε : ℝ) (hε : 0 < ε) : Lp ℝ 2 root :=
  unitDispLp i - evalLp 0 (unitForecast (PalmVarianceCoefficient.basisDir i)) +
    innovationLp (regularizedPotential (PalmVarianceCoefficient.basisDir i) ε hε)

/-- Raw unit-history formula for the regularized step. -/
def regularizedStep (i : Fin 2) (ε : ℝ) (hε : 0 < ε) (w : JointPath) : ℝ :=
  let u := regularizedPotential (PalmVarianceCoefficient.basisDir i) ε hε
  unitDisp i w + u (Y 1 w) - (1+ε) * u (Y 0 w)

theorem regularizedStep_measurable (i : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    Measurable[past (X := TaggedCore.Lab) 1] (regularizedStep i ε hε) := by
  let u := regularizedPotential (PalmVarianceCoefficient.basisDir i) ε hε
  have h0 := raw_eval (show (0 : ℝ≥0) ≤ 1 from zero_le)
  have h1 := raw_eval (show (1 : ℝ≥0) ≤ 1 from le_rfl)
  have hd := (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord i).comp (h1.fst.sub h0.fst)
  have hu := (Lp.stronglyMeasurable u).measurable
  exact (hd.add (hu.comp h1.snd)).sub ((hu.comp h0.snd).const_mul (1+ε))

theorem stepLp_ae (i : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    stepLp i ε hε =ᵐ[root] regularizedStep i ε hε := by
  let e := PalmVarianceCoefficient.basisDir i
  let u := regularizedPotential e ε hε
  let p := RelativeForm.semigroup 1 u
  let f := unitForecast e
  have fplus : f + p = (1+ε) • u := by
    have he := regularizedPotential_eq e hε
    exact (eq_sub_iff_add_eq.mp he.symm)
  have he₀ : ∀ᵐ η ∂palmLaw, f η + p η = (1+ε) * u η := by
    filter_upwards [Lp.coeFn_add f p, Lp.coeFn_smul (1+ε) u] with η h₁ h₂
    rw [← Pi.add_apply, ← h₁, fplus, h₂, Pi.smul_apply, smul_eq_mul]
  change unitDispLp i - evalLp 0 f + innovationLp u =ᵐ[root] _
  have h := (Lp.coeFn_add (unitDispLp i - evalLp 0 f) (innovationLp u)).trans
    (((Lp.coeFn_sub _ _).trans ((unitDisp_memLp i).coeFn_toLp.sub (evalLp_ae 0 f))).add
      (innovationLp_ae u))
  refine h.trans ?_
  filter_upwards [(measurePreserving_Y 0).quasiMeasurePreserving.ae he₀] with w hw
  change unitDisp i w - f (Y 0 w) + (u (Y 1 w) - p (Y 0 w)) =
    unitDisp i w + u (Y 1 w) - (1+ε) * u (Y 0 w)
  linarith only [hw]

theorem regularizedStep_memLp (i : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    MemLp (regularizedStep i ε hε) 2 root :=
  MemLp.ae_eq (stepLp_ae i ε hε) (Lp.memLp (stepLp i ε hε))

private theorem unitDisp_shift (i : Fin 2) (s : ℝ≥0) (w : JointPath) :
    unitDisp i (SegmentLaw.centeredFuture s w) = coord i (X (s+1) w - X s w) := by
  simp [unitDisp, X, RootedSDE.X, SegmentLaw.centeredFuture, JointCovariance.rootPath,
    JointCovariance.displacementPath, Ginibre.Dirichlet.DiffusionReversal.shift]

private theorem setIntegral_add_sub {a b c : JointPath → ℝ}
    {A : Set JointPath} (ha : IntegrableOn a A rootCompleted)
    (hb : IntegrableOn b A rootCompleted) (hc : IntegrableOn c A rootCompleted) :
    (∫ w in A, a w + b w - c w ∂rootCompleted) =
      (∫ w in A, a w ∂rootCompleted) + (∫ w in A, b w ∂rootCompleted) -
        (∫ w in A, c w ∂rootCompleted) :=
  (integral_sub (ha.add hb) hc).trans
    (congrArg (fun d : ℝ => d - ∫ w in A, c w ∂rootCompleted) (integral_add ha hb))

private theorem environment_completed_integrable (f : RelativeForm.V) (r : ℝ≥0) :
    Integrable (fun w => f (Y r w)) rootCompleted :=
  integrable_completed ((Lp.memLp f).comp_measurePreserving (measurePreserving_Y r)
    |>.integrable (by norm_num))

private theorem unitDisp_completed_integrable (i : Fin 2) (s : ℝ≥0) :
    Integrable (fun w => coord i (X (s+1) w - X s w)) rootCompleted := by
  simp_rw [← unitDisp_shift i s]
  exact integrable_completed
    (((unitDisp_memLp i).comp_measurePreserving (measurePreserving_centeredFuture s))
      |>.integrable (by norm_num))

private theorem regularizedPrediction_pair (i : Fin 2) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ≥0) (A : Set JointPath) :
    let u := regularizedPotential (PalmVarianceCoefficient.basisDir i) ε hε
    (∫ w in A, unitForecast (PalmVarianceCoefficient.basisDir i) (Y s w) ∂rootCompleted) +
      (∫ w in A, (RelativeForm.semigroup 1 u) (Y s w) ∂rootCompleted) =
      ∫ w in A, (1+ε) * u (Y s w) ∂rootCompleted := by
  let e := PalmVarianceCoefficient.basisDir i
  intro u
  let f := unitForecast e
  let p := RelativeForm.semigroup 1 u
  have hp : f + p = (1+ε) • u := eq_sub_iff_add_eq.mp (regularizedPotential_eq e hε).symm
  have he : ∀ᵐ η ∂palmLaw, f η + p η = (1+ε) * u η := by
    filter_upwards [Lp.coeFn_add f p, Lp.coeFn_smul (1+ε) u] with η h₁ h₂
    rw [← Pi.add_apply, ← h₁, hp, h₂, Pi.smul_apply, smul_eq_mul]
  have hraw := (measurePreserving_Y s).quasiMeasurePreserving.ae he
  have hcomp : (fun w => f (Y s w) + p (Y s w)) =ᵐ[rootCompleted]
      fun w => (1+ε) * u (Y s w) := by
    apply ae_eq_of_ae_eq_trim (hm := le_eventuallyMeasurableSpace)
    rw [rootCompleted_trim]
    exact hraw
  exact (integral_add (environment_completed_integrable f s).integrableOn
      (environment_completed_integrable p s).integrableOn).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hcomp))

private theorem regularizedPrediction (i : Fin 2) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ≥0) (A : Set JointPath) (hA : MeasurableSet[pairPast s] A) :
    let u := regularizedPotential (PalmVarianceCoefficient.basisDir i) ε hε
    (∫ w in A, coord i (X (s+1) w - X s w) + u (Y (s+1) w) -
      (1+ε) * u (Y s w) ∂rootCompleted) = 0 := by
  intro u
  calc
    _ = _ := setIntegral_add_sub (unitDisp_completed_integrable i s).integrableOn
      (environment_completed_integrable u (s+1)).integrableOn
      ((environment_completed_integrable u s).const_mul (1+ε)).integrableOn
    _ = _ := by
      rw [unitDisp_conditional _ _ _ hA, environment_conditional s 1 u A hA]
      exact sub_eq_zero.mpr (regularizedPrediction_pair i ε hε s A)


theorem regularizedStep_mean_zero (i : Fin 2) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ≥0) (A : Set JointPath) (hA : MeasurableSet[pairPast s] A) :
    (∫ w in A, regularizedStep i ε hε (SegmentLaw.centeredFuture s w) ∂rootCompleted) = 0 := by
  have hy (r : ℝ≥0) (w : JointPath) : Y r (SegmentLaw.centeredFuture s w) = Y (s+r) w := rfl
  unfold regularizedStep
  simp only [unitDisp_shift, hy, add_zero]
  exact regularizedPrediction i ε hε s A hA

end PathStep

section StepLimit

/-- Join the two regularized real coordinates into one raw planar step. -/
def planarStep (ε : ℝ) (hε : 0 < ε) (w : JointPath) : ℂ :=
  (regularizedStep 0 ε hε w : ℂ) + Complex.I * (regularizedStep 1 ε hε w : ℂ)

private abbrev planarRe : RealPathL2 →L[ℝ] Lp ℂ 2 root :=
  Complex.ofRealCLM.compLpL 2 root

private abbrev planarIm : RealPathL2 →L[ℝ] Lp ℂ 2 root :=
  (Complex.I • Complex.ofRealCLM).compLpL 2 root

/-- L² class of the planar step, with the same root law and clock as the contract. -/
def planarStepLp (ε : ℝ) (hε : 0 < ε) : Lp ℂ 2 root :=
  planarRe (stepLp 0 ε hε) + planarIm (stepLp 1 ε hε)

theorem planarStep_measurable (ε : ℝ) (hε : 0 < ε) :
    Measurable[past (X := TaggedCore.Lab) 1] (planarStep ε hε) :=
  ((regularizedStep_measurable 0 ε hε).complex_ofReal).add
    (measurable_const.mul ((regularizedStep_measurable 1 ε hε).complex_ofReal))

theorem planarStepLp_ae (ε : ℝ) (hε : 0 < ε) :
    planarStepLp ε hε =ᵐ[root] planarStep ε hε := by
  refine (Lp.coeFn_add _ _).trans ?_
  have h₁ := Complex.ofRealCLM.coeFn_compLpL (stepLp 0 ε hε)
  have h₂ := (Complex.I • Complex.ofRealCLM).coeFn_compLpL (stepLp 1 ε hε)
  filter_upwards [h₁, h₂, stepLp_ae 0 ε hε, stepLp_ae 1 ε hε] with w h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, planarStep, smul_eq_mul]

private theorem completed_setIntegral_clm (L : ℝ →L[ℝ] ℂ) {A : Set JointPath}
    {f : JointPath → ℝ} (hf : IntegrableOn f A rootCompleted) :
    (∫ w in A, L (f w) ∂rootCompleted) = L (∫ w in A, f w ∂rootCompleted) := by
  exact @ContinuousLinearMap.integral_comp_comm JointPath ℝ ℂ (ambient root)
    (rootCompleted.restrict A) ℝ _ _ _ _ _ _ _ _ _ L f hf

theorem planarStep_mean_zero (ε : ℝ) (hε : 0 < ε) : StepMeanZero (planarStep ε hε) := by
  intro k A hA
  let sh := SegmentLaw.centeredFuture (k : ℝ≥0)
  have hI (i : Fin 2) : Integrable (fun w => regularizedStep i ε hε (sh w)) rootCompleted :=
    integrable_completed (((regularizedStep_memLp i ε hε).comp_measurePreserving
      (measurePreserving_centeredFuture k)).integrable (by norm_num))
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  change (∫ w in A, Complex.ofRealCLM (regularizedStep 0 ε hε (sh w)) +
    L (regularizedStep 1 ε hε (sh w)) ∂rootCompleted) = 0
  rw [integral_add (Complex.ofRealCLM.integrable_comp (hI 0).integrableOn)
      (L.integrable_comp (hI 1).integrableOn)]
  have h₁ := completed_setIntegral_clm (A := A) Complex.ofRealCLM (hI 0).integrableOn
  have h₂ := completed_setIntegral_clm (A := A) L (hI 1).integrableOn
  rw [h₁, h₂, regularizedStep_mean_zero 0 ε hε _ _ hA,
    regularizedStep_mean_zero 1 ε hε _ _ hA, map_zero, map_zero, zero_add]

private def shiftLp (s : ℝ≥0) : Lp ℂ 2 root →ₗᵢ[ℝ] Lp ℂ 2 root :=
  Lp.compMeasurePreservingₗᵢ ℝ (SegmentLaw.centeredFuture s) (measurePreserving_centeredFuture s)

private theorem shiftLp_ae {f : Lp ℂ 2 root} {g : JointPath → ℂ}
    (s : ℝ≥0) (h : f =ᵐ[root] g) :
    shiftLp s f =ᵐ[root] fun w => g (SegmentLaw.centeredFuture s w) :=
  (Lp.coeFn_compMeasurePreserving f (measurePreserving_centeredFuture s)).trans
    ((measurePreserving_centeredFuture s).quasiMeasurePreserving.ae h)

/-- The L² limit has a raw unit-history version and is centered on every
completed, shifted past. The result holds for any positive vanishing schedule. -/
theorem exists_planarStep_limit {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ (v : Lp ℂ 2 root) (m : JointPath → ℂ),
      Tendsto (fun n => planarStepLp (ε n) (hε n)) atTop (𝓝 v) ∧
      Measurable[past (X := TaggedCore.Lab) 1] m ∧ MemLp m 2 root ∧
      v =ᵐ[root] m ∧ StepMeanZero m := by
  have hr (i : Fin 2) : CauchySeq (fun n => stepLp i (ε n) (hε n)) := by
    unfold stepLp
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchy_regularizedInnovation
      (PalmVarianceCoefficient.basisDir i) hε hlim)
    exact (tendsto_const_nhds.add hg).cauchySeq
  obtain ⟨r, hr'⟩ := cauchySeq_tendsto_of_complete (hr 0)
  obtain ⟨j, hj'⟩ := cauchySeq_tendsto_of_complete (hr 1)
  let v := planarRe r + planarIm j
  have hv : Tendsto (fun n => planarStepLp (ε n) (hε n)) atTop (𝓝 v) :=
    ((planarRe.continuous.tendsto r).comp hr').add ((planarIm.continuous.tendsto j).comp hj')
  obtain ⟨m, hmm, hmL, hm⟩ := exists_raw_unit_version (fun n =>
    ⟨_, planarStep_measurable _ _, planarStepLp_ae _ _⟩) hv
  refine ⟨v, m, hv, hmm, hmL, hm, ?_⟩
  intro k A hA
  obtain ⟨B, hBr, hAB⟩ := hA
  let s : ℝ≥0 := k
  have hBm := rawPast_le s B hBr
  let I := indicatorConstLp 2 hBm (measure_ne_top root B) (1 : ℂ)
  have eqI {g : JointPath → ℂ} (hg : Measurable g) {f : Lp ℂ 2 root}
      (hf : f =ᵐ[root] g) :
      (∫ w in A, g (SegmentLaw.centeredFuture s w) ∂rootCompleted) =
        inner ℂ I (shiftLp s f) := by
    rw [setIntegral_congr_set (show A =ᵐ[rootCompleted] B from hAB),
      completed_setIntegral_eq (f := fun w => g (SegmentLaw.centeredFuture s w))
        (hg.comp (SegmentLaw.measurable_centeredFuture s)).stronglyMeasurable hBm]
    dsimp only [I]
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (shiftLp_ae s hf).symm)
  rw [eqI (hmm.mono (rawPast_le 1) le_rfl) hm]
  have hconv := (continuous_const.inner
    (shiftLp s).continuous :
    Continuous (fun f : Lp ℂ 2 root => inner ℂ I (shiftLp s f)))
  have hzero (n : ℕ) : inner ℂ I (shiftLp s (planarStepLp (ε n) (hε n))) = 0 := by
    rw [← eqI ((planarStep_measurable _ _).mono (rawPast_le 1) le_rfl)
      (planarStepLp_ae _ _)]
    exact planarStep_mean_zero _ _ k A ⟨B, hBr, hAB⟩
  have hh := (hconv.tendsto v).comp hv
  simp_rw [Function.comp_def, hzero] at hh
  exact tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℂ))) hh |>.symm

end StepLimit

section StepErrorProof

/-- The two coordinate potentials of the regularized Poisson equation. -/
def planarPotential (ε : ℝ) (hε : 0 < ε) : RelativeForm.V × RelativeForm.V :=
  (regularizedPotential (PalmVarianceCoefficient.basisDir 0) ε hε,
    regularizedPotential (PalmVarianceCoefficient.basisDir 1) ε hε)

/-- Evaluate a pair of real Palm potentials at the environment at time `t` as a planar L² class. -/
def planarEval (t : ℝ≥0) (u : RelativeForm.V × RelativeForm.V) : Lp ℂ 2 root :=
  planarRe (evalLp t u.1) + planarIm (evalLp t u.2)

private def planarValue (u : RelativeForm.V × RelativeForm.V) (η : Conf) : ℂ :=
  (u.1 η : ℂ) + Complex.I * (u.2 η : ℂ)

private theorem planarEval_ae (t : ℝ≥0) (u : RelativeForm.V × RelativeForm.V) :
    planarEval t u =ᵐ[root] fun w => planarValue u (Y t w) := by
  refine (Lp.coeFn_add _ _).trans ?_
  have h₁ := Complex.ofRealCLM.coeFn_compLpL (evalLp t u.1)
  have h₂ := (Complex.I • Complex.ofRealCLM).coeFn_compLpL (evalLp t u.2)
  filter_upwards [h₁, h₂, evalLp_ae t u.1, evalLp_ae t u.2] with w h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, planarValue, smul_eq_mul]

private theorem planarEval_norm_sq (t : ℝ≥0) (u : RelativeForm.V × RelativeForm.V) :
    ‖planarEval t u‖^2 = ‖u.1‖^2 + ‖u.2‖^2 := by
  rw [norm_sq_of_ae (planarEval_ae t u), norm_sq_of_ae (EventuallyEq.rfl (f := ⇑u.1)),
    norm_sq_of_ae (EventuallyEq.rfl (f := ⇑u.2))]
  have hmeas : Measurable (planarValue u) :=
    ((Lp.stronglyMeasurable u.1).measurable.complex_ofReal).add
      (measurable_const.mul ((Lp.stronglyMeasurable u.2).measurable.complex_ofReal))
  rw [← integral_map (measurePreserving_Y t).measurable.aemeasurable
    (hmeas.norm.pow_const 2).aestronglyMeasurable, (measurePreserving_Y t).map_eq]
  have he (η : Conf) : ‖planarValue u η‖^2 = u.1 η * u.1 η + u.2 η * u.2 η := by
    simp [planarValue, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  simp_rw [he, Real.norm_eq_abs, sq_abs, pow_two]
  exact integral_add ((Lp.memLp u.1).integrable_mul (Lp.memLp u.1))
    ((Lp.memLp u.2).integrable_mul (Lp.memLp u.2))

private theorem planarStep_at (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0) (w : JointPath) :
    planarStep ε hε (SegmentLaw.centeredFuture t w) =
      X (t+1) w - X t w + planarValue (planarPotential ε hε) (Y (t+1) w) -
        (1+ε : ℝ) • planarValue (planarPotential ε hε) (Y t w) := by
  have hd : X 1 (SegmentLaw.centeredFuture t w) - X 0 (SegmentLaw.centeredFuture t w) =
      X (t+1) w - X t w := by
    simp [X, RootedSDE.X, SegmentLaw.centeredFuture, JointCovariance.rootPath,
      JointCovariance.displacementPath, Ginibre.Dirichlet.DiffusionReversal.shift]
  have hy (r : ℝ≥0) : Y r (SegmentLaw.centeredFuture t w) = Y (t+r) w := rfl
  apply Complex.ext <;>
    simp only [planarStep, regularizedStep, unitDisp, hd, hy, add_zero, planarValue,
      planarPotential, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_im,
      Complex.I_re, Complex.smul_re, Complex.smul_im, smul_eq_mul, one_mul, zero_mul, mul_zero,
      zero_add, sub_self, coord, ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), eq_self]

private theorem planarStep_telescopes (ε : ℝ) (hε : 0 < ε) (w : JointPath) (n : ℕ) :
    X (n : ℝ≥0) w - X 0 w -
      ∑ k ∈ Finset.range n, planarStep ε hε (SegmentLaw.centeredFuture (k : ℝ≥0) w) =
    planarValue (planarPotential ε hε) (Y 0 w) -
      planarValue (planarPotential ε hε) (Y (n : ℝ≥0) w) +
      ε • ∑ k ∈ Finset.range n, planarValue (planarPotential ε hε) (Y k w) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ, smul_add,
      planarStep_at, add_smul, one_smul]
    linear_combination hn

private theorem norm_martingale_sum_sq {v : Lp ℂ 2 root} {g : JointPath → ℂ}
    (hv : v =ᵐ[root] g) (hgm : Measurable[past (X := TaggedCore.Lab) 1] g)
    (hgL : MemLp g 2 root) (hg0 : StepMeanZero g) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, shiftLp (k : ℝ≥0) v‖^2 = (n : ℝ) * ‖v‖^2 := by
  have hs : (∑ k ∈ Finset.range n, shiftLp (k : ℝ≥0) v) =ᵐ[root]
      fun w => ∑ k ∈ Finset.range n, g (SegmentLaw.centeredFuture (k : ℝ≥0) w) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [eventuallyEq_sum (s := Finset.range n) fun k _ => shiftLp_ae k hv] with w hw
    simpa only [Finset.sum_apply] using hw
  have hSplit (z : ℂ) : ‖z‖^2 = coord 0 z * coord 0 z + coord 1 z * coord 1 z := by
    simp [Complex.sq_norm, Complex.normSq_apply, coord, show (1 : Fin 2) ≠ 0 by decide]
  rw [norm_sq_of_ae hs, norm_sq_of_ae hv]
  simp_rw [hSplit]
  have hci (i : Fin 2) : MemLp (fun w => ∑ k ∈ Finset.range n, coordStep g i k w) 2 root :=
    memLp_finsetSum (Finset.range n) (fun k _ => coordStep_memLp hgL i k)
  have hCoord (i : Fin 2) (w : JointPath) :
      coord i (∑ k ∈ Finset.range n, g (SegmentLaw.centeredFuture (k : ℝ≥0) w)) =
        ∑ k ∈ Finset.range n, coordStep g i k w := by
    simp_rw [← coordinate_apply, coordStep, ← coordinate_apply]
    exact map_sum (coordinate i) _ _
  simp_rw [hCoord]
  have h₀ := integral_add ((hci 0).integrable_mul (hci 0)) ((hci 1).integrable_mul (hci 1))
  have h₁ := integral_add (integrable_coord_product hgL (0, 0))
    (integrable_coord_product hgL (1, 1))
  simp only [Pi.mul_apply] at h₀ h₁
  rw [h₀, h₁, martingaleCovariance_sum hgm hgL hg0 0 0 n,
    martingaleCovariance_sum hgm hgL hg0 1 1 n, mul_add]

/-- The quadratic error at any integer time is bounded by the two regularized
potential endpoints, its accumulated regularization term, and the martingale
distance from the regularized step to the limiting step. -/
theorem regularized_error_bound {v : Lp ℂ 2 root} {m : JointPath → ℂ}
    (hraw : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hzero : StepMeanZero m) (hv : v =ᵐ[root] m)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∫ w, ‖X (n : ℝ≥0) w - X 0 w -
        ∑ k ∈ Finset.range n, m (SegmentLaw.centeredFuture (k : ℝ≥0) w)‖^2 ∂root)
    ≤ (((2 : ℝ) + ε*n) * ‖planarEval 0 (planarPotential ε hε)‖ +
      Real.sqrt (n : ℝ) * ‖planarStepLp ε hε - v‖)^2 := by
  let u := planarPotential ε hε
  let g := planarStep ε hε - m
  let q := planarStepLp ε hε - v
  have hq : q =ᵐ[root] g := (Lp.coeFn_sub _ _).trans ((planarStepLp_ae ε hε).sub hv)
  have hg : Measurable[past (X := TaggedCore.Lab) 1] g :=
    (planarStep_measurable ε hε).sub hraw
  have hgL : MemLp g 2 root := MemLp.ae_eq hq (Lp.memLp q)
  have hgm : StepMeanZero g := by
    intro k A hA
    have hi {f : JointPath → ℂ} (hf : MemLp f 2 root) :
        Integrable (fun w => f (SegmentLaw.centeredFuture (k : ℝ≥0) w)) rootCompleted :=
      integrable_completed ((hf.comp_measurePreserving (measurePreserving_centeredFuture k))
        |>.integrable (by norm_num))
    have h₁ := hi (MemLp.ae_eq (planarStepLp_ae ε hε) (Lp.memLp (planarStepLp ε hε)))
    have h₂ := hi hL2
    exact (integral_sub h₁.integrableOn h₂.integrableOn).trans
      (by rw [planarStep_mean_zero ε hε k A hA, hzero k A hA, sub_zero])
  let B := planarEval 0 u - planarEval n u + ε • ∑ k ∈ Finset.range n, planarEval k u
  let M := ∑ k ∈ Finset.range n, shiftLp (k : ℝ≥0) q
  have hM : ‖M‖ = Real.sqrt (n : ℝ) * ‖q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_martingale_sum_sq hq hg hgL hgm n, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have htime (t : ℝ≥0) : ‖planarEval t u‖ = ‖planarEval 0 u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [planarEval_norm_sq, planarEval_norm_sq]
  have hB : ‖B‖ ≤ (2 + ε*n) * ‖planarEval 0 u‖ := by
    calc
      _ ≤ (‖planarEval 0 u‖ + ‖planarEval n u‖) +
          ε * ∑ k ∈ Finset.range n, ‖planarEval k u‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε.le
      _ = _ := by simp only [htime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hs₁ : (∑ k ∈ Finset.range n, planarEval k u) =ᵐ[root]
      fun w => ∑ k ∈ Finset.range n, planarValue u (Y k w) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [eventuallyEq_sum (s := Finset.range n) fun k _ => planarEval_ae k u] with w hw
    simpa only [Finset.sum_apply] using hw
  have hs₂ : M =ᵐ[root] fun w => ∑ k ∈ Finset.range n, g (SegmentLaw.centeredFuture k w) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [eventuallyEq_sum (s := Finset.range n) fun k _ => shiftLp_ae k hq] with w hw
    simpa only [Finset.sum_apply] using hw
  have hBM : (B + M) =ᵐ[root] fun w => X (n : ℝ≥0) w - X 0 w -
      ∑ k ∈ Finset.range n, m (SegmentLaw.centeredFuture (k : ℝ≥0) w) := by
    refine (Lp.coeFn_add _ _).trans (((Lp.coeFn_add _ _).trans
      (((Lp.coeFn_sub _ _).trans ((planarEval_ae 0 u).sub (planarEval_ae n u))).add
        ((Lp.coeFn_smul ε _).trans (hs₁.const_smul ε)))).add hs₂ |>.trans ?_)
    apply Eventually.of_forall
    intro w
    change planarValue u (Y 0 w) - planarValue u (Y n w) +
      ε • (∑ k ∈ Finset.range n, planarValue u (Y k w)) +
      (∑ k ∈ Finset.range n, (planarStep ε hε (SegmentLaw.centeredFuture k w) -
        m (SegmentLaw.centeredFuture k w))) = _
    rw [Finset.sum_sub_distrib, ← planarStep_telescopes ε hε w n]
    abel_nf
  rw [← norm_sq_of_ae hBM]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add hB (le_of_eq hM))

end StepErrorProof

end DiscreteCorrector

/-- The step existence and approximation clauses, from which the covariance
follows via the physical variance endpoint. -/
def StepApproximationCore : Prop :=
  ∃ m : JointPath → ℂ, Measurable[past (X := TaggedCore.Lab) 1] m ∧ MemLp m 2 root ∧
    DiscreteCorrector.StepMeanZero m ∧ DiscreteCorrector.StepError m

/-- The covariance clauses of the frozen contract follow from the approximation,
the martingale property, and the closed core. -/
theorem stepApproximation_iff_core : StepApproximation ↔ StepApproximationCore := by
  constructor
  · rintro ⟨m, hm, hL2, hz, hε, _⟩
    exact ⟨m, hm, hL2, hz, hε⟩
  · rintro ⟨m, hm, hL2, hz, hε⟩
    refine ⟨m, hm, hL2, hz, hε, DiscreteCorrector.covarianceRow m, fun ij => ?_⟩
    obtain ⟨hmc, hic, hI, htest⟩ := DiscreteCorrector.covarianceRow_spec
      (hm.mono (DiscreteCorrector.rawPast_le 1) le_rfl) hL2 ij
    exact ⟨hmc, hic, hI.trans (DiscreteCorrector.step_mean_covariance hm hL2 hz hε ij),
      fun k => htest (k : ℝ≥0)⟩

namespace DiscreteCorrector

private def schedule (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem schedule_pos (n : ℕ) : 0 < schedule n := by unfold schedule; positivity

private theorem schedule_tendsto : Tendsto schedule atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem schedule_times_le_one (n : ℕ) : schedule n * (n : ℝ) ≤ 1 := by
  unfold schedule
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private theorem inv_le_twice_schedule {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ ≤ 2 * schedule n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) := by linarith
  unfold schedule
  rw [← one_div, mul_one_div, div_le_div_iff₀ hp (by positivity)]
  linarith

private theorem normalized_potential_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ‖planarEval 0 (planarPotential (schedule n) (schedule_pos n))‖^2) atTop (𝓝 0) := by
  let u := fun n => planarPotential (schedule n) (schedule_pos n)
  have h (i : Fin 2) := regularizedPotential_scaled_tendsto
    (PalmVarianceCoefficient.basisDir i) schedule_pos schedule_tendsto
  have hp : Tendsto (fun n => 2 * (schedule n * ‖(u n).1‖^2 +
      schedule n * ‖(u n).2‖^2)) atTop (𝓝 0) := by
    simpa only [u, planarPotential, zero_add, mul_zero] using
      ((h 0).add (h 1)).const_mul (2 : ℝ)
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hp
    (Eventually.of_forall fun n => by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [planarEval_norm_sq]
  calc
    _ ≤ (2 * schedule n) * (‖(u n).1‖^2 + ‖(u n).2‖^2) :=
      mul_le_mul_of_nonneg_right (inv_le_twice_schedule hn) (by positivity)
    _ = _ := by ring

private theorem limit_step_error {v : Lp ℂ 2 root} {m : JointPath → ℂ}
    (hraw : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hzero : StepMeanZero m) (hv : v =ᵐ[root] m)
    (hconv : Tendsto (fun n => planarStepLp (schedule n) (schedule_pos n)) atTop (𝓝 v)) :
    StepError m := by
  let R := fun n => planarEval 0 (planarPotential (schedule n) (schedule_pos n))
  let M := fun n => planarStepLp (schedule n) (schedule_pos n) - v
  have hM : Tendsto (fun n => ‖M n‖^2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hconv.sub (tendsto_const_nhds (x := v))).norm.pow 2
  have hlim : Tendsto (fun n : ℕ => 18 * ((n : ℝ)⁻¹ * ‖R n‖^2) + 2 * ‖M n‖^2)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (normalized_potential_tendsto.const_mul (18 : ℝ)).add (hM.const_mul (2 : ℝ))
  unfold StepError
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hlim
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  have hα : (2 : ℝ) + schedule n * n ≤ 3 := by linarith [schedule_times_le_one n]
  have hα₀ : 0 ≤ (2 : ℝ) + schedule n * n := by
    linarith [mul_nonneg (schedule_pos n).le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a := (2 + schedule n * n) * ‖R n‖
  let b := Real.sqrt (n : ℝ) * ‖M n‖
  have ha : a^2 ≤ (3 * ‖R n‖)^2 :=
    pow_le_pow_left₀ (mul_nonneg hα₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hα (norm_nonneg _)) 2
  have hb : b^2 = (n : ℝ) * ‖M n‖^2 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsq : (a + b)^2 ≤ 2 * ((3 * ‖R n‖)^2 + (n : ℝ) * ‖M n‖^2) := by
    nlinarith [sq_nonneg (a-b)]
  calc
    _ ≤ (n : ℝ)⁻¹ * (a+b)^2 :=
      mul_le_mul_of_nonneg_left (regularized_error_bound hraw hL2 hzero hv n
        (schedule n) (schedule_pos n)) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * (2 * ((3 * ‖R n‖)^2 + (n : ℝ) * ‖M n‖^2)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by field_simp; ring

end DiscreteCorrector

/-- The frozen discrete Kipnis–Varadhan step approximation on the counted rooted
Ginibre law, with its covariance computed from the physical E4 coefficient. -/
theorem ginInf_stepApproximation : StepApproximation := by
  obtain ⟨v, m, hc, hm, hL2, hv, hzero⟩ := DiscreteCorrector.exists_planarStep_limit
    DiscreteCorrector.schedule_pos DiscreteCorrector.schedule_tendsto
  exact stepApproximation_iff_core.mpr ⟨m, hm, hL2, hzero,
    DiscreteCorrector.limit_step_error hm hL2 hzero hv hc⟩

end Ginibre.Fluct
