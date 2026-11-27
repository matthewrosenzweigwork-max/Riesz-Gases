import Ginibre.Dyn.DyadicSurvival
import Ginibre.Dyn.PolarPathEvent
import Ginibre.Dyn.OccurrenceSemigroup
import Ginibre.Dirichlet.SemigroupSmoothing

/-! # The unmarked process killed on visiting an open forbidden set

The allowed sheet is closed. Survival tests the entire closed time segment.
All operators act on zero-extended functions in the ambient equilibrium L².
-/

noncomputable section
namespace Ginibre.Dyn.KilledRows

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace
open Ginibre.Dirichlet
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt past shift)
open Ginibre.ConfSpace (Conf)
open UnmarkedCore (mu)
open UnmarkedForm (V FormSpace)
open GinForm (ginForm ginForm_isDirichlet)
open GinConfKernel (P P_normal P_markov)
open DyadicSurvival

open private inner_killed_le semigroup_pow semigroup_inner_nonneg inner_pow_nonneg symmetric_pow
  joint_start joint_eval from Ginibre.Dyn.DyadicSurvival
open private lift_bounded_limit from Ginibre.Dirichlet.SemigroupSmoothing

/-- Actual row at the prescribed starting configuration. -/
def row (O : Set Conf) (t : ℝ≥0) (f : Conf → ℝ) (x : Conf) : ℝ :=
  ∫ w in avoid O t, f (w t) ∂P x

theorem measurable_row {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    {f : Conf → ℝ} (hf : Measurable f) : Measurable (row O t f) := by
  unfold row
  let F := (avoid O t).indicator (fun w : Path Conf => f (w t))
  have hF : Measurable F := (hf.comp (ContinuousMap.measurable_eval t)).indicator (measurableSet_avoid hO t)
  simpa only [F, row, integral_indicator (measurableSet_avoid hO t)] using
    (hF.stronglyMeasurable.integral_kernel (κ := P)).measurable

theorem row_bound {O : Set Conf} (t : ℝ≥0) {f : Conf → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (x : Conf) : |row O t f x| ≤ C := by
  have hc := (abs_nonneg (f x)).trans (hb x)
  calc
    _ ≤ ∫ w in avoid O t, |f (w t)| ∂P x := by
      simpa only [row, ← Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := (P x).restrict (avoid O t)) (fun w : Path Conf => f (w t)))
    _ ≤ C * (P x).real (avoid O t) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun w => hb (w t))
    _ ≤ C := mul_le_of_le_one_right hc measureReal_le_one

theorem row_eq_zero_of_mem {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    (f : Conf → ℝ) {x : Conf} (hx : x ∈ O) : row O t f x = 0 := by
  apply integral_eq_zero_of_ae
  apply (ae_restrict_iff' (measurableSet_avoid hO t)).mpr
  filter_upwards [P_normal x] with w hw ha
  change w 0 = x at hw
  exact ((ha 0 bot_le) (hw.symm ▸ hx)).elim

theorem killedOp_row_ae {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    {f : Conf → ℝ} (hf : MemLp f 2 mu) :
    ⇑(killedOp O hO t (hf.toLp f)) =ᵐ[mu] row O t f :=
  eventOp_row_test _ _ _ hf

private theorem norm_killed_le {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) (v : V) :
    ‖killedOp O hO t v‖ ≤ ‖v‖ := by
  apply le_of_tendsto' (dyadic_power_tendsto hO ht v).norm
  intro n
  apply (ContinuousLinearMap.le_opNorm _ v).trans
  apply mul_le_of_le_one_left (norm_nonneg v)
  exact (norm_pow_le' _ (by positivity : 0 < 2^n)).trans (pow_le_one₀ (norm_nonneg _) (gridStep_norm_le ..))

section Energy

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- The successive correlation losses of powers of a symmetric positive operator decrease. -/
private theorem antitone_loss (A : H →L[ℝ] H) (hA : A.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v, A v⟫) (v : H) :
    Antitone (fun k : ℕ => ⟪v,(A^k) v⟫ - ⟪v,(A^(k+1)) v⟫) := by
  apply antitone_nat_of_succ_le
  intro k
  have hs (x y : H) : ⟪A x,y⟫ = ⟪x,A y⟫ := hA x y
  have hi := inner_pow_nonneg A hA hp k (v-A v)
  have he₁ : ⟪A v,(A^k) v⟫ = ⟪v,(A^(k+1)) v⟫ := by rw [hs,pow_succ',mul_apply_eq_comp]
  have he₂ : ⟪A v,(A^k) (A v)⟫ = ⟪v,(A^(k+2)) v⟫ := by
    rw [hs,pow_succ',pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
  have he₃ : ⟪v,(A^k) (A v)⟫ = ⟪v,(A^(k+1)) v⟫ := by rw [pow_succ,mul_apply_eq_comp]
  simp only [map_sub,inner_sub_left,inner_sub_right,he₁,he₂,he₃] at hi
  linarith

private theorem loss_power (A : H →L[ℝ] H) (hA : A.toLinearMap.IsSymmetric)
    (v : H) (k : ℕ) :
    ⟪(A^k) v,(A^k) v - A ((A^k) v)⟫ =
      ⟪v,(A^(k+k)) v⟫ - ⟪v,(A^(k+k+1)) v⟫ := by
  rw [inner_sub_right, symmetric_pow A hA, symmetric_pow A hA]
  rw [pow_add, mul_apply_eq_comp, show k+k+1 = k+(1+k) by omega, pow_add A k (1+k), pow_add A 1 k, pow_one, mul_apply_eq_comp, mul_apply_eq_comp]

private theorem sum_loss (A : H →L[ℝ] H) (v : H) (k : ℕ) :
    ∑ j ∈ Finset.range k, (⟪v,(A^j) v⟫ - ⟪v,(A^(j+1)) v⟫) =
      ⟪v,v⟫ - ⟪v,(A^k) v⟫ := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

variable [CompleteSpace H] [CompleteSpace D] (F : ClosedForm H D)

/-- Form energy after a positive time is controlled by the loss at that time,
even for initial data outside the domain. -/
private theorem energy_after {s : ℝ≥0} (hs : 0 < s) (v : H) {u : D}
    (hu : F.incl u = F.semigroup s v) :
    (s : ℝ) * F.energy u u ≤ ⟪v,v-F.semigroup s v⟫ := by
  let d (n : ℕ) : ℝ≥0 := s / (n+1)
  have hd n : 0 < d n := by dsimp [d]; positivity
  have he (n : ℕ) : ((n+1 : ℕ) : ℝ≥0) * d n = s := by push_cast; dsimp [d]; field_simp
  have hlim : Tendsto (fun n : ℕ => (d n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall hd⟩
    simpa [d,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (s : ℝ)
  apply le_of_tendsto' (((LocalHuntContinuity.bilinear_secant F u u).comp hlim).const_mul (s : ℝ))
  intro n
  let A := F.semigroup (d n)
  have hm := antitone_loss A (F.semigroup_symm _) (semigroup_inner_nonneg F _) v
  have heq : F.semigroup s = A^(n+1) := (congrArg F.semigroup (he n).symm).trans (semigroup_pow F _ _)
  have hcoef : (s : ℝ) * (d n : ℝ)⁻¹ = (n+1 : ℕ) := by
    have hh : ((n+1 : ℕ) : ℝ) * (d n : ℝ) = s := by exact_mod_cast he n
    rw [←hh,mul_assoc,mul_inv_cancel₀ (show (d n : ℝ) ≠ 0 from by exact_mod_cast (hd n).ne'),mul_one]
  simp only [Function.comp_apply, Real.toNNReal_coe, ← mul_assoc, hcoef, hu, heq]
  rw [show ⟪(A^(n+1)) v - A ((A^(n+1)) v),(A^(n+1)) v⟫ = ⟪(A^(n+1)) v,(A^(n+1)) v - A ((A^(n+1)) v)⟫ from real_inner_comm _ _, loss_power A (F.semigroup_symm _), inner_sub_right, ← sum_loss]
  calc
    _ = ∑ _j ∈ Finset.range (n+1),
        (⟪v,(A^(n+1+(n+1))) v⟫ - ⟪v,(A^(n+1+(n+1)+1)) v⟫) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hj => hm (by have := Finset.mem_range.mp hj; omega)

private theorem lift_of_loss_bound (v : H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t : ℝ≥0, 0 < t → ⟪v,v-F.semigroup t v⟫ ≤ (t : ℝ)*C) :
    ∃ u : D, F.incl u = v ∧ F.energy u u ≤ C := by
  let t (n : ℕ) := (1 / (n+1) : ℝ≥0)
  have ht n : 0 < t n := by dsimp [t]; positivity
  choose U hU _ using fun n => F.semigroup_smoothing (t n) (ht n)
  have he n : F.incl (U n v) = F.semigroup (t n) v := DFunLike.congr_fun (hU n) v
  have hlim : Tendsto t atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvlim : Tendsto (fun n => F.incl (U n v)) atTop (𝓝 v) := by
    simpa only [he,F.semigroup_zero,one_apply_eq_self,Function.comp_def] using
      (F.semigroup_continuous v).continuousAt.tendsto.comp hlim
  obtain ⟨u,hu,hb⟩ := lift_bounded_limit F.incl (fun n => U n v)
    (R := Real.sqrt (‖v‖^2+C)) (fun n => by
      apply Real.le_sqrt_of_sq_le
      rw [F.graph_norm_sq,he]
      have hh := (mul_le_mul_iff_right₀ (show (0:ℝ) < t n from ht n)).mp
        ((energy_after F (ht n) v (he n)).trans (h _ (ht n)))
      linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (F.semigroup_bound (t n) v)]) hvlim
  refine ⟨u,hu,?_⟩
  have hsq := (sq_le_sq₀ (norm_nonneg u) (Real.sqrt_nonneg _)).mpr hb
  rw [F.graph_norm_sq,hu,Real.sq_sqrt (by positivity)] at hsq
  linarith

end Energy

/-- The zero-extension realization of the pivot L² on the closed allowed sheet. -/
def SupportedOff (O : Set Conf) (v : V) : Prop := ∀ᵐ x ∂mu, x ∈ O → v x = 0

/-- Uniform upper bound on the positive-time killed energy secants. -/
def KilledEnergyLE {O : Set Conf} (hO : IsOpen O) (v : V) (C : ℝ) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ⟪v,v-killedOp O hO t v⟫ ≤ (t : ℝ)*C

private theorem nonneg_pair {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    {u v : V} (hu : ∀ᵐ x ∂mu, 0 ≤ u x) (hv : ∀ᵐ x ∂mu, 0 ≤ v x) :
    0 ≤ ⟪u,killedOp O hO t v⟫ := by
  rw [killedOp, inner_eventOp]
  apply integral_nonneg_of_ae
  filter_upwards [joint_start.quasiMeasurePreserving.ae hu,
    (joint_eval t).quasiMeasurePreserving.ae hv] with z hz ht
  change 0 ≤ u z.1 at hz
  change 0 ≤ v (z.2 t) at ht
  by_cases h : z.2 ∈ avoid O t <;> simp [h, mul_nonneg hz ht]

private theorem loss_nonneg {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) (u : V) :
    0 ≤ ⟪u,u-killedOp O hO t u⟫ := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr ((real_inner_le_norm _ _).trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_left (norm_killed_le hO ht u) (norm_nonneg _)))

/-- A killed secant bound gives an ambient form lift with the same energy bound.
The pivot condition expresses zero extension from the allowed sheet. -/
private theorem part_domain_lift {O : Set Conf} (hO : IsOpen O) (v : V) {C : ℝ}
    (hz : SupportedOff O v) (hb : KilledEnergyLE hO v C) :
    ∃ u : FormSpace, ginForm.incl u = v ∧
      Tendsto (fun t : ℝ => t⁻¹ * ⟪v,v-killedOp O hO t.toNNReal v⟫)
        (𝓝[>] 0) (𝓝 (ginForm.energy u u)) := by
  let p : V := Lp.posPart v
  let n : V := Lp.negPart v
  have hp : ∀ᵐ x ∂mu, 0 ≤ p x := (Lp.coeFn_posPart v).mono fun x h => h ▸ le_max_right _ _
  have hn : ∀ᵐ x ∂mu, 0 ≤ n x := (Lp.coeFn_negPart_eq_max v).mono fun x h => h ▸ le_max_right _ _
  have he : p - n = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub p n,Lp.coeFn_posPart v,Lp.coeFn_negPart_eq_max v] with x hx hy hw
    rw [hx,Pi.sub_apply,hy,hw]
    grind
  have horth : ⟪p,n⟫ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_posPart v,Lp.coeFn_negPart_eq_max v] with x hx hy
    change n x * p x = 0
    rw [hx,hy]
    by_cases h : 0 ≤ v x <;> grind
  have hC : 0 ≤ C := by simpa using (loss_nonneg hO zero_lt_one v).trans (hb 1 zero_lt_one)
  have hpair (t : ℝ≥0) (ht : 0 < t) :
      ⟪p,p-ginForm.semigroup t p⟫ ≤ (t:ℝ)*C ∧ ⟪n,n-ginForm.semigroup t n⟫ ≤ (t:ℝ)*C := by
    have hb' := hb t ht
    rw [←he] at hb'
    have hh := real_inner_comm n p
    have h1 := loss_nonneg hO ht p
    have h2 := loss_nonneg hO ht n
    have h3 := nonneg_pair hO t hp hn
    have h4 := nonneg_pair hO t hn hp
    have h5 := inner_killed_le hO ht p p hp hp
    have h6 := inner_killed_le hO ht n n hn hn
    simp only [map_sub,inner_sub_left,inner_sub_right] at hb' h1 h2 ⊢
    constructor <;> linarith
  obtain ⟨u,hu,_⟩ := lift_of_loss_bound ginForm p C hC fun t ht => (hpair t ht).1
  obtain ⟨w,hw,_⟩ := lift_of_loss_bound ginForm n C hC fun t ht => (hpair t ht).2
  have hpz : SupportedOff O p := by
    filter_upwards [hz,Lp.coeFn_posPart v] with x h he
    intro hx
    exact he.trans (by simp [h hx])
  have hnz : SupportedOff O n := by
    filter_upwards [hz,Lp.coeFn_negPart_eq_max v] with x h he
    intro hx
    exact he.trans (by simp [h hx])
  have hu₀ : ginForm.incl (u-w) = v := by rw [map_sub,hu,hw,he]
  refine ⟨u-w,hu₀,?_⟩
  have hh (a b : FormSpace) (ha : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl a x)
      (hb : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl b x)
      (haz : SupportedOff O (ginForm.incl a)) (hbz : SupportedOff O (ginForm.incl b)) :=
    killed_bilinear_secant hO a b ha hb haz hbz
  have huu := hh u u (hu ▸ hp) (hu ▸ hp) (hu ▸ hpz) (hu ▸ hpz)
  have huw := hh u w (hu ▸ hp) (hw ▸ hn) (hu ▸ hpz) (hw ▸ hnz)
  have hwu := hh w u (hw ▸ hn) (hu ▸ hp) (hw ▸ hnz) (hu ▸ hpz)
  have hww := hh w w (hw ▸ hn) (hw ▸ hn) (hw ▸ hnz) (hw ▸ hnz)
  simp only [map_sub,LinearMap.sub_apply]
  apply (((huu.sub hwu).sub (huw.sub hww))).congr
  intro t
  rw [←hu₀]
  simp only [map_sub,inner_sub_left,inner_sub_right,mul_sub]
  ring

/-- Finite killed energy implies membership in the ambient form domain,
with sharp energy domination for signed functions. -/
theorem part_domain_domination {O : Set Conf} (hO : IsOpen O) (v : V) {C : ℝ}
    (hz : SupportedOff O v) (hb : KilledEnergyLE hO v C) :
    ∃ u : FormSpace, ginForm.incl u = v ∧ ginForm.energy u u ≤ C := by
  obtain ⟨u,hu,hlim⟩ := part_domain_lift hO v hz hb
  refine ⟨u,hu,le_of_tendsto hlim ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h := mul_le_mul_of_nonneg_left (hb t.toNNReal (Real.toNNReal_pos.mpr ht')) (inv_nonneg.mpr ht'.le)
  simpa only [Real.coe_toNNReal t ht'.le,←mul_assoc,inv_mul_cancel₀ ht'.ne',one_mul] using h

/-- The actual right derivative of the signed quadratic loss equals the ordinary part energy. -/
theorem part_energy_secant {O : Set Conf} (hO : IsOpen O) (u : FormSpace)
    (hz : SupportedOff O (ginForm.incl u)) :
    Tendsto (fun t : ℝ => t⁻¹ * ⟪ginForm.incl u,ginForm.incl u-killedOp O hO t.toNNReal (ginForm.incl u)⟫)
      (𝓝[>] 0) (𝓝 (ginForm.energy u u)) := by
  obtain ⟨w,hw,hl⟩ := part_domain_lift hO _ hz (C := ginForm.energy u u)
    (fun _ ht => killed_loss_le hO ht u hz)
  rwa [ginForm.injective hw] at hl

/-- Equality of the closed-sheet part domain and its ambient zero-extended form domain,
including the sharp energy bound for signed functions. -/
theorem killedEnergyLE_iff {O : Set Conf} (hO : IsOpen O) (v : V) (hz : SupportedOff O v) (C : ℝ) :
    KilledEnergyLE hO v C ↔ ∃ u : FormSpace, ginForm.incl u = v ∧ ginForm.energy u u ≤ C := by
  refine ⟨part_domain_domination hO v hz,?_⟩
  rintro ⟨u,rfl,h⟩ t ht
  exact (killed_loss_le hO ht u hz).trans (mul_le_mul_of_nonneg_left h t.coe_nonneg)


/-- On an open forbidden set vanishing almost everywhere is precisely vanishing
quasi-everywhere for any quasi-continuous representative. -/
theorem supportedOff_iff_cap {O : Set Conf} (hO : IsOpen O) {v : V} {g : Conf → ℝ}
    (hg : ginForm.IsQRep v g) :
    SupportedOff O v ↔ ginForm.cap {x | x ∈ O ∧ g x ≠ 0} = 0 := by
  constructor
  · intro h
    have hz : ∀ᵐ x ∂mu.restrict O, g x = 0 := (ae_restrict_iff' hO.measurableSet).mpr (by
      filter_upwards [h,hg.2.2] with x hx hv hxO using hv ▸ hx hxO)
    have hn := ginForm.quasiContinuous_nonneg_qe_on_open hO hg.2.1 (hz.mono fun _ he => he.ge)
    have hp := ginForm.quasiContinuous_nonneg_qe_on_open hO
      (ClosedForm.QuasiContinuous.neg ginForm hg.2.1) (hz.mono fun x he => by simp [he] : ∀ᵐ x ∂mu.restrict O, 0 ≤ (-g) x)
    have hsub : {x | x ∈ O ∧ g x ≠ 0} ⊆ {x | x ∈ O ∧ g x < 0} ∪ {x | x ∈ O ∧ (-g) x < 0} := by
      intro x hx
      obtain ⟨h1,h2⟩ := hx
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨h1,h⟩
      · exact Or.inr ⟨h1,neg_lt_zero.mpr h⟩
    apply le_antisymm _ bot_le
    exact (ginForm.cap_mono hsub).trans ((ginForm.cap_union_le ginForm_isDirichlet _ _).trans (by rw [hn,hp,zero_add]; exact le_rfl))
  · intro hc
    have hm : mu {x | x ∈ O ∧ g x ≠ 0} = 0 := le_antisymm ((ginForm.measure_le_cap _).trans hc.le) bot_le
    have hh : ∀ᵐ x ∂mu, ¬(x ∈ O ∧ g x ≠ 0) := ae_iff.mpr (by simpa using hm)
    filter_upwards [hh,hg.2.2] with x hx hv hxO
    exact hv.trans (by by_contra! h; exact hx ⟨hxO,h⟩)

/-- One delayed step followed by finitely many sheet tests. -/
private def gridRow (O : Set Conf) (h : ℝ≥0) (k : ℕ) (f : Conf → ℝ) (x : Conf) : ℝ :=
  ∫ w in gridAvoid O h k, f (w ((k:ℝ≥0)*h)) ∂P x

private theorem gridRow_meas {O : Set Conf} (hO : MeasurableSet O) (h : ℝ≥0) (k : ℕ)
    {f : Conf → ℝ} (hf : Measurable f) : Measurable (gridRow O h k f) := by
  unfold gridRow
  have hA := measurableSet_gridAvoid hO h k
  simpa only [integral_indicator hA, Function.comp_def] using
    (((hf.comp (ContinuousMap.measurable_eval ((k:ℝ≥0)*h))).indicator hA).stronglyMeasurable.integral_kernel (κ := P)).measurable

private theorem integral_bound_event (A : Set (Path Conf)) (t : ℝ≥0) {f : Conf → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (x : Conf) : |∫ w in A, f (w t) ∂P x| ≤ C := by
  calc
    _ ≤ ∫ w in A, |f (w t)| ∂P x := by simpa only [← Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := (P x).restrict A) (fun w : Path Conf => f (w t)))
    _ ≤ C * (P x).real A := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun w => hb (w t))
    _ ≤ C := mul_le_of_le_one_right ((abs_nonneg _).trans (hb x)) measureReal_le_one

open private shifted_law measurable_shift gridStep_symm gridStep_nonneg mask_symm mask_idem
  eventually_dyadic_mem_iff from Ginibre.Dyn.DyadicSurvival

private theorem delayed_grid {O : Set Conf} (hO : IsOpen O) {h : ℝ≥0} (hh : 0 < h)
    {k : ℕ} (hk : 0 < k) {f : Conf → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hfLp : MemLp f 2 mu) :
    let t := h + (k:ℝ≥0)*h
    ginForm.IsQRep (ginForm.semigroup h ((gridStep O hO.measurableSet h ^ k) (hfLp.toLp f)))
      (fun x => ∫ w in (shift h) ⁻¹' gridAvoid O h k, f (w t) ∂P x) := by
  let A := gridAvoid O h k
  have hA := measurableSet_gridAvoid hO.measurableSet h k
  let F := A.indicator (fun w : Path Conf => f (w ((k:ℝ≥0)*h)))
  let g := gridRow O h k f
  have hm := gridRow_meas hO.measurableSet h k hf
  have hbound (x : Conf) : |g x| ≤ C := integral_bound_event _ _ hb x
  have hLp := MemLp.of_bound (μ := mu) (p := 2) hm.aestronglyMeasurable C (.of_forall hbound)
  have heq : hLp.toLp g = (gridStep O hO.measurableSet h ^ k) (hfLp.toLp f) := by
    apply Lp.ext
    rw [←eventOp_grid hO.measurableSet hh hk]
    exact hLp.coeFn_toLp.trans (eventOp_row_test _ _ _ hfLp).symm
  have hrep := GinConfAssociation.P_representsQC h hh g hm ⟨C,hbound⟩ hLp
  rw [heq] at hrep
  have he : ClosedForm.act (pt P h) g = fun x => ∫ w in (shift h) ⁻¹' A, f (w (h + (k:ℝ≥0)*h)) ∂P x := by
    funext x
    have hFM : Measurable F := (hf.comp (ContinuousMap.measurable_eval _)).indicator hA
    have hi : Integrable F ((P ∘ₖ pt P h) x) := by
      rw [←shifted_law]
      apply Integrable.of_bound hFM.aestronglyMeasurable C
      apply ae_of_all
      intro w
      by_cases hw : w ∈ A
      · simpa [F,hw,Real.norm_eq_abs] using hb (w _)
      · simp [F,hw,(abs_nonneg _).trans (hb x)]
    have hg (y : Conf) : g y = ∫ w, F w ∂P y := (integral_indicator hA).symm
    simp only [ClosedForm.act,hg]
    rw [←Kernel.integral_comp hi,←shifted_law,integral_map (measurable_shift h).aemeasurable hFM.aestronglyMeasurable,
      ←integral_indicator ((measurable_shift h) hA)]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    by_cases hw : shift h w ∈ A
    · change F (shift h w) = ((shift h) ⁻¹' A).indicator _ w
      rw [show F (shift h w) = f ((shift h w) ((k:ℝ≥0)*h)) from indicator_of_mem hw _, indicator_of_mem (show w ∈ shift h ⁻¹' A from hw)]
      rfl
    · change F (shift h w) = ((shift h) ⁻¹' A).indicator _ w
      rw [show F (shift h w) = 0 from indicator_of_notMem hw _, indicator_of_notMem (show w ∉ shift h ⁻¹' A from hw)]
  rwa [he] at hrep

/-- Norm-approximating convex combinations of successively later terms
of any bounded Hilbert sequence. The nested projection argument follows
the Hilbert-space argument in SemigroupSmoothing. -/
private theorem convex_tail_limit {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (v : ℕ → D) {R : ℝ} (hb : ∀ n, ‖v n‖ ≤ R) :
    ∃ u : D, ∃ a : ℕ → D, Tendsto a atTop (𝓝 u) ∧
      ∀ n, a n ∈ convexHull ℝ (v '' Ici n) := by
  let C n := closure (convexHull ℝ (v '' Ici n))
  have hclosed n : IsClosed (C n) := isClosed_closure
  have hconvex n : Convex ℝ (C n) := (convex_convexHull ℝ _).closure
  have hne n : (C n).Nonempty :=
    ⟨v n,subset_closure (subset_convexHull _ _ ⟨n,Set.mem_Ici.mpr (le_refl n),rfl⟩)⟩
  have hnest {n m : ℕ} (h : n ≤ m) : C m ⊆ C n :=
    closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.mpr h)))
  have hball n : C n ⊆ Metric.closedBall 0 R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨k,_,rfl⟩
    simpa using hb k
  choose z hz hmin using fun n => exists_norm_eq_iInf_of_complete_convex
    (hne n) (hclosed n).isComplete (hconvex n) (0 : D)
  have hnorm n : ‖z n‖ ≤ R := by simpa using hball n (hz n)
  let b (n : ℕ) := ‖z n‖ ^ 2
  have hdist {n m : ℕ} (hnm : n ≤ m) : dist (z n) (z m) ^ 2 ≤ b m - b n := by
    have hp := (norm_eq_iInf_iff_real_inner_le_zero (hconvex n) (hz n)).mp
      (hmin n) (z m) (hnest hnm (hz m))
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hp
    rw [dist_eq_norm, norm_sub_sq_real]
    dsimp [b]
    linarith
  have hmono : Monotone b := fun n m hnm => by linarith [hdist hnm, sq_nonneg (dist (z n) (z m))]
  have hbounded : BddAbove (range b) :=
    ⟨R ^ 2, forall_mem_range.mpr fun n => by dsimp [b]; gcongr; exact hnorm n⟩
  have hlim := tendsto_atTop_ciSup hmono hbounded
  have hc : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ k, b k) - b n))
    · intro n m hnm
      exact Real.le_sqrt_of_sq_le ((hdist hnm).trans
        (sub_le_sub_right (le_ciSup hbounded m) _))
    · simpa using (tendsto_const_nhds (x := ⨆ k, b k) |>.sub hlim).sqrt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have hall n : u ∈ C n := (hclosed n).mem_of_tendsto hu
    ((eventually_ge_atTop n).mono fun m hm => hnest hm (hz m))
  choose a ha hdist using fun n => Metric.mem_closure_iff.mp (hall n)
    (1/((n:ℝ)+1)) (by positivity)
  refine ⟨u,a,?_,ha⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hdist n).le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem confQRep (u : FormSpace) : ∃ g, ginForm.IsQRep (ginForm.incl u) g := by
  apply ginForm.exists_qrep ginForm_isDirichlet _ u
  apply ConfQuasiRegular.denseRange_boundedEmbed.mono
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨_,ConfQuasiRegular.continuous_of_mem_boundedCore v.property⟩,
    ConfQuasiRegular.boundedEmbed_value_ae v⟩

/-- A pointwise limit of actual QC versions with bounded form norms is QC.
Convex combinations from successively later tails preserve pointwise limits. -/
private theorem qc_bounded_limit (u : ℕ → FormSpace) (g : ℕ → Conf → ℝ)
    (hrep : ∀ n, ginForm.IsQRep (ginForm.incl (u n)) (g n)) {R : ℝ} (hb : ∀ n, ‖u n‖ ≤ R)
    (f : Conf → ℝ) (hpt : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    ginForm.QuasiContinuous f := by
  obtain ⟨w,a,ha,hull⟩ := convex_tail_limit u hb
  let B (n : ℕ) := {v : FormSpace | ∃ H : Conf → ℝ, ginForm.IsQRep (ginForm.incl v) H ∧
    ∀ x c, (∀ j ≥ n, |g j x - f x| ≤ c) → |H x - f x| ≤ c}
  have hB n : Convex ℝ (B n) := by
    rintro v ⟨V,hV,hv⟩ w ⟨W,hW,hw⟩ l r hl hr hlr
    refine ⟨l • V + r • W, ⟨(hV.1.const_smul l).add (hW.1.const_smul r),
      ClosedForm.QuasiContinuous.add ginForm ginForm_isDirichlet
        (ClosedForm.QuasiContinuous.smul ginForm hV.2.1 _) (ClosedForm.QuasiContinuous.smul ginForm hW.2.1 _),?_⟩,?_⟩
    · simp only [map_add,map_smul]
      exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul l _).trans (hV.2.2.const_smul l)).add
        ((Lp.coeFn_smul r _).trans (hW.2.2.const_smul r)))
    · intro x c Hc
      change |l * V x + r * W x - f x| ≤ c
      have e : l * V x + r * W x - f x = l*(V x - f x)+r*(W x - f x) := by
        linear_combination (f x) * hlr
      rw [e]
      calc
        _ ≤ |l*(V x-f x)| + |r*(W x-f x)| := abs_add_le ..
        _ ≤ l*c+r*c := by
          simp only [abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
          gcongr
          · exact hv x c Hc
          · exact hw x c Hc
        _ = c := by rw [←add_mul,hlr,one_mul]
  have hmem n : a n ∈ B n := by
    apply convexHull_min _ (hB n) (hull n)
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨g k,hrep k,fun x c h => h k hk⟩
  choose b hbQ htail using hmem
  obtain ⟨q,hq⟩ := confQRep w
  obtain ⟨k,hk,hexc⟩ := ginForm.exists_qe_tendsto_subseq ginForm_isDirichlet ha
    (fun n => (hbQ n).2.1) hq.2.1 (fun n => (hbQ n).2.2) hq.2.2
  apply ClosedForm.QuasiContinuous.congr_of_cap_eq_zero ginForm ginForm_isDirichlet hexc hq.2.1
  intro x hx
  apply tendsto_nhds_unique (not_not.mp hx)
  refine (show Tendsto (fun j => b j x) atTop (𝓝 (f x)) from ?_).comp hk.tendsto_atTop
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hpt x) (ε/2) (half_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (htail n x (ε/2) fun j hj => (hN j (hn.trans hj)).le).trans_lt (half_lt_self hε)

private theorem delayed_energy_bound {O : Set Conf} (hO : IsOpen O) {h : ℝ≥0} (hh : 0 < h)
    {k : ℕ} (hk : 0 < k) (v : V) {u : FormSpace}
    (hu : ginForm.incl u = ginForm.semigroup h ((gridStep O hO.measurableSet h ^ k) v)) :
    ((k+1:ℕ):ℝ)*(h:ℝ)*ginForm.energy u u ≤ ‖v‖^2 := by
  let A := gridStep O hO.measurableSet h
  let M := mask Oᶜ hO.measurableSet.compl (m := mu)
  have hM : M * A = A := by
    change M * (M * ginForm.semigroup h * M) = _
    rw [←mul_assoc,←mul_assoc,show M*M = M from mask_idem ..]
    rfl
  have hkM : M * A^k = A^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ',←mul_assoc,hM]
  have hvM : M ((A^k) v) = (A^k) v := DFunLike.congr_fun hkM v
  have hEq : ⟪(A^k) v, (A^k) v - ginForm.semigroup h ((A^k) v)⟫ =
      ⟪(A^k) v,(A^k) v - A ((A^k) v)⟫ := by
    change _ = ⟪_, _ - M (ginForm.semigroup h (M ((A^k) v)))⟫
    simp only [inner_sub_right,hvM]
    have hm := mask_symm Oᶜ hO.measurableSet.compl ((A^k) v) (ginForm.semigroup h ((A^k) v))
    change ⟪M _,_⟫ = ⟪_,M _⟫ at hm
    rw [hvM] at hm
    rw [hm]
  have hs := gridStep_symm O hO.measurableSet h
  have hd := antitone_loss A hs (gridStep_nonneg O hO.measurableSet h) v
  have hE := energy_after ginForm hh ((A^k) v) hu
  rw [hEq,loss_power A hs] at hE
  calc
    _ ≤ ((k+1:ℕ):ℝ)*(⟪v,(A^(k+k)) v⟫-⟪v,(A^(k+k+1)) v⟫) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ = ∑ _ ∈ Finset.range (k+1), (⟪v,(A^(k+k)) v⟫-⟪v,(A^(k+k+1)) v⟫) := by simp; ring
    _ ≤ ∑ j ∈ Finset.range (k+1), (⟪v,(A^j) v⟫-⟪v,(A^(j+1)) v⟫) :=
      Finset.sum_le_sum fun j hj => hd (by have := Finset.mem_range.mp hj; omega)
    _ ≤ _ := by
      rw [sum_loss,real_inner_self_eq_norm_sq]
      exact sub_le_self _ (inner_pow_nonneg A hs (gridStep_nonneg O hO.measurableSet h) _ v)

open private gridAvoid_succ grid_end from Ginibre.Dyn.DyadicSurvival

/-- Actual row integrals on the entire closed sheet, extended by zero on the
open killing set. The test may be signed and need only be bounded Borel. -/
theorem killedRow_isQRep {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t)
    {f : Conf → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hfLp : MemLp f 2 mu) : ginForm.IsQRep (killedOp O hO t (hfLp.toLp f)) (row O t f) := by
  refine ⟨measurable_row hO t hf,?_,killedOp_row_ae hO t hfLp⟩
  let N (n : ℕ) := 2^(n+1)
  let k n := N n - 1
  let h n := t / ((N n : ℕ):ℝ≥0)
  have hN n : 1 < N n := by dsimp [N]; exact one_lt_pow₀ (by decide) (by omega)
  have hk n : 0 < k n := by have := hN n; dsimp [k]; omega
  have hkp n : k n + 1 = N n := Nat.sub_add_cancel (hN n).le
  have hh n : 0 < h n := div_pos ht (by exact_mod_cast (hN n).le)
  have he n : ((k n + 1 : ℕ):ℝ≥0)*h n = t := by rw [hkp]; exact grid_end t (Nat.zero_lt_of_lt (hN n))
  have het n : h n + ((k n:ℕ):ℝ≥0)*h n = t := by rw [←he n,Nat.cast_succ,add_mul,one_mul,add_comm]
  let A n := shift (h n) ⁻¹' gridAvoid O (h n) (k n)
  have hA n : MeasurableSet (A n) := measurable_shift _ (measurableSet_gridAvoid hO.measurableSet _ _)
  let v := hfLp.toLp f
  let q n := (gridStep O hO.measurableSet (h n) ^ k n) v
  choose U hU _ using fun n => ginForm.semigroup_smoothing (h n) (hh n)
  let u n := U n (q n)
  have hu n : ginForm.incl (u n) = ginForm.semigroup (h n) (q n) := DFunLike.congr_fun (hU n) _
  let g n (x : Conf) := ∫ w in A n, f (w t) ∂P x
  have hr n : ginForm.IsQRep (ginForm.incl (u n)) (g n) := by
    rw [hu]
    simpa only [het] using delayed_grid hO (hh n) (hk n) hf hb hfLp
  have hnorm n : ‖u n‖ ≤ Real.sqrt (‖v‖^2 + ‖v‖^2/(t:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [ginForm.graph_norm_sq,hu]
    have hend : (((k n + 1 : ℕ):ℝ))*(h n:ℝ) = t := by exact_mod_cast he n
    have hbnd := delayed_energy_bound hO (hh n) (hk n) v (hu n)
    rw [hend,mul_comm] at hbnd
    have hEn := (le_div_iff₀ (show 0 < (t:ℝ) from ht)).mpr hbnd
    have hq : ‖q n‖ ≤ ‖v‖ := by
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact (norm_pow_le' _ (hk n)).trans (pow_le_one₀ (norm_nonneg _) (gridStep_norm_le ..))
    exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((ginForm.semigroup_bound _ _).trans hq)) hEn
  apply qc_bounded_limit u g hr hnorm
  intro x
  have hlim : Tendsto h atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    have hh := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_add_atTop_nat 1)).const_div_atTop (t:ℝ)
    simpa [Function.comp_def,h,N] using hh
  have hmem (w : Path Conf) : ∀ᶠ n in atTop, w ∈ A n ↔ w ∈ avoid O t := by
    by_cases h0 : w 0 ∈ O
    · filter_upwards [((w.continuous.continuousAt.tendsto).comp hlim) (hO.mem_nhds h0)] with n hn
      apply iff_of_false _ (fun ha => ha 0 bot_le h0)
      intro ha
      have := ha 0 (Nat.zero_le _)
      exact (show w (h n) ∉ O from by simpa [shift] using this) hn
    · have hfull n : dyadicAvoid O t (n+1) = ev 0 ⁻¹' Oᶜ ∩ A n := by
        change gridAvoid O (h n) (N n) = _
        conv_lhs => rw [← hkp n]
        exact gridAvoid_succ ..
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_dyadic_mem_iff hO t w)] with n hn
      rw [hfull] at hn
      simpa [ev,h0] using hn
  have hF : Measurable (fun w : Path Conf => f (w t)) := hf.comp (ContinuousMap.measurable_eval _)
  simp only [g,row,←integral_indicator (hA _),←integral_indicator (measurableSet_avoid hO t)]
  apply tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hF.indicator (hA n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    apply ae_of_all
    intro w
    by_cases hw : w ∈ A n <;> simp [hw,Real.norm_eq_abs,hb,(abs_nonneg _).trans (hb x)]
  · apply ae_of_all
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [hmem w] with n hn
    by_cases hw : w ∈ avoid O t
    · simp [hw,hn.mpr hw]
    · simp [hw,mt hn.mp hw]

open private stop past_stop from Ginibre.Dyn.OccurrenceSemigroup

private theorem past_avoid {O : Set Conf} (hO : IsOpen O) (s : ℝ≥0) :
    MeasurableSet[past s] (avoid O s) := by
  have he : avoid O s = stop s ⁻¹' avoid O s := by
    ext w
    change (∀ a ≤ s, w a ∉ O) ↔ ∀ a ≤ s, w (min a s) ∉ O
    exact ⟨fun hw a ha => by simpa only [min_eq_left ha] using hw a ha,
      fun hw a ha => by simpa only [min_eq_left ha] using hw a ha⟩
  rw [he]
  exact past_stop s (measurableSet_avoid hO s)

private theorem avoid_add (O : Set Conf) (s t : ℝ≥0) :
    avoid O (s+t) = avoid O s ∩ shift s ⁻¹' avoid O t := by
  ext w
  constructor
  · intro hw
    exact ⟨fun a ha => hw a (ha.trans (by simp)),fun a ha => hw (s+a) (by gcongr)⟩
  · rintro ⟨ha,hb⟩ b h
    by_cases hh : b ≤ s
    · exact ha b hh
    · have := hb (b-s) (tsub_le_iff_right.mpr (add_comm t s ▸ h))
      change w (s + (b-s)) ∉ O at this
      simpa only [add_tsub_cancel_of_le (le_of_not_ge hh)] using this

/-- Chapman–Kolmogorov for the actual surviving rows at every starting point. -/
theorem row_add {O : Set Conf} (hO : IsOpen O) (s t : ℝ≥0) {f : Conf → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Conf) :
    row O (s+t) f x = row O s (row O t f) x := by
  let m := (P x).restrict (avoid O s)
  let k := Kernel.const Unit (m.map (ev s))
  let F := (avoid O t).indicator (fun w : Path Conf => f (w t))
  have hev : Measurable (ev (X := Conf) s) := ContinuousMap.measurable_eval _
  have hm : Measurable F := (hf.comp (ContinuousMap.measurable_eval t)).indicator (measurableSet_avoid hO t)
  have he : (P ∘ₖ k) () = m.map (shift s) := by
    ext B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.const_apply,lintegral_map (P.measurable_coe hB) hev,
      Measure.map_apply (measurable_shift s) hB,Measure.restrict_apply ((measurable_shift s) hB),inter_comm]
    exact (P_markov x s (past_avoid hO s) hB).symm
  have hi : Integrable F ((P ∘ₖ k) ()) := by
    rw [he]
    have : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure ((P x).restrict _))
    apply Integrable.of_bound hm.aestronglyMeasurable C
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ avoid O t <;> simp [F,hw,Real.norm_eq_abs,hb,(abs_nonneg _).trans (hb x)]
  have hin y : row O t f y = ∫ w, F w ∂P y := (integral_indicator (measurableSet_avoid hO t)).symm
  calc
    _ = ∫ w, F (shift s w) ∂m := by
      unfold row
      rw [avoid_add,inter_comm,←Measure.restrict_restrict' (measurableSet_avoid hO s)]
      change (∫ w in shift s ⁻¹' avoid O t, f (w (s+t)) ∂m) = _
      rw [←integral_indicator ((measurable_shift s) (measurableSet_avoid hO t))]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change ((shift s ⁻¹' avoid O t).indicator _ w) = F (shift s w)
      by_cases h : shift s w ∈ avoid O t
      · rw [indicator_of_mem (show w ∈ shift s ⁻¹' avoid O t from h),show F (shift s w) = _ from indicator_of_mem h _]
        rfl
      · rw [indicator_of_notMem (show w ∉ shift s ⁻¹' avoid O t from h),show F (shift s w) = 0 from indicator_of_notMem h _]
    _ = ∫ w, F w ∂(P ∘ₖ k) () := by rw [he,integral_map (measurable_shift s).aemeasurable hm.aestronglyMeasurable]
    _ = _ := by
      rw [Kernel.integral_comp hi,Kernel.const_apply]
      simp_rw [←hin]
      rw [integral_map hev.aemeasurable (measurable_row hO t hf).aestronglyMeasurable]
      rfl

/-- Semigroup composition on the zero-extension realization, including time zero. -/
theorem killedOp_add {O : Set Conf} (hO : IsOpen O) (s t : ℝ≥0) :
    killedOp O hO (s+t) = killedOp O hO s * killedOp O hO t := by
  ext1 v
  have hd : Dense (Lp.simpleFunc ℝ 2 mu : Set V) := Lp.simpleFunc.dense (by simp)
  refine hd.induction ?_ (isClosed_eq (killedOp O hO (s+t)).continuous (killedOp O hO s * killedOp O hO t).continuous) v
  intro g hg
  let b : Lp.simpleFunc ℝ 2 mu := ⟨g,hg⟩
  let f := Lp.simpleFunc.toSimpleFunc b
  obtain ⟨C,hb⟩ := f.exists_forall_norm_le
  have hf := f.measurable
  have hfLp := MemLp.of_bound (μ := mu) (p := 2) hf.aestronglyMeasurable C (.of_forall hb)
  have he : hfLp.toLp f = g := Lp.ext (hfLp.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun b))
  rw [←he,mul_apply_eq_comp]
  have hrowLp := MemLp.of_bound (μ := mu) (p := 2) (measurable_row hO t hf).aestronglyMeasurable C
    (.of_forall (row_bound t hb))
  have he' : hrowLp.toLp _ = killedOp O hO t (hfLp.toLp f) :=
    Lp.ext (hrowLp.coeFn_toLp.trans (killedOp_row_ae hO _ hfLp).symm)
  rw [←he']
  apply Lp.ext
  have hh : row O (s+t) f =ᵐ[mu] row O s (row O t f) := ae_of_all _ (row_add hO s t hf hb)
  exact (killedOp_row_ae hO _ hfLp).trans (hh.trans (killedOp_row_ae hO _ hrowLp).symm)

/-- Infimum of forbidden visiting times, with infinity for an empty set. -/
def entry (O : Set Conf) (w : Path Conf) : ℝ≥0∞ :=
  sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' {s | w s ∈ O})

private def strictEvent (O : Set Conf) (t : ℝ≥0) : Set (Path Conf) :=
  {w | (t:ℝ≥0∞) < entry O w}

private theorem strict_iff {O : Set Conf} {t : ℝ≥0} {w : Path Conf} :
    w ∈ strictEvent O t ↔ ∃ r > t, w ∈ avoid O r := by
  constructor
  · intro hw
    obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hw
    refine ⟨r,ENNReal.coe_lt_coe.mp hr,fun s hs hO => ?_⟩
    have h : entry O w ≤ (s : ℝ≥0∞) := sInf_le ⟨s,hO,rfl⟩
    exact (not_lt_of_ge (ENNReal.coe_le_coe.mpr hs)) (hr'.trans_le h)
  · rintro ⟨r,hr,ha⟩
    apply (ENNReal.coe_lt_coe.mpr hr).trans_le
    apply le_sInf
    rintro _ ⟨s,hs,rfl⟩
    exact ENNReal.coe_le_coe.mpr (le_of_not_ge fun h => ha _ h hs)

private theorem strict_sub (O : Set Conf) (t : ℝ≥0) : strictEvent O t ⊆ avoid O t := by
  intro w hw
  obtain ⟨r,hr,ha⟩ := strict_iff.mp hw
  exact fun s hs => ha s (hs.trans hr.le)

private theorem strict_meas {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) :
    MeasurableSet (strictEvent O t) := by
  have he : strictEvent O t = ⋃ n : ℕ, avoid O (t+1/(n+1)) := by
    ext w
    rw [strict_iff,mem_iUnion]
    constructor
    · rintro ⟨r,hr,ha⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hr)
      exact ⟨n,fun s hs => ha s (hs.trans (by
        have h := add_le_add_right hn.le t
        simpa [add_comm,tsub_add_cancel_of_le hr.le,add_tsub_cancel_of_le hr.le] using h))⟩
    · rintro ⟨n,hn⟩
      exact ⟨_,lt_add_of_pos_right _ (by positivity),hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurableSet_avoid hO _

private def boundaryEvent (O : Set Conf) (t : ℝ≥0) := avoid O t \ strictEvent O t

private theorem boundary_meas {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) :
    MeasurableSet (boundaryEvent O t) := (measurableSet_avoid hO t).diff (strict_meas hO t)

/-- The ambiguity of a strict first-entry cutoff at a fixed positive time
has zero probability outside a polar set of starting points. -/
theorem cap_endpoint_ambiguity {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) :
    ginForm.cap {x | 0 < P x (avoid O t \ {w | (t:ℝ≥0∞) < entry O w})} = 0 := by
  have disj : Pairwise (fun a b : ℝ≥0 => Disjoint (boundaryEvent O a) (boundaryEvent O b)) := by
    suffices h : ∀ a b : ℝ≥0, a < b → Disjoint (boundaryEvent O a) (boundaryEvent O b) by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h' | h'
      · exact h a b h'
      · exact (h b a h').symm
    intro a b h
    exact disjoint_left.mpr fun w hw hw' => hw.2 (strict_iff.mpr ⟨b,h,hw'.1⟩)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := equilibrium) (boundary_meas hO) disj
  have he : ∃ r ∈ Ioo (0:ℝ) (t:ℝ), r ∉ (fun q : ℝ≥0 => (q:ℝ)) '' {q | 0 < equilibrium (boundaryEvent O q)} := by
    by_contra! hn
    have hnull := measure_mono_null hn ((hc.image _).measure_zero volume)
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hnull
    exact (not_le_of_gt (show 0 < (t:ℝ) from ht)) hnull
  obtain ⟨r,hr,hn⟩ := he
  let a : ℝ≥0 := ⟨r,hr.1.le⟩
  have ha : a < t := hr.2
  have hnul : equilibrium (boundaryEvent O a) = 0 := by
    by_contra! h
    exact hn ⟨a,pos_iff_ne_zero.mpr h,rfl⟩
  let q := t - a
  have heqt : q + a = t := tsub_add_cancel_of_le ha.le
  have htail : boundaryEvent O t ⊆ shift q ⁻¹' boundaryEvent O a := by
    intro w hw
    have hl := hw.1
    rw [←heqt,avoid_add] at hl
    refine ⟨hl.2,?_⟩
    intro hs
    obtain ⟨b,hb,hs'⟩ := strict_iff.mp hs
    apply hw.2
    refine strict_iff.mpr ⟨q+b,by rw [←heqt]; gcongr,?_⟩
    rw [avoid_add]
    exact ⟨hl.1,hs'⟩
  have hp := PolarPathEvent.cap_shift_pos_eq_zero ginForm ginForm_isDirichlet
    UnmarkedDiffusion.ginInf_unmarked_competitor (boundary_meas hO a) hnul (q := q) (tsub_pos_of_lt ha)
  exact le_antisymm ((ginForm.cap_mono (fun x hx => lt_of_lt_of_le hx (measure_mono htail))).trans hp.le) bot_le

/-- The literal strict first-entry row is also a global quasi-continuous version
of the same zero-extended killed operator, for each fixed positive time. -/
theorem strictRow_isQRep {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t)
    {f : Conf → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (hfLp : MemLp f 2 mu) :
    ginForm.IsQRep (killedOp O hO t (hfLp.toLp f))
      (fun x => ∫ w in {w | (t:ℝ≥0∞) < entry O w}, f (w t) ∂P x) := by
  apply ClosedForm.IsQRep.congr_of_cap_eq_zero ginForm ginForm_isDirichlet
    (cap_endpoint_ambiguity hO ht) (killedRow_isQRep hO ht hf hb hfLp)
  · change Measurable (fun x => ∫ w in strictEvent O t, f (w t) ∂P x)
    have hA := strict_meas hO t
    simpa only [integral_indicator hA,Function.comp_def] using
      (((hf.comp (ContinuousMap.measurable_eval t)).indicator hA).stronglyMeasurable.integral_kernel (κ := P)).measurable
  · intro x hx
    change ¬0 < P x (boundaryEvent O t) at hx
    have hn : P x (boundaryEvent O t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx)
    have he : avoid O t =ᵐ[P x] strictEvent O t := by
      have ha : ∀ᵐ w ∂P x, w ∉ boundaryEvent O t := ae_iff.mpr (by simpa using hn)
      filter_upwards [ha] with w hw
      exact propext ⟨fun h => by by_contra! h'; exact hw ⟨h,h'⟩,fun h => strict_sub O t h⟩
    exact congrArg (fun m : Measure (Path Conf) => ∫ w, f (w t) ∂m) (Measure.restrict_congr_set he)

/-- Literal restricted-measure pivot, represented on the same measurable space. -/
abbrev SheetL2 (K : Set Conf) := Lp ℝ 2 (mu.restrict K)

/-- Isometric extension by zero from the restricted law to equilibrium. -/
def zeroExtend {K : Set Conf} (hK : MeasurableSet K) (v : SheetL2 K) : V :=
  ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp v)).toLp (K.indicator (⇑v))

theorem norm_zeroExtend {K : Set Conf} (hK : MeasurableSet K) (v : SheetL2 K) :
    ‖zeroExtend hK v‖ = ‖v‖ := by
  rw [zeroExtend,Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hK,Lp.norm_def]

private def restrictValue (K : Set Conf) (v : V) : SheetL2 K := ((Lp.memLp v).restrict K).toLp v

theorem supported_zeroExtend {K : Set Conf} (hK : MeasurableSet K) (v : SheetL2 K) :
    SupportedOff Kᶜ (zeroExtend hK v) := by
  have h := ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp v)).coeFn_toLp
  filter_upwards [h] with x hx hxc using hx.trans (indicator_of_notMem hxc _)

private theorem restrictValue_zeroExtend {K : Set Conf} (hK : MeasurableSet K) (v : SheetL2 K) :
    restrictValue K (zeroExtend hK v) = v := by
  apply Lp.ext
  have h := ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp v)).coeFn_toLp
  filter_upwards [((Lp.memLp (zeroExtend hK v)).restrict K).coeFn_toLp,ae_restrict_of_ae h,ae_restrict_mem hK] with x ha hb hc
  exact ha.trans (hb.trans (indicator_of_mem hc _))

private theorem zeroExtend_restrictValue {K : Set Conf} (hK : MeasurableSet K) (v : V)
    (hz : SupportedOff Kᶜ v) : zeroExtend hK (restrictValue K v) = v := by
  apply Lp.ext
  have he := ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp (restrictValue K v))).coeFn_toLp
  filter_upwards [he,(ae_restrict_iff' hK).mp ((Lp.memLp v).restrict K).coeFn_toLp,hz] with x hx hr hz
  by_cases hm : x ∈ K
  · exact hx.trans ((indicator_of_mem hm _).trans (hr hm))
  · exact hx.trans ((indicator_of_notMem hm _).trans (hz hm).symm)

/-- The killed action in the literal restricted L² space. -/
def sheetOp {K : Set Conf} (hK : IsClosed K) (t : ℝ≥0) (v : SheetL2 K) : SheetL2 K :=
  restrictValue K (killedOp Kᶜ hK.isOpen_compl t (zeroExtend hK.measurableSet v))

/-- The restricted-space operator intertwines exactly with the ambient killed operator. -/
theorem sheetOp_intertwines {K : Set Conf} (hK : IsClosed K) (t : ℝ≥0) (v : SheetL2 K) :
    zeroExtend hK.measurableSet (sheetOp hK t v) =
      killedOp Kᶜ hK.isOpen_compl t (zeroExtend hK.measurableSet v) := by
  apply zeroExtend_restrictValue
  filter_upwards [killedOp_row hK.isOpen_compl t (zeroExtend hK.measurableSet v)] with x hx hm
  exact hx.trans (row_eq_zero_of_mem hK.isOpen_compl t _ hm)

theorem sheetOp_add {K : Set Conf} (hK : IsClosed K) (s t : ℝ≥0) (v : SheetL2 K) :
    sheetOp hK (s+t) v = sheetOp hK s (sheetOp hK t v) := by
  simp only [sheetOp,killedOp_add,mul_apply_eq_comp]
  rw [show zeroExtend hK.measurableSet (restrictValue K _) = _ from sheetOp_intertwines hK t v]

/-- The ordinary part on the sheet, expressed by quasi-everywhere vanishing of a representative. -/
theorem sheet_domain_iff {K : Set Conf} (hK : IsClosed K) (v : SheetL2 K) (C : ℝ) :
    KilledEnergyLE hK.isOpen_compl (zeroExtend hK.measurableSet v) C ↔
    ∃ u : FormSpace, ∃ g : Conf → ℝ, ginForm.incl u = zeroExtend hK.measurableSet v ∧
      ginForm.IsQRep (ginForm.incl u) g ∧ ginForm.cap {x | x ∉ K ∧ g x ≠ 0} = 0 ∧
      ginForm.energy u u ≤ C := by
  rw [killedEnergyLE_iff _ _ (supported_zeroExtend _ _)]
  constructor
  · rintro ⟨u,hu,hb⟩
    obtain ⟨g,hg⟩ := confQRep u
    exact ⟨u,g,hu,hg,(supportedOff_iff_cap hK.isOpen_compl hg).mp (hu ▸ supported_zeroExtend _ _),hb⟩
  · rintro ⟨u,g,hu,_,_,hb⟩
    exact ⟨u,hu,hb⟩

open private eventOp_grid_zero keep_eq_of_zero mask_bound from Ginibre.Dyn.DyadicSurvival

theorem killedOp_zero {O : Set Conf} (hO : IsOpen O) :
    killedOp O hO 0 = mask Oᶜ hO.measurableSet.compl := by
  have he : avoid O 0 = gridAvoid O 0 0 := by
    ext w
    simp [avoid,gridAvoid]
  unfold killedOp
  simpa only [he] using (show eventOp (gridAvoid O 0 0) _ 0 = mask Oᶜ hO.measurableSet.compl from eventOp_grid_zero hO.measurableSet 0)


private theorem norm_killed_all {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (v : V) :
    ‖killedOp O hO t v‖ ≤ ‖v‖ := by
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl|ht
  · rw [killedOp_zero]; exact mask_bound ..
  · exact norm_killed_le hO ht v

private theorem row_at_zero {O : Set Conf} (hO : IsOpen O) {f : Conf → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) {x : Conf} (hx : x ∉ O → x ∈ interior Oᶜ)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => row O (s n) f x) atTop (𝓝 (Oᶜ.indicator f x)) := by
  by_cases ho : x ∈ O
  · simpa only [row_eq_zero_of_mem hO _ f ho,indicator_of_notMem (notMem_compl_iff.mpr ho)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  rw [indicator_of_mem (show x ∈ Oᶜ from ho)]
  rw [show f x = ∫ _w : Path Conf, f x ∂P x by simp]
  simp only [row,←integral_indicator (measurableSet_avoid hO _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((hf.measurable.comp (ContinuousMap.measurable_eval _)).indicator (measurableSet_avoid hO _)).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ avoid O (s n) <;> simp [hw,Real.norm_eq_abs,hb,(abs_nonneg _).trans (hb x)]
  · filter_upwards [P_normal x] with w hw
    change w 0 = x at hw
    have hnb : (w ⁻¹' Oᶜ) ∈ 𝓝 0 := w.continuous.continuousAt (mem_interior_iff_mem_nhds.mp (hw.symm ▸ hx ho))
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnb
    have he : ∀ᶠ n in atTop, w ∈ avoid O (s n) := by
      filter_upwards [hs (Metric.ball_mem_nhds _ hε)] with n hn
      change s n ∈ Metric.ball 0 ε at hn
      intro r hr
      apply hsub
      simpa only [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg r.coe_nonneg] using
        (show (r:ℝ) < ε from (show (r:ℝ) ≤ s n from hr).trans_lt (by simpa only [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (s n).coe_nonneg] using hn))
    have hlim := (hf.continuousAt.tendsto.comp w.continuous.continuousAt.tendsto).comp hs
    rw [←hw]
    exact hlim.congr' (he.mono fun n hn => (indicator_of_mem hn _).symm)

/-- Strong continuity at zero on the entire sheet pivot whenever its boundary
is equilibrium-null. On an arbitrary closed set this condition is substantive. -/
theorem killedOp_tendsto_zero {O : Set Conf} (hO : IsOpen O)
    (hreg : ∀ᵐ x ∂mu, x ∉ O → x ∈ interior Oᶜ) (v : V) :
    Tendsto (fun t => killedOp O hO t v) (𝓝 0) (𝓝 (mask Oᶜ hO.measurableSet.compl v)) := by
  let M := mask Oᶜ hO.measurableSet.compl (m := mu)
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  have htest (b : ConfQuasiRegular.boundedCore) :
      let w := ginForm.incl (ConfQuasiRegular.boundedEmbed b)
      Tendsto (fun n => killedOp O hO (s n) w) atTop (𝓝 (M w)) := by
    let f := b.val
    have hf : Continuous f := ConfQuasiRegular.continuous_of_mem_boundedCore b.property
    obtain ⟨C,hC⟩ := b.property.2
    have hfLp : MemLp f 2 mu := b.property.1.2.1
    let w := ginForm.incl (ConfQuasiRegular.boundedEmbed b)
    have hw : w = hfLp.toLp f := Lp.ext ((ConfQuasiRegular.boundedEmbed_value_ae b).trans hfLp.coeFn_toLp.symm)
    let g n := row O (s n) f
    have hg n : MemLp (g n) 2 mu := MemLp.of_bound (measurable_row hO _ hf.measurable).aestronglyMeasurable C
      (.of_forall (row_bound _ hC))
    have hsame n : killedOp O hO (s n) w = (hg n).toLp _ := by
      rw [hw]; exact Lp.ext ((killedOp_row_ae hO _ hfLp).trans (hg n).coeFn_toLp.symm)
    have hS := hfLp.indicator hO.measurableSet.compl
    have hM : M w = hS.toLp _ := by
      apply Lp.ext
      exact (mask_ae _ _ w).trans (((ConfQuasiRegular.boundedEmbed_value_ae b).indicator).trans hS.coeFn_toLp.symm)
    change Tendsto (fun n => killedOp O hO (s n) w) atTop (𝓝 (M w))
    simp_rw [hsame,hM]
    refine Ginibre.Static.tendsto_toLp_of_dominated hg hS (memLp_const (μ := mu) (2*C)) ?_
      (hreg.mono fun x hx => row_at_zero hO hf hC hx hs)
    intro n
    refine ae_of_all _ fun x => ?_
    have h2 : |Oᶜ.indicator f x| ≤ C := by
      by_cases hx : x ∈ Oᶜ
      · rw [indicator_of_mem hx]; exact hC x
      · rw [indicator_of_notMem hx,abs_zero]; exact (abs_nonneg _).trans (hC x)
    exact (norm_sub_le _ _).trans (by
      simp only [Real.norm_eq_abs]
      linarith [row_bound (s n) (O := O) hC x,le_abs_self (2*C)])
  have hd : DenseRange (ginForm.incl ∘ ConfQuasiRegular.boundedEmbed) :=
    ginForm.dense.comp ConfQuasiRegular.denseRange_boundedEmbed ginForm.incl.continuous
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp hd v (ε/3) (by positivity)
  let w := ginForm.incl (ConfQuasiRegular.boundedEmbed b)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (htest b) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hv : dist v w < ε/3 := hb
  have hLip (T : V →L[ℝ] V) (h : ∀ y, ‖T y‖ ≤ ‖y‖) : dist (T v) (T w) ≤ dist v w := by
    simpa only [dist_eq_norm,map_sub] using h (v-w)
  have h1 := hLip (killedOp O hO (s n)) (norm_killed_all hO _)
  have h2 := hLip M (fun _ => mask_bound ..)
  change dist (killedOp O hO (s n) v) (M v) < ε
  have hmid := hN n hn
  change dist (killedOp O hO (s n) w) (M w) < ε/3 at hmid
  linarith [dist_triangle (killedOp O hO (s n) v) (killedOp O hO (s n) w) (M v),
    dist_triangle_right (killedOp O hO (s n) w) (M v) (M w)]

/-- The closed separation sheet retains an atom in the smaller closed disk and
at most one in the larger open disk. -/
def isolationSheet (a : ℂ) (r R : ℝ) : Set Conf :=
  {x | 1 ≤ x.toMeasure (Metric.closedBall a r) ∧ x.toMeasure (Metric.ball a R) ≤ 1}

open private isOpen_compact_count_lt from Ginibre.Dyn.AtomBranches

theorem isClosed_isolationSheet (a : ℂ) (r R : ℝ) : IsClosed (isolationSheet a r R) := by
  have h := (isOpen_compact_count_lt (isCompact_closedBall a r) 1).isClosed_compl
  simp only [Nat.cast_one,compl_ofPred,not_lt] at h
  exact h.inter ((ConfSpace.lowerSemicontinuous_count_open Metric.isOpen_ball).isClosed_preimage 1)

theorem isolationSheet_ae_interior (a : ℂ) (r R : ℝ) :
    ∀ᵐ x ∂mu, x ∈ isolationSheet a r R → x ∈ interior (isolationSheet a r R) := by
  have hnull (s : ℝ) : ∀ᵐ x ∂mu, x.toMeasure (Metric.sphere a s) = 0 :=
    GinibreLimit.Moments.ae_sphere_null_of_tendsto (s := id) GinibreLimit.unmarked_tendsto a s
  filter_upwards [hnull r,hnull R] with x hr hR hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ConfSpace.eventually_count_eq x Metric.ball_subset_closedBall subset_rfl Metric.isClosed_closedBall.measurableSet hr,
    ConfSpace.eventually_count_eq x subset_rfl Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet hR] with y hy hy'
  exact ⟨hy.symm ▸ hx.1,hy'.symm ▸ hx.2⟩

/-- Strong continuity at zero specialized to the Ginibre isolation sheet,
with no boundary-nullity or density assumption. -/
theorem isolationSheet_strong_zero (a : ℂ) (r R : ℝ) (v : SheetL2 (isolationSheet a r R)) :
    let hk := isClosed_isolationSheet a r R
    Tendsto (fun t => zeroExtend hk.measurableSet (sheetOp hk t v))
      (𝓝 0) (𝓝 (zeroExtend hk.measurableSet v)) := by
  let K := isolationSheet a r R
  let hk := isClosed_isolationSheet a r R
  simp only [sheetOp_intertwines]
  have hs := supported_zeroExtend hk.measurableSet v
  have h := killedOp_tendsto_zero hk.isOpen_compl (by simpa only [compl_compl,notMem_compl_iff] using isolationSheet_ae_interior a r R)
    (zeroExtend hk.measurableSet v)
  rwa [keep_eq_of_zero hk.isOpen_compl.measurableSet hs] at h

/-- A bounded Borel test is taken directly in the restricted pivot.
Both prescriptions for survival represent its actual output. -/
theorem sheetOp_rows {K : Set Conf} (hK : IsClosed K) {t : ℝ≥0} (ht : 0 < t)
    (f : Conf → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (h : MemLp f 2 (mu.restrict K)) :
    let v := zeroExtend hK.measurableSet (sheetOp hK t (h.toLp f))
    ginForm.IsQRep v (row Kᶜ t f) ∧
      ginForm.IsQRep v (fun x => ∫ w in {w | (t:ℝ≥0∞) < entry Kᶜ w}, f (w t) ∂P x) := by
  have hfLp := MemLp.of_bound (p := 2) (μ := mu) hf.aestronglyMeasurable C (.of_forall hb)
  have hm := (memLp_indicator_iff_restrict hK.measurableSet).mpr h
  have he : zeroExtend hK.measurableSet (h.toLp f) = hm.toLp (K.indicator f) := by
    apply Lp.ext
    have hz := ((memLp_indicator_iff_restrict hK.measurableSet).mpr (Lp.memLp (h.toLp f))).coeFn_toLp
    filter_upwards [hz,hm.coeFn_toLp,(ae_restrict_iff' hK.measurableSet).mp h.coeFn_toLp] with x hx hx' hl
    unfold zeroExtend
    rw [hx,hx']
    by_cases hk : x ∈ K
    · simpa only [indicator_of_mem hk] using hl hk
    · simp [hk]
  have hsame : killedOp Kᶜ hK.isOpen_compl t (hm.toLp _) = killedOp Kᶜ hK.isOpen_compl t (hfLp.toLp _) := by
    apply Lp.ext
    filter_upwards [killedOp_row_ae hK.isOpen_compl t hm,killedOp_row_ae hK.isOpen_compl t hfLp] with x hx hy
    rw [hx,hy]
    apply setIntegral_congr_fun (measurableSet_avoid hK.isOpen_compl t)
    intro w hw
    exact indicator_of_mem (notMem_compl_iff.mp (hw t le_rfl)) _
  dsimp only
  rw [sheetOp_intertwines,he,hsame]
  exact ⟨killedRow_isQRep hK.isOpen_compl ht hf hb hfLp,strictRow_isQRep hK.isOpen_compl ht hf hb hfLp⟩

/-- Zero extension identifies the restricted pivot isometrically with its image. -/
theorem isometry_zeroExtend {K : Set Conf} (hK : MeasurableSet K) : Isometry (zeroExtend hK) := by
  apply Isometry.of_dist_eq
  intro u v
  have hsub : zeroExtend hK (u-v) = zeroExtend hK u - zeroExtend hK v := by
    apply Lp.ext
    have he (w : SheetL2 K) : (zeroExtend hK w : Conf → ℝ) =ᵐ[mu] K.indicator (⇑w) :=
      ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp w)).coeFn_toLp
    filter_upwards [he (u-v),he u,he v,Lp.coeFn_sub (zeroExtend hK u) (zeroExtend hK v),
      (ae_restrict_iff' hK).mp (Lp.coeFn_sub u v)] with x h h₁ h₂ h₃ hs
    rw [h,h₃,Pi.sub_apply,h₁,h₂]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx,Pi.sub_apply] using hs hx
    · simp only [indicator_of_notMem hx,sub_zero]
  rw [dist_eq_norm,dist_eq_norm,←hsub,norm_zeroExtend]

theorem sheetOp_zero {K : Set Conf} (hK : IsClosed K) (v : SheetL2 K) :
    sheetOp hK 0 v = v := by
  apply (isometry_zeroExtend hK.measurableSet).injective
  rw [sheetOp_intertwines,killedOp_zero]
  exact keep_eq_of_zero hK.isOpen_compl.measurableSet (supported_zeroExtend _ _)

private theorem sheet_contraction {K : Set Conf} (hK : IsClosed K) (s : ℝ≥0) (u v : SheetL2 K) :
    dist (sheetOp hK s u) (sheetOp hK s v) ≤ dist u v := by
  let i := zeroExtend hK.measurableSet
  have he (u v : SheetL2 K) : dist (i u) (i v) = dist u v := (isometry_zeroExtend _).dist_eq _ _
  rw [←he (sheetOp hK s u),←he u v]
  simp only [i,sheetOp_intertwines,dist_eq_norm,←map_sub]
  exact norm_killed_all _ _ _

/-- The surviving operators form a strongly continuous semigroup on the actual
restricted L² of each Ginibre sheet, including its initial time. -/
theorem isolationSheet_continuous (a : ℂ) (r R : ℝ) (v : SheetL2 (isolationSheet a r R)) :
    Continuous (fun t => sheetOp (isClosed_isolationSheet a r R) t v) := by
  let K := isolationSheet a r R
  let hK := isClosed_isolationSheet a r R
  have h0 : Tendsto (fun s => sheetOp hK s v) (𝓝 0) (𝓝 v) :=
    (isometry_zeroExtend hK.measurableSet).isEmbedding.tendsto_nhds_iff.mpr
      (isolationSheet_strong_zero a r R v)
  apply continuous_iff_continuousAt.mpr
  intro s
  let d (t : ℝ≥0) := (t-s)+(s-t)
  have hd : Tendsto d (𝓝 s) (𝓝 0) := by
    have h : Continuous d := (continuous_id.sub continuous_const).add (continuous_const.sub continuous_id)
    simpa [d] using h.tendsto s
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp (h0.comp hd))
  intro t
  change dist (sheetOp hK t v) (sheetOp hK s v) ≤ dist (sheetOp hK (d t) v) v
  rcases le_total s t with h|h
  · have he : t = s + (t-s) := (add_tsub_cancel_of_le h).symm
    simp only [d,tsub_eq_zero_of_le h,add_zero]
    conv_lhs => lhs; rw [he,sheetOp_add]
    exact sheet_contraction hK _ _ _
  · have he : s = t + (s-t) := (add_tsub_cancel_of_le h).symm
    simp only [d,tsub_eq_zero_of_le h,zero_add]
    rw [dist_comm (sheetOp hK t v)]
    conv_lhs => lhs; rw [he,sheetOp_add]
    exact sheet_contraction hK _ _ _

end Ginibre.Dyn.KilledRows
