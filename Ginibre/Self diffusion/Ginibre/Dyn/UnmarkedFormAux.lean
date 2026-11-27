import Ginibre.Dyn.UnmarkedForm

/-! Public constant, energy and domain adapters for the ordinary unmarked form. -/

namespace Ginibre.Dyn.UnmarkedFormAux

open Filter MeasureTheory
open Ginibre.ConfSpace Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm
open scoped ENNReal ContDiff

noncomputable section

theorem particleGrad_one : particleGrad (1 : Conf → ℝ) = 0 := by
  funext p
  exact gradient_fun_const _ _

/-- The constant one belongs to the raw core of the probability law. -/
theorem one_mem_D0 : (1 : Conf → ℝ) ∈ D0 mu := by
  refine ⟨⟨measurable_const, ⟨1, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩,
    memLp_const 1, ?_⟩
  rw [particleGrad_one]
  exact MemLp.zero

def oneCore : D0Subtype mu := ⟨1, one_mem_D0⟩

@[simp] theorem coe_oneCore : (oneCore : Conf → ℝ) = 1 := rfl

@[simp] theorem value_oneCore : value oneCore = oneV := rfl

@[simp] theorem gradClass_oneCore : gradClass oneCore = 0 := by
  apply Lp.ext
  have h : particleGrad oneCore.val = 0 := particleGrad_one
  exact (MemLp.coeFn_toLp oneCore.property.2.2).trans
    ((EventuallyEq.of_eq h).trans (Lp.coeFn_zero _ _ _).symm)

theorem E_nonneg (u : FormSpace) : 0 ≤ E u u := by
  rw [E_apply]
  exact mul_nonneg (by norm_num) real_inner_self_nonneg

theorem E_symm (u v : FormSpace) : E u v = E v u := by
  simp only [E_apply, real_inner_comm (grad u) (grad v)]

@[simp] theorem E_add_left (u v w : FormSpace) : E (u + v) w = E u w + E v w := by
  simp only [map_add, LinearMap.add_apply]

@[simp] theorem E_add_right (u v w : FormSpace) : E u (v + w) = E u v + E u w :=
  (E u).map_add v w

@[simp] theorem E_smul_left (c : ℝ) (u v : FormSpace) : E (c • u) v = c * E u v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

@[simp] theorem E_smul_right (c : ℝ) (u v : FormSpace) : E u (c • v) = c * E u v :=
  (E u).map_smul c v

/-- The inner-product field of the closed form on the Hilbert realization. -/
theorem graph_inner (u v : FormSpace) : inner ℝ u v = inner ℝ (i u) (i v) + E u v :=
  (E1_eq_inner u v).symm

/-- Identify the partial-operator domain algebraically with its Hilbert realization. -/
def domainEquiv : D ≃ₗ[ℝ] FormSpace where
  toFun := ofDomain
  invFun := toDomain
  left_inv := toDomain_ofDomain
  right_inv := ofDomain_toDomain
  map_add' u v := by
    apply form_ext
    · rw [i_ofDomain, map_add, i_ofDomain, i_ofDomain]
      rfl
    · rw [grad_ofDomain, map_add, grad_ofDomain, grad_ofDomain, T.map_add]
  map_smul' c u := by
    apply form_ext
    · rw [i_ofDomain, map_smul, i_ofDomain]
      rfl
    · rw [grad_ofDomain, map_smul, grad_ofDomain, T.map_smul]
      rfl

@[simp] theorem domainEquiv_apply (u : D) : domainEquiv u = ofDomain u := rfl

@[simp] theorem domainEquiv_symm_apply (u : FormSpace) : domainEquiv.symm u = toDomain u := rfl

@[simp] theorem i_domainEquiv (u : D) : i (domainEquiv u) = (u : V) := i_ofDomain u

@[simp] theorem grad_domainEquiv (u : D) : grad (domainEquiv u) = T u := grad_ofDomain u

@[simp] theorem coe_domainEquiv_symm (u : FormSpace) :
    (domainEquiv.symm u : V) = i u := coe_toDomain u

@[simp] theorem T_domainEquiv_symm (u : FormSpace) :
    T (domainEquiv.symm u) = grad u := T_toDomain u

theorem E_apply_domainEquiv (u v : D) :
    E (domainEquiv u) (domainEquiv v) = (1 / 2 : ℝ) * inner ℝ (T u) (T v) :=
  E_ofDomain u v

/-- A specified representative of the constant one in the form domain. -/
def oneD : FormSpace := coreEmbed oneCore

@[simp] theorem i_oneD : i oneD = oneV :=
  (i_coreEmbed oneCore).trans value_oneCore

@[simp] theorem grad_oneD : grad oneD = 0 :=
  (grad_coreEmbed oneCore).trans gradClass_oneCore

@[simp] theorem E_one_left (u : FormSpace) : E oneD u = 0 := by
  rw [E_apply, grad_oneD, inner_zero_left, mul_zero]

@[simp] theorem E_one_right (u : FormSpace) : E u oneD = 0 :=
  (E_symm u oneD).trans (E_one_left u)

end
end Ginibre.Dyn.UnmarkedFormAux
