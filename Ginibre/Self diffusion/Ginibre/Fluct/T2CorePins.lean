import Ginibre.Fluct.CompactWiener
import Ginibre.Dyn.FullEnvironmentEndpoint

/-! The physical laws, closed forms and derivative slots used by the T2
Fourier interface. The lineage theorem refers to the existing coupled path
kernel and the counted, centered Palm root law. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace ComplexInnerProductSpace Topology
open Ginibre.ConfSpace

namespace Core
abbrev RF := Ginibre.Dyn.RelativeForm.relativeForm
abbrev JF := Ginibre.Dyn.CoupledForm.coupledForm
abbrev ν := GinibrePalm.palmLaw
abbrev μ : Measure Conf := GinibreLimit.ginInf
abbrev νs := GinInst.νs
abbrev tag := Ginibre.Dyn.CoupledCoordinates.tagMeasure
abbrev M := Ginibre.Dyn.CoupledCoordinates.M
abbrev Ms := Ginibre.Dyn.CoupledCoordinates.Ms
abbrev baseLaw := Ginibre.Dyn.RootLaw.rootLaw
abbrev JP := Ginibre.Dyn.JointCovariance.JointPath
abbrev rootKernel := Ginibre.Dyn.JointCovariance.rootKernel
abbrev Pxy := Ginibre.Dyn.JointCoupledIdentification.Pxy
abbrev envKernel := Ginibre.Dyn.RelativeDomainProjection.envKernel
abbrev X := Ginibre.Dyn.RootedSDE.X
abbrev Y := Ginibre.Dyn.RootedSDE.Y
abbrev D := Ginibre.Dyn.RelativeForm.RelDom
abbrev JD := Ginibre.Dyn.CoupledForm.FormSpace
abbrev common := Ginibre.Dyn.RelativeForm.commonDer
abbrev occ := Ginibre.Dyn.RelativeForm.occDer
abbrev force := Ginibre.Dyn.RelativeForm.forceLp
abbrev d := Ginibre.Static.DS0.dCoef
end Core

open Ginibre.Fluct.T2.Core

def disp (t : ℝ≥0) (w : JP) : ℂ := X t w - X 0 w
def dir (e : ℂ) (t : ℝ≥0) (w : JP) : ℝ := inner ℝ e (disp t w)
def msd (t : ℝ≥0) : ℝ := ∫ w, ‖disp t w‖ ^ 2 ∂baseLaw
def scaledLaw (T : ℝ) : Measure ℂ :=
  baseLaw.map (fun w => (Real.sqrt T)⁻¹ • disp T.toNNReal w)
def scaledDirLaw (e : ℂ) (T : ℝ) : Measure ℝ := (scaledLaw T).map (inner ℝ e)

abbrev CV := Lp ℂ 2 ν
abbrev CD := WithLp 2 (D × D)
abbrev Grad := EuclideanSpace ℂ (Fin 2)

def valueC (u : CD) (η : Conf) : ℂ :=
  (RF.incl u.ofLp.1 η : ℂ) + Complex.I * (RF.incl u.ofLp.2 η : ℂ)

def packGrad (a b : ℂ) : Grad :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then (a.re : ℂ) + Complex.I * b.re else (a.im : ℂ) + Complex.I * b.im)

def freqShift (k f : ℂ) : Grad :=
  WithLp.toLp 2 (fun i : Fin 2 => Complex.I * (if i = 0 then (k.re : ℂ) else k.im) * f)

def tagC (k : ℂ) (u : CD) (η : Conf) : Grad :=
  freqShift k (valueC u η) - packGrad (common u.ofLp.1 η) (common u.ofLp.2 η)

def occC (u : CD) (p : Conf × ℂ) : Grad := packGrad (occ u.ofLp.1 p) (occ u.ofLp.2 p)

/-- The sesquilinear fibre convention has a conjugate-linear first slot. -/
def fibreEnergy (k : ℂ) (u v : CD) : ℂ :=
  (1 / 2 : ℂ) * ((∫ η, inner ℂ (tagC k u η) (tagC k v η) ∂ν) +
    ∫ p, inner ℂ (occC u p) (occC v p) ∂νs)

def oneC : CV := Lp.const 2 ν (1 : ℂ)
abbrev embed {A : Type*} [MeasurableSpace A] (m : Measure A) :=
  Ginibre.Dirichlet.BoundedResolventSpectrum.embed m
abbrev complexify {A : Type*} [MeasurableSpace A] (m : Measure A) :=
  Ginibre.Dirichlet.BoundedResolventSpectrum.complexify m

def inclC (u : CD) : CV := embed ν (RF.incl u.ofLp.1) + Complex.I • embed ν (RF.incl u.ofLp.2)

def pointAssoc (p : ℂ × (Conf × ℂ)) : (ℂ × Conf) × ℂ :=
  ((p.1,p.2.1),p.2.2)

def RawJointTriple (f : Lp ℂ 2 M) (b : Lp Grad 2 M)
    (z : Lp Grad 2 (tag.prod νs)) : Prop :=
  ∃ u v : JD,
    (∀ᵐ p ∂M, f p = (JF.incl u p : ℂ) + Complex.I * (JF.incl v p : ℂ)) ∧
    (∀ᵐ p ∂M, b p = packGrad (Ginibre.Dyn.CoupledForm.tagDer u p)
      (Ginibre.Dyn.CoupledForm.tagDer v p)) ∧
    (∀ᵐ p ∂tag.prod νs, z p = packGrad (Ginibre.Dyn.CoupledForm.otherDer u (pointAssoc p))
      (Ginibre.Dyn.CoupledForm.otherDer v (pointAssoc p)))

def angular (ξ : ℂ) : ℂ := (2 * Real.pi) • ξ

def F1CoreLineage : Prop :=
  Ginibre.Dyn.CoupledForm.analyticTarget ∧
  Ginibre.Dyn.JointCoupledIdentification.pathTarget ∧
  Ginibre.Dyn.JointCovariance.D3 ∧ Ginibre.Dyn.RootLaw.D4 ∧
  Ginibre.Dyn.FullEnvironmentEndpoint.D2c

def phase (k z : ℂ) : ℂ := Complex.exp ((inner ℝ k z : ℂ) * Complex.I)

/-- The one-time T2 observables use the same rooted law as the compact-path interface. -/
theorem baseLaw_eq_root : baseLaw = Ginibre.Fluct.root := rfl

/-- The unit-window construction yields the stationary-Palm probability used in T2. -/
theorem baseLaw_eq_countedUnitBall :
    baseLaw = Ginibre.Dyn.RootLaw.countedWindow (Metric.ball (0 : ℂ) 1) :=
  Ginibre.Dyn.FullEnvironmentEndpoint.ginInf_environmentIdentification.1.symm

/-- The inverse product associator places the occurrence slot in its coupled carrier. -/
theorem measurePreserving_pointAssoc : MeasurePreserving pointAssoc (tag.prod νs) Ms := by
  let e : ((ℂ × Conf) × ℂ) ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e Ms (tag.prod νs) :=
    ⟨e.measurable, Ginibre.Dyn.CoupledCoordinates.map_pointed_assoc⟩
  exact MeasurePreserving.symm e he

/-- The coupled form, coupled kernel, Palm rooting and ordinary relative
environment semigroup are pinned by the closed dynamical endpoints. -/
theorem ginInf_f1CoreLineage : F1CoreLineage :=
  ⟨Ginibre.Dyn.RootedEndpoints.ginInf_coupledIdentification.1,
    Ginibre.Dyn.RootedEndpoints.ginInf_coupledIdentification.2,
    Ginibre.Dyn.RootedEndpoints.ginInf_jointTranslationCovariance,
    Ginibre.Dyn.RootedEndpoints.ginInf_rootLaw,
    Ginibre.Dyn.FullEnvironmentEndpoint.ginInf_environmentIdentification⟩

end Ginibre.Fluct.T2
