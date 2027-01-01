/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Weak entropy solutions of a non-isothermal Cahn–Hilliard tumour model

Global existence of weak entropy solutions of the non-isothermal Cahn–Hilliard system for a tumour
in a smooth bounded domain of `ℝ³`: a phase field `φ` with chemical potential `μ`, the absolute
temperature `θ` and a nutrient `σ`, with homogeneous Neumann conditions. The temperature equation is
replaced by the entropy production inequality for `log θ + φ`. (The frozen `dualValue` map acts
as an embedding on open domains `Ω`, which `exists_weakEntropySolution` assumes.)

## Main definitions

* `WantedExt.Biology.WeakEntropyTumorWanted.H1`: the space `H¹(Ω)` as the graph of the weak
  gradient.
* `WantedExt.Biology.WeakEntropyTumorWanted.SobolevField`: a space-time field with weak spatial
  derivatives and `H¹(Ω)` lifts.
* `WantedExt.Biology.WeakEntropyTumorWanted.WeakBalance`,
  `WantedExt.Biology.WeakEntropyTumorWanted.WeakChemicalPotential`,
  `WantedExt.Biology.WeakEntropyTumorWanted.EntropyInequality`: the weak equations and the entropy
  inequality.
* `WantedExt.Biology.WeakEntropyTumorWanted.IsWeakEntropySolution`: weak entropy solutions.

## Main results

* `WantedExt.Biology.WeakEntropyTumorWanted.exists_weakEntropySolution`: a weak entropy solution
  exists on every time interval `(0, T)`.

## Proof

The system is discretised implicitly in time. In each step the temperature solves the nonlinear
resolvent equation `θ - τ div ((1 + θ ^ q) ∇θ) = Θ`, the phase field solves a convex minimisation
problem that contains the internal energy `∫ θ exp (-R (φ - φ₋))` at constant entropy, where `R` is
the smoothing operator `(1 - ε Δ)⁻¹`, and the new temperature `Θ` is `θ exp (-R (φ - φ₋))` plus the
truncated heat source `τ |∇μ|² / (1 + ε |∇μ|²)`. The total energy and the entropy `log Θ + R φ`
then satisfy inequalities in every step, which give uniform bounds; the connected components of the
domain are treated by a Poincaré inequality modulo functions with zero gradient. The entropy tested
with a nonnegative function is, up to a term of bounded variation, monotone in time, and this gives
strong convergence of `log θ`. Weak lower semicontinuity gives the entropy inequality in the limit.
Continuity of `φ` in `H¹(Ω)` and of `σ` in `L²(Ω)` follows from the continuity of the energy along
the solution, and `φ ∈ L²(0,T; H²(Ω))` from the regularity theory of the Neumann problem.

## References

* Erica Ipocoana, "On a non-isothermal Cahn-Hilliard model for tumor growth", arXiv:2102.13615
  (2021), Section 2 (derivation and constitutive relations), system (3.1)–(3.4), assumptions of
  Section 3.2, Definition 3.1 and Theorem 3.1, <https://doi.org/10.48550/arXiv.2102.13615>.
-/

@[expose] public section

namespace WantedExt.Biology.WeakEntropyTumorWanted

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Physical space, the Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Lebesgue measure on the spatial domain. -/
noncomputable def spatialMeasure (Ω : Set Space) : Measure Space := volume.restrict Ω

/-- Lebesgue measure on the open time interval. -/
noncomputable def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- Space-time Lebesgue measure. -/
noncomputable def cylinderMeasure (Ω : Set Space) (T : ℝ) : Measure (ℝ × Space) :=
  (timeMeasure T).prod (spatialMeasure Ω)

/-- A smooth boundary has local smooth charts taking the domain to a half-space. -/
def HasSmoothBoundary (Ω : Set Space) : Prop :=
  ∀ x ∈ frontier Ω, ∃ e : OpenPartialHomeomorph Space Space,
    x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (e x) 0 = 0 ∧ ∀ y ∈ e.source, y ∈ Ω ↔ 0 < (e y) 0

/-- Coordinate derivative of a smooth spatial function. -/
noncomputable def spatialDeriv (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The spatial `L²` space. -/
noncomputable abbrev SpatialL2 (Ω : Set Space) := Lp ℝ 2 (spatialMeasure Ω)

/-- Values and their three first derivatives, with the product norm. -/
noncomputable abbrev GradientGraph (Ω : Set Space) :=
  SpatialL2 Ω × (Fin 3 → SpatialL2 Ω)

/-- The continuous linear functional `(u, g) ↦ ∫ u · df + ∫ gᵢ · f` on the gradient graph; for
`df = ∂ᵢf` its kernel is the weak derivative identity `∫ u ∂ᵢf + ∫ (∂ᵢu) f = 0`. -/
noncomputable def derivativeTest (Ω : Set Space) (i : Fin 3)
    (f df : SpatialL2 Ω) : GradientGraph Ω →L[ℝ] ℝ :=
  (innerSL ℝ df).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ f).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ _ _))

/-- The graph of the weak gradient on `Ω`, defined by `∫ u ∂ᵢf + ∫ (∂ᵢu) f = 0`
for smooth compactly supported spatial tests. No boundary trace is imposed. -/
noncomputable def sobolevGraph (Ω : Set Space) : Submodule ℝ (GradientGraph Ω) :=
  ⨅ (f : Space → ℝ) (_ : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω)
    (hf : MemLp f 2 (spatialMeasure Ω)) (i : Fin 3)
    (hdf : MemLp (spatialDeriv i f) 2 (spatialMeasure Ω)),
    (derivativeTest Ω i (hf.toLp f) (hdf.toLp (spatialDeriv i f))).toLinearMap.ker

/-- Domain-relative `H¹`, realized as the graph of the weak gradient in a product of `L²`s. -/
noncomputable abbrev H1 (Ω : Set Space) := ↥(sobolevGraph Ω)

/-- The value component of a Sobolev graph. -/
noncomputable def valueMap (Ω : Set Space) : H1 Ω →L[ℝ] SpatialL2 Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (sobolevGraph Ω).subtypeL

/-- The embedding of `H¹` in its continuous dual through the `L²` pairing. -/
noncomputable def dualValue (Ω : Set Space) (u : H1 Ω) : H1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (valueMap Ω u)).comp (valueMap Ω)

/-- A measurable space-time field, together with its weak spatial derivatives and an
`H¹` lift at almost every time. Slice-wise equality avoids any requirement on the
joint measurability of the chosen representatives of `Lp` equivalence classes. -/
structure SobolevField (Ω : Set Space) (T : ℝ) where
  value : ℝ × Space → ℝ
  gradient : Fin 3 → ℝ × Space → ℝ
  lift : ℝ → H1 Ω
  value_measurable : AEStronglyMeasurable value (cylinderMeasure Ω T)
  gradient_measurable : ∀ i, AEStronglyMeasurable (gradient i) (cylinderMeasure Ω T)
  value_lift : ∀ᵐ t ∂timeMeasure T,
    (fun x => value (t, x)) =ᵐ[spatialMeasure Ω] (valueMap Ω (lift t))
  gradient_lift : ∀ i, ∀ᵐ t ∂timeMeasure T,
    (fun x => gradient i (t, x)) =ᵐ[spatialMeasure Ω] ((lift t).val.snd i)

/-- Mixed `Lᵃ(0,T; Lᵇ(Ω))` membership. Slice membership guards the totalized
real-valued norm against infinite spatial norms. -/
def MixedLp (Ω : Set Space) (T : ℝ) (a b : ℝ≥0∞) (u : ℝ × Space → ℝ) : Prop :=
  AEStronglyMeasurable u (cylinderMeasure Ω T) ∧
    (∀ᵐ t ∂timeMeasure T, MemLp (fun x => u (t, x)) b (spatialMeasure Ω)) ∧
    MemLp (fun t => (eLpNorm (fun x => u (t, x)) b (spatialMeasure Ω)).toReal)
      a (timeMeasure T)

/-- `L²(0,T; H²(Ω))`: the value and each of its first weak derivatives have
square-integrable `H¹` lifts. -/
def InL2H2 (Ω : Set Space) (T : ℝ) (u : ℝ → H1 Ω) : Prop :=
  MemLp u 2 (timeMeasure T) ∧ ∃ d : Fin 3 → ℝ → H1 Ω,
    ∀ i, MemLp (d i) 2 (timeMeasure T) ∧
      ∀ᵐ t ∂timeMeasure T, valueMap Ω (d i t) = (u t).val.snd i

/-- `H¹(0,T; (H¹(Ω))')`, with a strongly measurable square-integrable dual-valued
weak time derivative. The identities are tested against every fixed `H¹` vector. -/
def InH1Dual (Ω : Set Space) (T : ℝ) (u : ℝ → H1 Ω) : Prop :=
  MemLp (fun t => dualValue Ω (u t)) 2 (timeMeasure T) ∧
    ∃ d : ℝ → (H1 Ω →L[ℝ] ℝ), MemLp d 2 (timeMeasure T) ∧
      ∀ (v : H1 Ω) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        Integrable (fun t => dualValue Ω (u t) v * deriv η t) (timeMeasure T) ∧
        Integrable (fun t => d t v * η t) (timeMeasure T) ∧
        (∫ t, dualValue Ω (u t) v * deriv η t ∂timeMeasure T) =
          -(∫ t, d t v * η t ∂timeMeasure T)

/-- Smooth tests on the closed cylinder, allowed to meet the spatial boundary,
with zero terminal value. Global smooth functions represent their restrictions. -/
def IsTerminalTest (Ω : Set Space) (T : ℝ) (ξ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ξ ∧ ∀ x ∈ closure Ω, ξ (T, x) = 0

/-- Time derivative of a smooth space-time test. -/
noncomputable def testTimeDeriv (ξ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ ξ z (1, 0)

/-- Spatial pairing of a flux with a smooth test gradient. -/
noncomputable def fluxTest (J : Fin 3 → ℝ × Space → ℝ)
    (ξ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  ∑ i, J i z * fderiv ℝ ξ z (0, EuclideanSpace.single i 1)

/-- The weak balance `u_t = div J + S`, with initial value `u₀` and homogeneous
Neumann flux. Boundary tests are unrestricted; every integrated term is integrable. -/
def WeakBalance (Ω : Set Space) (T : ℝ) (u : ℝ × Space → ℝ)
    (J : Fin 3 → ℝ × Space → ℝ) (S : ℝ × Space → ℝ) (u₀ : Space → ℝ) : Prop :=
  ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
    Integrable (fun z => u z * testTimeDeriv ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fluxTest J ξ) (cylinderMeasure Ω T) ∧
    Integrable (fun z => S z * ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fun x => u₀ x * ξ (0, x)) (spatialMeasure Ω) ∧
    (∫ z, -u z * testTimeDeriv ξ z + fluxTest J ξ z - S z * ξ z
      ∂cylinderMeasure Ω T) = ∫ x, u₀ x * ξ (0, x) ∂spatialMeasure Ω

/-- The chemical-potential identity `μ = -Δφ + β(φ) - λφ - θ` with the natural Neumann condition for
`φ`, in the weak form `∫ (μ ξ - ∇φ·∇ξ - (β(φ) - λφ - θ) ξ) = 0` for every terminal test `ξ`. -/
def WeakChemicalPotential (Ω : Set Space) (T lam : ℝ) (β : ℝ → ℝ)
    (φ μ θ : SobolevField Ω T) : Prop :=
  ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
    Integrable (fun z => μ.value z * ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fluxTest φ.gradient ξ) (cylinderMeasure Ω T) ∧
    Integrable (fun z => (β (φ.value z) - lam * φ.value z - θ.value z) * ξ z)
      (cylinderMeasure Ω T) ∧
    (∫ z, μ.value z * ξ z - fluxTest φ.gradient ξ z -
      (β (φ.value z) - lam * φ.value z - θ.value z) * ξ z
      ∂cylinderMeasure Ω T) = 0

/-- Conductivity `κ(θ) = 1 + θ^q`, for a real exponent `q ≥ 2`. -/
noncomputable def conductivity (q θ : ℝ) : ℝ := 1 + Real.rpow θ q

/-- Entropy flux `κ(θ) ∇θ / θ`. -/
noncomputable def entropyFlux (Ω : Set Space) (T q : ℝ) (θ : SobolevField Ω T)
    (i : Fin 3) (z : ℝ × Space) : ℝ :=
  conductivity q (θ.value z) * θ.gradient i z / θ.value z

/-- The entropy production `|∇μ|²/θ + κ(θ)|∇θ|²/θ²` from phase dissipation and heat conduction, the
lower bound in the entropy inequality. -/
noncomputable def entropyProduction (Ω : Set Space) (T q : ℝ)
    (μ θ : SobolevField Ω T) (z : ℝ × Space) : ℝ :=
  (∑ i, (μ.gradient i z) ^ 2) / θ.value z +
    conductivity q (θ.value z) * (∑ i, (θ.gradient i z) ^ 2) / (θ.value z) ^ 2

/-- The distributional entropy inequality `s_t - div J ≥ D`, including initial
entropy `log θ₀ + φ₀`. Its integrated form is `∫(-s ξ_t + J·∇ξ - D ξ) ≥ ∫ s₀ ξ(0)`.
The thermal Neumann condition is expressed through boundary-reaching tests of this flux. -/
def EntropyInequality (Ω : Set Space) (T q : ℝ) (φ μ θ : SobolevField Ω T)
    (φ₀ θ₀ : Space → ℝ) : Prop :=
  Integrable (fun z => Real.log (θ.value z) + φ.value z) (cylinderMeasure Ω T) ∧
    (∀ i, Integrable (entropyFlux Ω T q θ i) (cylinderMeasure Ω T)) ∧
    Integrable (entropyProduction Ω T q μ θ) (cylinderMeasure Ω T) ∧
    ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
      (∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ ξ z) →
      Integrable (fun z => (Real.log (θ.value z) + φ.value z) * testTimeDeriv ξ z)
        (cylinderMeasure Ω T) ∧
      Integrable (fluxTest (entropyFlux Ω T q θ) ξ) (cylinderMeasure Ω T) ∧
      Integrable (fun z => entropyProduction Ω T q μ θ z * ξ z)
        (cylinderMeasure Ω T) ∧
      Integrable (fun x => (Real.log (θ₀ x) + φ₀ x) * ξ (0, x)) (spatialMeasure Ω) ∧
      (∫ x, (Real.log (θ₀ x) + φ₀ x) * ξ (0, x) ∂spatialMeasure Ω) ≤
        ∫ z, -(Real.log (θ.value z) + φ.value z) * testTimeDeriv ξ z +
          fluxTest (entropyFlux Ω T q θ) ξ z - entropyProduction Ω T q μ θ z * ξ z
          ∂cylinderMeasure Ω T

/-- A weak entropy solution: `φ ∈ C([0,T]; H¹) ∩ H¹(0,T; (H¹)') ∩ L²(0,T; H²)` with `φ(0) = φ₀`,
`β(φ) ∈ L²(0,T; L²)`, `μ ∈ L²(0,T; H¹)`, `θ ∈ L²(0,T; H¹) ∩ L^∞(0,T; L¹) ∩ L^q(0,T; L^{3q})` with
`θ > 0` a.e., `σ ∈ C([0,T]; L²) ∩ L²(0,T; H¹) ∩ L^∞` with `σ(0) = σ₀`, the weak phase,
chemical-potential and nutrient equations, and the entropy inequality. The phase uses an `H¹`
continuous representative; the nutrient uses an `L²` continuous representative, so its initial value
need not belong to `H¹`. -/
structure IsWeakEntropySolution (Ω : Set Space) (T P A B C σB lam q : ℝ)
    (β h : ℝ → ℝ) (φ₀ : H1 Ω) (θ₀ : Space → ℝ) (σ₀ : SpatialL2 Ω)
    (φ μ θ σ : SobolevField Ω T) : Prop where
  phase_continuous : ContinuousOn φ.lift (Icc 0 T)
  phase_time_H1_dual : InH1Dual Ω T φ.lift
  phase_L2_H2 : InL2H2 Ω T φ.lift
  beta_L2_L2 : MixedLp Ω T 2 2 (fun z => β (φ.value z))
  chemical_L2_H1 : MemLp μ.lift 2 (timeMeasure T)
  temperature_L2_H1 : MemLp θ.lift 2 (timeMeasure T)
  temperature_Linfty_L1 : MixedLp Ω T ∞ 1 θ.value
  temperature_Lq_L3q : MixedLp Ω T (ENNReal.ofReal q) (ENNReal.ofReal (3 * q)) θ.value
  temperature_positive : ∀ᵐ z ∂cylinderMeasure Ω T, 0 < θ.value z
  nutrient_continuous : ∃ v : ℝ → SpatialL2 Ω, ContinuousOn v (Icc 0 T) ∧
    v 0 = σ₀ ∧ ∀ᵐ t ∂timeMeasure T, valueMap Ω (σ.lift t) = v t
  nutrient_L2_H1 : MemLp σ.lift 2 (timeMeasure T)
  nutrient_Linfty : MemLp σ.value ∞ (cylinderMeasure Ω T)
  phase_initial : φ.lift 0 = φ₀
  phase_equation : WeakBalance Ω T φ.value μ.gradient
    (fun z => (P * σ.value z - A) * h (φ.value z)) (valueMap Ω φ₀)
  chemical_equation : WeakChemicalPotential Ω T lam β φ μ θ
  nutrient_equation : WeakBalance Ω T σ.value σ.gradient
    (fun z => -C * σ.value z * h (φ.value z) + B * (σB - σ.value z)) σ₀
  entropy_inequality : EntropyInequality Ω T q φ μ θ (valueMap Ω φ₀) θ₀

end WantedExt.Biology.WeakEntropyTumorWanted

end

namespace WantedExt.Biology.WeakEntropyTumorWanted

section Aux

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsWeakPartialDerivOn IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open Metric (ball closedBall mem_ball isOpen_ball mem_ball_self ball_subset_ball)
open ENNReal (ofReal)

/-- Coordinate derivative. -/
local notation:max "∂ₚ" => partialDeriv

/-- Coordinate vector. -/
local notation:max "𝐞" i:max => EuclideanSpace.single i (1 : ℝ)

/-- Lebesgue measure on a set. -/
local notation:max "𝓛" => Measure.restrict volume

variable {d : ℕ}

/-- The space `ℝᵈ`. -/
private abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Bounded open sets with `C³` boundary, given locally by a defining function. -/
private def Dm (Ω : Set (Sp d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ ρ : Sp d → ℝ, ContDiff ℝ 3 ρ ∧ fderiv ℝ ρ x₀ ≠ 0 ∧
      Ω ∩ ball x₀ r = {x | x ∈ ball x₀ r ∧ ρ x < 0}

/-! ### Abstract evolution calculus in a Hilbert space -/

/-- Lebesgue measure on `(0,T)`. -/
private noncomputable abbrev tm (T : ℝ) : Measure ℝ := 𝓛 (Ioo 0 T)

section Abs

variable {H V K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- `y` is absolutely continuous on `[0,T]` with `y 0 = y0` and derivative `y' ∈ L²(0,T;H)`. -/
private structure Prim (T : ℝ) (y0 : H) (y y' : ℝ → H) : Prop where
  mem : MemLp y' 2 (tm T)
  eq : ∀ t ∈ Icc 0 T, y t = y0 + ∫ s in (0 : ℝ)..t, y' s

/-- Continuous linear map `ι : V →L[ℝ] H` with dense range and graph norm
`‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2`. -/
private structure Gel (ι : V →L[ℝ] H) (G : V →L[ℝ] K) : Prop where
  nsq : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2
  dense : DenseRange ι

/-- Convergence of `L²(0,T;H)` inner-product pairings against every `w ∈ L²(0,T;H)`. -/
private def WL (T : ℝ) (y : ℕ → ℝ → H) (z : ℝ → H) : Prop :=
  ∀ w : ℝ → H, MemLp w 2 (tm T) →
    Tendsto (fun n => ∫ t, ⟪y n t, w t⟫ ∂tm T) atTop (𝓝 (∫ t, ⟪z t, w t⟫ ∂tm T))

end Abs

/-! ### `L²(Ω)`, `H¹(Ω)` -/

/-- `L²(Ω)`. -/
private noncomputable abbrev HH (Ω : Set (Sp d)) := Lp ℝ 2 (𝓛 Ω)

/-- `L²(Ω)^d`, indexed by `Fin d`. -/
private noncomputable abbrev KK (Ω : Set (Sp d)) := PiLp 2 (fun _ : Fin d => HH Ω)

open Classical in
/-- The class of `f` in `L²(Ω)`; `0` if `f` is not in `L²(Ω)`. -/
private noncomputable def mk (Ω : Set (Sp d)) (f : Sp d → ℝ) : HH Ω :=
  if h : MemLp f 2 (𝓛 Ω) then h.toLp f else 0

private theorem mk_ae {Ω : Set (Sp d)} {f : Sp d → ℝ} (h : MemLp f 2 (𝓛 Ω)) :
    mk Ω f =ᵐ[𝓛 Ω] f := by
  rw [mk, dite_eq_left h]
  exact h.coeFn_toLp

/-- `H¹(Ω)` as the graph of the weak gradient. -/
private noncomputable def gradSub (Ω : Set (Sp d)) : Submodule ℝ (WithLp 2 (HH Ω × KK Ω)) :=
  ⨅ (i : Fin d) (φ : {φ : Sp d → ℝ // IsTestFunctionOn Ω φ}),
    LinearMap.ker (((innerSL ℝ (mk Ω (∂ₚ i φ.1))).comp (WithLp.fstL 2 ℝ (HH Ω) (KK Ω)) +
      (innerSL ℝ (mk Ω φ.1)).comp ((PiLp.proj 2 (fun _ : Fin d => HH Ω) i).comp
        (WithLp.sndL 2 ℝ (HH Ω) (KK Ω))) : WithLp 2 (HH Ω × KK Ω) →L[ℝ] ℝ).toLinearMap)

/-- `H¹(Ω)`. -/
private noncomputable abbrev VV (Ω : Set (Sp d)) := ↥(gradSub Ω)

private theorem isClosed_gradSub (Ω : Set (Sp d)) : IsClosed (gradSub Ω : Set (WithLp 2
    (HH Ω × KK Ω))) := by
  rw [gradSub]
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => ContinuousLinearMap.isClosed_ker _

private instance (Ω : Set (Sp d)) : CompleteSpace (VV Ω) := (isClosed_gradSub Ω).completeSpace_coe

/-- The inclusion `H¹(Ω) → L²(Ω)`. -/
private noncomputable def inc (Ω : Set (Sp d)) : VV Ω →L[ℝ] HH Ω :=
  (WithLp.fstL 2 ℝ (HH Ω) (KK Ω)).comp (gradSub Ω).subtypeL

/-- The weak gradient `H¹(Ω) → L²(Ω)^d`. -/
private noncomputable def gr (Ω : Set (Sp d)) : VV Ω →L[ℝ] KK Ω :=
  (WithLp.sndL 2 ℝ (HH Ω) (KK Ω)).comp (gradSub Ω).subtypeL

private theorem test_memLp {Ω : Set (Sp d)} {φ : Sp d → ℝ} (h1 : ContDiff ℝ ∞ φ)
    (h2 : HasCompactSupport φ) :
    MemLp φ 2 (𝓛 Ω) ∧ ∀ i, MemLp (∂ₚ i φ) 2 (𝓛 Ω) := by
  refine ⟨(h1.continuous.memLp_of_hasCompactSupport h2).restrict Ω, fun i => ?_⟩
  refine (Continuous.memLp_of_hasCompactSupport ?_ ?_).restrict Ω
  · exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Sp d →L[ℝ] ℝ =>
      L (𝐞 i)) (by simp)

private theorem hh_inner {Ω : Set (Sp d)} (f g : HH Ω) : ⟪f, g⟫ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

/-- Integral form of membership in `H¹(Ω)`: `w.2` is the weak gradient of `w.1`. -/
private theorem mem_gradSub {Ω : Set (Sp d)} (w : WithLp 2 (HH Ω × KK Ω)) : w ∈ gradSub Ω ↔
    ∀ i, IsWeakPartialDerivOn Ω i (w.fst : HH Ω) (w.snd i : HH Ω) := by
  simp only [gradSub, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, IsWeakPartialDerivOn]
  refine forall_congr' fun i => forall_congr' fun φ => forall_congr' fun hφ => ?_
  have h := test_memLp (Ω := Ω) hφ.1 hφ.2.1
  have e1 : ⟪mk Ω (∂ₚ i φ), w.fst⟫ = ∫ x in Ω, w.fst x * ∂ₚ i φ x := by
    rw [hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae (h.2 i)] with x hx
    rw [hx, mul_comm]
  have e2 : ⟪mk Ω φ, w.snd i⟫ = ∫ x in Ω, w.snd i x * φ x := by
    rw [hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae h.1] with x hx
    rw [hx, mul_comm]
  rw [← e1, ← e2, eq_neg_iff_add_eq_zero]
  rfl

/-- Weak partial derivatives of elements of `H¹(Ω)`. -/
private theorem vv_weak {Ω : Set (Sp d)} (v : VV Ω) (i : Fin d) :
    IsWeakPartialDerivOn Ω i (inc Ω v) (gr Ω v i) := (mem_gradSub v.1).1 v.2 i

private theorem vv_nsq {Ω : Set (Sp d)} (v : VV Ω) : ‖v‖ ^ 2 = ‖inc Ω v‖ ^ 2 + ‖gr Ω v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v.1

private theorem vv_ext {Ω : Set (Sp d)} {v w : VV Ω} (h : inc Ω v = inc Ω w) (h' :
    gr Ω v = gr Ω w) :
    v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext h h'

/-! ### Functions and equations on the domain -/

/-- The constant function `1`. -/
private noncomputable def one (Ω : Set (Sp d)) : HH Ω := mk Ω fun _ => 1

/-- Bounded functions with bounded gradient. -/
private def Bd (Ω : Set (Sp d)) (u : VV Ω) : Prop :=
  ∃ C : ℝ, (∀ᵐ x ∂𝓛 Ω, |inc Ω u x| ≤ C) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, |gr Ω u i x| ≤ C

/-- `a = -Δu` with the Neumann condition. -/
private def NL (Ω : Set (Sp d)) (u : VV Ω) (a : HH Ω) : Prop :=
  ∀ ζ : VV Ω, ⟪a, inc Ω ζ⟫ = ⟪gr Ω u, gr Ω ζ⟫

/-- The first derivatives of `u` are the `H¹` functions `w i`. -/
private def D1 (Ω : Set (Sp d)) (u : VV Ω) (w : Fin d → VV Ω) : Prop := ∀ i, inc Ω (w i) = gr Ω u i

/-- Restriction to `Ω` of a smooth compactly supported function. -/
private def IsRes (Ω : Set (Sp d)) (ζ : Sp d → ℝ) (w : VV Ω) : Prop :=
  ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ inc Ω w = mk Ω ζ ∧ ∀ i, gr Ω w i = mk Ω (∂ₚ i ζ)

/-! ### Time calculus in a Hilbert space -/

section

variable {dm : ℕ}

section Abs

variable {H V K E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem tm_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ}
    (hT : 0 ≤ T) (f : ℝ → E) :
    ∫ t, f t ∂tm T = ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

private theorem ii_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (tm T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t := by
  have h1 : IntegrableOn f (Ioo 0 T) volume := hf.integrable one_le_two
  have h2 : IntegrableOn f (Ioc 0 T) volume := (integrableOn_Ioc_iff_integrableOn_Ioo).2 h1
  rw [intervalIntegrable_iff, uIoc_of_le ht.1]
  exact h2.mono_set (Ioc_subset_Ioc_right ht.2)

/-- Interval integrability between two points of `[0,T]`. -/
private lemma ode_ii {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (tm T)) {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : IntervalIntegrable f volume a b :=
  (ii_memLp hf ha).symm.trans (ii_memLp hf hb)

private lemma ode_int_cont {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (tm T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty (not_le.2 hT)]
  · have h := intervalIntegral.continuousOn_primitive_interval'
      (ii_memLp hf (right_mem_Icc.2 hT)) (left_mem_uIcc (a := (0 : ℝ)) (b := T))
    rwa [uIcc_of_le hT] at h

private theorem prim_cont {T : ℝ} {y0 : H} {y y' : ℝ → H} (h : Prim T y0 y y') :
    ContinuousOn y (Icc 0 T) :=
  (continuousOn_const.add (ode_int_cont h.mem)).congr h.eq

private theorem prim_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) {y0 : H} {y y' : ℝ → H} (h : Prim T y0 y y') :
    y 0 = y0 := by
  rw [h.eq 0 (left_mem_Icc.2 hT), intervalIntegral.integral_same, add_zero]

private theorem cont_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {y : ℝ → E} (h : ContinuousOn y (Icc 0 T)) : MemLp y 2 (tm T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  have hm : AEStronglyMeasurable y (tm T) :=
    (h.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine MemLp.of_bound hm C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t (Ioo_subset_Icc_self ht)

private theorem prim_clm {T : ℝ} {y0 : H} {y y' : ℝ → H} (h : Prim T y0 y y') (L : H →L[ℝ] K) :
    Prim T (L y0) (fun t => L (y t)) (fun t => L (y' t)) := by
  refine ⟨L.comp_memLp' h.mem, fun t ht => ?_⟩
  rw [L.intervalIntegral_comp_comm (ii_memLp h.mem ht), h.eq t ht, map_add]

/-- Fundamental theorem of calculus for a function dominated by an integral. -/
private lemma ode_ftc {t C : ℝ} (ht : 0 ≤ t) {p q n : ℝ → ℝ} (hC : 0 ≤ C)
    (hn : IntervalIntegrable n volume 0 t)
    (hp : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, |p a - p b| ≤ C * |∫ s in b..a, n s|)
    (hd : ∀ᵐ s, s ∈ Icc 0 t → HasDerivAt p (q s) s) :
    p t = p 0 + ∫ s in (0 : ℝ)..t, q s := by
  have hN := hn.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have hsub : ∀ a ∈ Icc 0 t, IntervalIntegrable n volume 0 a := fun a ha =>
    hn.mono_set (by rw [uIcc_of_le ht, uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)
  have hac : AbsolutelyContinuousOnInterval p 0 t := by
    rw [absolutelyContinuousOnInterval_iff] at hN ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hN (ε / (C + 1)) (by positivity)
    refine ⟨δ, hδ, fun I hI hlt => ?_⟩
    have h1 := h I hI hlt
    have h2 : ∑ i ∈ Finset.range I.1, dist (p (I.2 i).1) (p (I.2 i).2) ≤
        C * ∑ i ∈ Finset.range I.1, dist (∫ v in (0 : ℝ)..(I.2 i).1, n v)
          (∫ v in (0 : ℝ)..(I.2 i).2, n v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hm := hI.1 i hi
      rw [uIcc_of_le ht] at hm
      rw [Real.dist_eq, Real.dist_eq,
        intervalIntegral.integral_interval_sub_left (hsub _ hm.1) (hsub _ hm.2)]
      exact hp _ hm.1 _ hm.2
    have h3 : 0 ≤ ∑ i ∈ Finset.range I.1, dist (∫ v in (0 : ℝ)..(I.2 i).1, n v)
          (∫ v in (0 : ℝ)..(I.2 i).2, n v) := Finset.sum_nonneg fun _ _ => dist_nonneg
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have h := hac.integral_deriv_eq_sub
  have h' : ∫ s in (0 : ℝ)..t, deriv p s = ∫ s in (0 : ℝ)..t, q s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd] with s hs hs'
    rw [uIoc_of_le ht] at hs'
    exact (hs (Ioc_subset_Icc_self hs')).deriv
  linarith

private lemma ode_deriv {T : ℝ} {y0 : H} {y y' : ℝ → H} (h : Prim T y0 y y') {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∀ᵐ s, s ∈ Icc 0 t → HasDerivAt y (y' s) s := by
  have h1 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have h2 : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [(ii_memLp h.mem ht).ae_hasDerivAt_integral, h1, h2] with s hs h1 h2 hst
  rw [uIcc_of_le ht.1] at hs
  refine ((hs hst 0 (left_mem_Icc.2 ht.1)).const_add y0).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hst.1 h1.symm) (lt_of_le_of_ne hst.2 h2)] with r hr
  exact h.eq r ⟨hr.1.le, hr.2.le.trans ht.2⟩

private lemma ode_dist {T : ℝ} {y0 : H} {y y' : ℝ → H} (h : Prim T y0 y y') {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : ‖y a - y b‖ ≤ |∫ s in b..a, ‖y' s‖| := by
  rw [h.eq a ha, h.eq b hb, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (ii_memLp h.mem ha) (ii_memLp h.mem hb)]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Product rule (integration by parts in time). -/
private theorem prim_inner {T : ℝ} {y0 z0 : H} {y y' z z' : ℝ → H} (h : Prim T y0 y y')
    (h' : Prim T z0 z z') {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪y t, z t⟫ = ⟪y0, z0⟫ + ∫ s in (0 : ℝ)..t, (⟪y' s, z s⟫ + ⟪y s, z' s⟫) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (prim_cont h)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (prim_cont h')
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have hsub : ∀ {a}, a ∈ Icc 0 t → a ∈ Icc 0 T := fun ha => Icc_subset_Icc_right ht.2 ha
  have key := ode_ftc (t := t) (C := A + B) (p := fun s => ⟪y s, z s⟫)
    (q := fun s => ⟪y' s, z s⟫ + ⟪y s, z' s⟫) (n := fun s => ‖y' s‖ + ‖z' s‖) ht.1
    (by positivity) ((ii_memLp h.mem ht).norm.add (ii_memLp h'.mem ht).norm)
    ?_ ?_
  · rw [key, prim_zero hT h, prim_zero hT h']
  · intro a ha b hb
    have i1 := (ode_ii h.mem (hsub hb) (hsub ha)).norm
    have i2 := (ode_ii h'.mem (hsub hb) (hsub ha)).norm
    have e : ⟪y a, z a⟫ - ⟪y b, z b⟫ = ⟪y a - y b, z a⟫ + ⟪y b, z a - z b⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have d1 := ode_dist h (hsub ha) (hsub hb)
    have d2 := ode_dist h' (hsub ha) (hsub hb)
    have e1 := (abs_real_inner_le_norm (y a - y b) (z a)).trans
      (mul_le_mul d1 (hB a (hsub ha)) (norm_nonneg _) (abs_nonneg _))
    have e2 := (abs_real_inner_le_norm (y b) (z a - z b)).trans
      (mul_le_mul (hA b (hsub hb)) d2 (norm_nonneg _) hA0)
    have e3 : |∫ s in b..a, (‖y' s‖ + ‖z' s‖)| =
        |∫ s in b..a, ‖y' s‖| + |∫ s in b..a, ‖z' s‖| := by
      rw [intervalIntegral.integral_add i1 i2]
      rcases le_total b a with hba | hba
      · rw [abs_add_eq_add_abs_iff]
        exact Or.inl ⟨intervalIntegral.integral_nonneg hba fun _ _ => norm_nonneg _,
          intervalIntegral.integral_nonneg hba fun _ _ => norm_nonneg _⟩
      · rw [abs_add_eq_add_abs_iff]
        refine Or.inr ⟨?_, ?_⟩ <;> rw [intervalIntegral.integral_symm, neg_nonpos] <;>
          exact intervalIntegral.integral_nonneg hba fun _ _ => norm_nonneg _
    change |⟪y a, z a⟫ - ⟪y b, z b⟫| ≤ _
    rw [e, e3]
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    have p1 := abs_nonneg (∫ s in b..a, ‖y' s‖)
    have p2 := abs_nonneg (∫ s in b..a, ‖z' s‖)
    nlinarith
  · filter_upwards [ode_deriv h ht, ode_deriv h' ht] with s h1 h2 hs
    have := (h1 hs).inner ℝ (h2 hs)
    rwa [add_comm] at this

end Abs

end

/-! ### Weak limits of trajectories -/

section

variable {dm : ℕ}

section wlbgen
variable {X W : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma wlb_inner {u v : X → W} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, ⟪u x, v x⟫ ∂μ = ⟪hu.toLp u, hv.toLp v⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private lemma wlb_int {u v : X → W} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private lemma wlb_nsq {u : X → W} (hu : MemLp u 2 μ) :
    ∫ x, ‖u x‖ ^ 2 ∂μ = ‖hu.toLp u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← wlb_inner hu hu]
  simp_rw [real_inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ W] in
private lemma wlb_sqi {u : X → W} (hu : MemLp u 2 μ) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu

/-- Cauchy–Schwarz. -/
private lemma wlb_cs {M : ℝ} (hM : 0 ≤ M) {u v : X → W} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hb : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ M ^ 2) :
    |∫ x, ⟪u x, v x⟫ ∂μ| ≤ M * √(∫ x, ‖v x‖ ^ 2 ∂μ) := by
  rw [wlb_inner hu hv, wlb_nsq hv, Real.sqrt_sq (norm_nonneg _)]
  rw [wlb_nsq hu] at hb
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' hb hM).2 (norm_nonneg _))

omit [InnerProductSpace ℝ W] in
private lemma wlb_zero {u : X → W} (hu : MemLp u 2 μ) (h : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, u x = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖u x‖) (wlb_sqi hu)).1
    (le_antisymm h (integral_nonneg fun x => sq_nonneg _))
  filter_upwards [h1] with x hx
  simpa using hx

/-- A bounded sequence tested with a null sequence. -/
private lemma wlb_small {M : ℝ} {u v : ℕ → X → W} (hu : ∀ n, MemLp (u n) 2 μ)
    (hv : ∀ n, MemLp (v n) 2 μ) (hb : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂μ ≤ M ^ 2)
    (h : Tendsto (fun n => ∫ x, ‖v n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪u n x, v n x⟫ ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => |M| * √(∫ x, ‖v n x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have := (h.sqrt).const_mul |M|
    rwa [Real.sqrt_zero, mul_zero] at this
  refine squeeze_zero_norm (fun n => ?_) h1
  exact wlb_cs (abs_nonneg M) (hu n) (hv n) (by rw [sq_abs]; exact hb n)

end wlbgen

private lemma wlb_seq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {C : ℝ} (hC : 0 ≤ C) (x : ℕ → W) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, ‖z‖ ≤ C ∧
      ∀ y, Tendsto (fun n => ⟪x (φ n), y⟫) atTop (𝓝 ⟪z, y⟫) := by
  rcases hC.eq_or_lt with rfl | hC
  · refine ⟨id, strictMono_id, 0, by simp, fun y => ?_⟩
    have : ∀ n, x n = 0 := fun n => norm_le_zero_iff.1 (hx n)
    simp [this]
  · obtain ⟨φ, hφ, z, hz, h⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
      (fun n => C⁻¹ • x n) (fun n => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hC.le, inv_mul_le_iff₀ hC, mul_one]
        exact hx n)
    refine ⟨φ, hφ, C • z, ?_, fun y => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hC.le]
      exact mul_le_of_le_one_right hC.le hz
    · have h1 := (h y).const_mul C
      simp only [real_inner_smul_left, mul_inv_cancel_left₀ hC.ne'] at h1 ⊢
      exact h1

section Abs

variable {H V K E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {ι : V →L[ℝ] H} {G : V →L[ℝ] K}

private theorem wl_exists {T M : ℝ} {y : ℕ → ℝ → H} (hy : ∀ n, MemLp (y n) 2 (tm T))
    (hb : ∀ n, ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ M ^ 2) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℝ → H,
      MemLp z 2 (tm T) ∧ ∫ t, ‖z t‖ ^ 2 ∂tm T ≤ M ^ 2 ∧ WL T (fun n => y (φ n)) z := by
  obtain ⟨φ, hφ, z, hz, h⟩ := wlb_seq (abs_nonneg M) (fun n => (hy n).toLp (y n)) (fun n => by
    refine (abs_le_of_sq_le_sq' ?_ (abs_nonneg M)).2
    rw [← wlb_nsq (hy n), sq_abs]
    exact hb n)
  refine ⟨φ, hφ, z, Lp.memLp z, ?_, fun w hw => ?_⟩
  · rw [wlb_nsq (Lp.memLp z), Lp.toLp_coeFn, ← sq_abs M]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  · have h1 := h (hw.toLp w)
    rw [wlb_inner (Lp.memLp z) hw, Lp.toLp_coeFn]
    refine h1.congr fun n => ?_
    rw [wlb_inner (hy _) hw]

private theorem wl_clm {T : ℝ} {y : ℕ → ℝ → H} {z : ℝ → H} (h : WL T y z) (L : H →L[ℝ] K) :
    WL T (fun n t => L (y n t)) (fun t => L (z t)) := by
  intro w hw
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  exact h _ (L.adjoint.comp_memLp' hw)

omit [CompleteSpace H] in
private theorem wl_unique {T : ℝ} {y : ℕ → ℝ → H} {z z' : ℝ → H} (hz : MemLp z 2 (tm T))
    (hz' : MemLp z' 2 (tm T)) (h : WL T y z) (h' : WL T y z') : z =ᵐ[tm T] z' := by
  have hw : MemLp (fun t => z t - z' t) 2 (tm T) := hz.sub hz'
  have h1 := tendsto_nhds_unique (h _ hw) (h' _ hw)
  have h2 : ∫ t, ‖z t - z' t‖ ^ 2 ∂tm T ≤ 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    have h3 := integral_sub (wlb_int hz hw) (wlb_int hz' hw)
    simp_rw [← inner_sub_left] at h3
    rw [h3, h1, sub_self]
  filter_upwards [wlb_zero hw h2] with t ht
  exact sub_eq_zero.1 ht

omit [CompleteSpace H] in
private theorem wl_strong {T M : ℝ} {y w : ℕ → ℝ → H} {z w0 : ℝ → H}
    (hy : ∀ n, MemLp (y n) 2 (tm T))
    (hb : ∀ n, ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ M ^ 2) (h : WL T y z) (hw : ∀ n, MemLp (w n) 2 (tm T))
    (hw0 : MemLp w0 2 (tm T)) (hs : Tendsto (fun n => ∫ t, ‖w n t - w0 t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ⟪y n t, w n t⟫ ∂tm T) atTop (𝓝 (∫ t, ⟪z t, w0 t⟫ ∂tm T)) := by
  have h1 := (h _ hw0).add (wlb_small hy (fun n => (hw n).sub hw0) hb hs)
  rw [add_zero] at h1
  refine h1.congr fun n => ?_
  rw [← integral_add (wlb_int (hy n) hw0) (wlb_int (hy n) ((hw n).sub hw0))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Pi.sub_apply, inner_sub_right]
  ring

omit [CompleteSpace H] in
private theorem strong_wl {T : ℝ} {w : ℕ → ℝ → H} {w0 : ℝ → H} (hw : ∀ n, MemLp (w n) 2 (tm T))
    (hw0 : MemLp w0 2 (tm T)) (hs : Tendsto (fun n => ∫ t, ‖w n t - w0 t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    WL T w w0 := by
  intro v hv
  have h1 := wl_strong (M := √(∫ t, ‖v t‖ ^ 2 ∂tm T)) (y := fun _ => v) (z := v)
    (fun _ => hv) (fun _ => by
      rw [Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)]) (fun _ _ => tendsto_const_nhds)
    hw hw0 hs
  simpa only [real_inner_comm] using h1

end Abs

end

/-! ### Time-measure and interval-integrability helpers -/

section

variable {dm : ℕ}

section Abs

variable {H V K E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `(0,t]` with Lebesgue measure is dominated by `tm T`. -/
private lemma pea_le {T t : ℝ} (ht : t ∈ Icc 0 T) : 𝓛 (Ioc 0 t) ≤ tm T := by
  have h : tm T = 𝓛 (Ioc 0 T) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [h]
  exact Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl

private lemma pea_ii {T t : ℝ} {f : ℝ → ℝ} (hf : Integrable f (tm T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le ht.1]
  exact hf.mono_measure (pea_le ht)

end Abs

end

/-! ### Compactness of bounded sequences of trajectories -/

section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
/-- A map into `V` is measurable when its image under an injective operator is. -/
private theorem meas_lift [TopologicalSpace.SeparableSpace V] [TopologicalSpace.SeparableSpace H]
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {T : ℝ} {y : ℝ → V}
    (h : AEStronglyMeasurable (fun t => ι (y t)) (tm T)) : AEStronglyMeasurable y (tm T) := by
  borelize V H
  have : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  have me : MeasurableEmbedding ι := ι.continuous.measurableEmbedding hι
  exact (me.aemeasurable_comp_iff.1 h.aemeasurable).aestronglyMeasurable

omit [CompleteSpace H] in
/-- In a compact set, convergence may be tested on a total family. -/
private theorem cpt_seq {α : Type*} {l : Filter α} {K : Set H} (hK : IsCompact K) {e : ℕ → H}
    (hd : Dense (Submodule.span ℝ (range e) : Set H)) {u : α → H} (hu : ∀ᶠ n in l, u n ∈ K)
    {a : H} (h : ∀ k, Tendsto (fun n => ⟪u n, e k⟫) l (𝓝 ⟪a, e k⟫)) : Tendsto u l (𝓝 a) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hu fun x _ hx => ?_
  have h1 : ∀ k, ⟪x, e k⟫ = ⟪a, e k⟫ := by
    intro k
    have hc : Continuous fun w : H => ⟪w, e k⟫ := by fun_prop
    have h2 : MapClusterPt ⟪x, e k⟫ l (fun n => ⟪u n, e k⟫) := hx.continuousAt_comp hc.continuousAt
    have : (𝓝 ⟪x, e k⟫ ⊓ 𝓝 ⟪a, e k⟫).NeBot := ClusterPt.mono h2 (h k)
    exact eq_of_nhds_neBot this
  refine hd.eq_of_inner_left (𝕜 := ℝ) fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨k, rfl⟩ := hw; exact h1 k
  | zero => simp
  | add v w _ _ hv hw => rw [inner_add_right, inner_add_right, hv, hw]
  | smul c w _ hw => rw [inner_smul_right, inner_smul_right, hw]

/-- Weak sequential compactness of balls. -/
private theorem cpt_weak {M : ℝ} {y : ℕ → V} (hb : ∀ n, ‖y n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : V, ‖z‖ ≤ M ∧
      ∀ u, Tendsto (fun n => ⟪y (φ n), u⟫) atTop (𝓝 ⟪z, u⟫) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hM' : M + 1 ≠ 0 := by positivity
  obtain ⟨φ, hφ, z, -, h⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
    (fun n => (M + 1)⁻¹ • y n) (fun n => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
      linarith [hb n])
  have h' : ∀ u, Tendsto (fun n => ⟪y (φ n), u⟫) atTop (𝓝 ⟪(M + 1) • z, u⟫) := by
    intro u
    have := (h u).const_mul (M + 1)
    simpa only [real_inner_smul_left, mul_inv_cancel_left₀ hM'] using this
  refine ⟨φ, hφ, (M + 1) • z, ?_, h'⟩
  set w := (M + 1) • z
  have h1 : ⟪w, w⟫ ≤ M * ‖w‖ := le_of_tendsto (h' w) (.of_forall fun n =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  rw [real_inner_self_eq_norm_mul_norm] at h1
  by_contra! hc
  nlinarith [hM.trans_lt hc]

/-- Identification of a weak limit. -/
private theorem cpt_id {ι : V →L[ℝ] H} {y : ℕ → V} {z : V} {a : H}
    (h : ∀ u, Tendsto (fun n => ⟪y n, u⟫) atTop (𝓝 ⟪z, u⟫))
    (ha : Tendsto (fun n => ι (y n)) atTop (𝓝 a)) : ι z = a := by
  refine ext_inner_right ℝ fun x => ?_
  have h1 := h (ContinuousLinearMap.adjoint ι x)
  simp only [ContinuousLinearMap.adjoint_inner_right] at h1
  exact tendsto_nhds_unique h1 (ha.inner tendsto_const_nhds)

/-- Bounded sequences in `V` whose images converge in `H` converge weakly in `V`. -/
private theorem wk_up {ι : V →L[ℝ] H} (hι : Function.Injective ι) {M : ℝ}
    {y : ℕ → V} {z : V} (hb : ∀ n, ‖y n‖ ≤ M)
    (h : Tendsto (fun n => ι (y n)) atTop (𝓝 (ι z))) (u : V) :
    Tendsto (fun n => ⟪y n, u⟫) atTop (𝓝 ⟪z, u⟫) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, z', -, h'⟩ := cpt_weak fun n => hb (ns n)
  obtain rfl : z' = z := hι (cpt_id h' (h.comp (hns.comp hφ.tendsto_atTop)))
  exact ⟨φ, h' u⟩

end

/-! ### Nemytskii operators -/

section

variable {dm : ℕ}

private theorem conv_finite {Ω : Set (Sp dm)} (hb : Bornology.IsBounded Ω) :
    IsFiniteMeasure (𝓛 Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

private theorem conv_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
  exact h

private theorem conv_sq_real {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [conv_sq hf.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Convergence in `L²` through integrals and through seminorms. -/
private theorem conv_tendsto_iff {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) 2 μ) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h0 : ∀ n, 0 ≤ ∫ x, ‖f n x‖ ^ 2 ∂μ := fun n => integral_nonneg fun x => by positivity
  have h1 : ∀ n, ∫ x, ‖f n x‖ ^ 2 ∂μ = (eLpNorm (f n) 2 μ ^ 2).toReal := fun n => by
    rw [conv_sq_real (hf n), ENNReal.toReal_ofReal (h0 n)]
  constructor
  · intro h
    have h2 : Tendsto (fun n => eLpNorm (f n) 2 μ ^ 2) atTop (𝓝 0) := by
      simp only [conv_sq_real (hf _)]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal h
    have h3 := h2.ennrpow_const (1 / 2)
    refine (h3.congr fun n => ?_).trans (by simp)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · intro h
    simp only [h1]
    have h2 := ENNReal.Tendsto.pow (n := 2) h
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal (by simp)).comp (by simpa using h2)

/-- Continuous convergence along strictly increasing subsequences. -/
private theorem conv_sub {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {F : ℕ → E → E'} {F0 : E → E'}
    (hl : ∀ (z : E) (zn : ℕ → E), Tendsto zn atTop (𝓝 z) →
      Tendsto (fun n => F n (zn n)) atTop (𝓝 (F0 z)))
    {k : ℕ → ℕ} (hk : StrictMono k) {z : E} {w : ℕ → E} (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun j => F (k j) (w j)) atTop (𝓝 (F0 z)) := by
  have h1 : Tendsto (Function.extend k w fun _ => z) atTop (𝓝 z) := by
    intro U hU
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hw.eventually hU)
    refine mem_atTop_sets.2 ⟨k J, fun m hm => ?_⟩
    by_cases h : ∃ j, k j = m
    · obtain ⟨j, rfl⟩ := h
      rw [mem_preimage, hk.injective.extend_apply]
      exact hJ j (hk.le_iff_le.1 hm)
    · rw [mem_preimage, Function.extend_apply' _ _ _ h]
      exact mem_of_mem_nhds hU
  refine ((hl z _ h1).comp hk.tendsto_atTop).congr fun j => ?_
  simp only [Function.comp_apply, hk.injective.extend_apply]

private theorem conv_growth {α E E' : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedAddCommGroup E'] {C : ℝ} {F : E → E'}
    (hF : Continuous F) (hC : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖)) {y : α → E} (hy : MemLp y 2 μ) :
    MemLp (fun x => F (y x)) 2 μ :=
  (((memLp_const 1).add hy.norm).const_mul C).mono'
    (hF.comp_aestronglyMeasurable hy.aestronglyMeasurable) (.of_forall fun x => hC (y x))

/-- Nemytskii operators with linear growth are continuous on `L²`, also with varying `F`. -/
private theorem conv_core {α E E' : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedAddCommGroup E'] {C : ℝ}
    {F : ℕ → E → E'} {F0 : E → E'} (hF : ∀ n, Continuous (F n)) (hF0 : Continuous F0)
    (hC : ∀ n z, ‖F n z‖ ≤ C * (1 + ‖z‖)) (hC0 : ∀ z, ‖F0 z‖ ≤ C * (1 + ‖z‖))
    (hl : ∀ (z : E) (zn : ℕ → E), Tendsto zn atTop (𝓝 z) →
      Tendsto (fun n => F n (zn n)) atTop (𝓝 (F0 z)))
    {y : ℕ → α → E} {y0 : α → E} (hy : ∀ n, MemLp (y n) 2 μ) (hy0 : MemLp y0 2 μ)
    (hs : Tendsto (fun n => eLpNorm (y n - y0) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => F n (y n x) - F0 (y0 x)) 2 μ) atTop (𝓝 0) := by
  have hG : ∀ {w : α → E}, MemLp w 2 μ → MemLp (fun x => C * (1 + ‖w x‖)) 2 μ := fun hw =>
    ((memLp_const 1).add hw.norm).const_mul C
  have hGs : Tendsto (fun n => eLpNorm ((fun x => C * (1 + ‖y n x‖)) -
      fun x => C * (1 + ‖y0 x‖)) 2 μ) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ofReal |C|) hs (.inr (by simp))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hG (hy n)).sub (hG hy0)).aestronglyMeasurable
      (.of_forall fun x => ?_) 2
    rw [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_eq_abs, add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _)
  have hui0 : UnifIntegrable (fun n x => C * (1 + ‖y n x‖)) 2 μ :=
    unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num) (fun n => hG (hy n)) (hG hy0) hGs
  have hui : UnifIntegrable (fun n x => F n (y n x)) 2 μ := by
    rw [unifIntegrable_iff] at hui0 ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hui0 ε hε
    refine ⟨δ, hδ, fun n s hs => (eLpNorm_mono_real ?_ fun x => hC n (y n x)).trans (h n s hs)⟩
    exact (conv_growth (hF n) (hC n) (hy n)).aestronglyMeasurable.restrict
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (hs.comp hφ'.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨φ ∘ ms, tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (conv_growth (hF _) (hC _) (hy _)).aestronglyMeasurable)
    (conv_growth hF0 hC0 hy0) (hui.comp (ns ∘ φ ∘ ms)) ?_⟩
  filter_upwards [hae] with x hx
  exact conv_sub hl (hφ'.comp hms) hx

private theorem conv_pi_meas {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {m : ℕ} {f : Fin m → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x i => f i x) μ := by
  have h : (fun x i => f i x) = fun x => ∑ i, Pi.single i (f i x) := by
    ext x i
    simp
  rw [h]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (Isometry.single i).continuous.comp_aestronglyMeasurable (hf i)

private theorem conv_pi_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {m : ℕ} {f : Fin m → α → E} (hf : ∀ i, MemLp (f i) 2 μ) :
    eLpNorm (fun x i => f i x) 2 μ ≤ ∑ i, eLpNorm (f i) 2 μ := by
  have h2 : ∀ i, eLpNorm (f i) 2 μ = eLpNorm (fun x => ‖f i x‖) 2 μ := fun i =>
    (eLpNorm_norm _ (hf i).aestronglyMeasurable).symm
  simp only [h2]
  refine le_trans (eLpNorm_mono_real (conv_pi_meas fun i => (hf i).aestronglyMeasurable)
    fun t => ?_) (eLpNorm_sum_le (by norm_num))
  rw [Finset.sum_apply]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖f i t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

private theorem conv_mk_of {Ω : Set (Sp dm)} {f : Sp dm → ℝ} (h : MemLp f 2 (𝓛 Ω)) :
    mk Ω f = h.toLp f := by
  rw [mk, dite_eq_left h]

private theorem mk_coe {Ω : Set (Sp dm)} (y : HH Ω) : mk Ω y = y := by
  rw [conv_mk_of (Lp.memLp y), Lp.toLp_coeFn]

private theorem mk_congr {Ω : Set (Sp dm)} {f g : Sp dm → ℝ} (h : f =ᵐ[𝓛 Ω] g) :
    mk Ω f = mk Ω g := by
  by_cases hf : MemLp f 2 (𝓛 Ω)
  · rw [conv_mk_of hf, conv_mk_of (hf.ae_eq h), MemLp.toLp_eq_toLp_iff]
    exact h
  · rw [mk, mk, dite_eq_right hf, dite_eq_right fun hg => hf (hg.ae_eq h.symm)]

/-- Norm of a difference of classes as a seminorm. -/
private theorem conv_mk_sub {Ω : Set (Sp dm)} {f g : Sp dm → ℝ} (hf : MemLp f 2
    (𝓛 Ω))
    (hg : MemLp g 2 (𝓛 Ω)) :
    ‖mk Ω f - mk Ω g‖ₑ = eLpNorm (fun x => f x - g x) 2 (𝓛 Ω) := by
  rw [conv_mk_of hf, conv_mk_of hg, ← MemLp.toLp_sub, Lp.eNorm_toLp]
  rfl

section Nem

variable {Ω : Set (Sp dm)} {m : ℕ} {T C : ℝ}

private theorem conv_vec (y : Fin m → HH Ω) :
    MemLp (fun x => fun i => y i x) 2 (𝓛 Ω) :=
  memLp_pi_iff.2 fun i => Lp.memLp (y i)

private theorem nem_memLp (hb : Bornology.IsBounded Ω) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (hC : ∀ z, |F z| ≤ C * (1 + ‖z‖)) (y : Fin m → HH Ω) :
    MemLp (fun x => F fun i => y i x) 2 (𝓛 Ω) :=
  have := conv_finite hb
  conv_growth hF hC (conv_vec y)

private theorem conv_sup_le (z : Fin m → ℝ) : ‖z‖ ≤ ∑ i, |z i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- Pointwise representative of a finite sum of absolute values. -/
private theorem conv_sum_ae (y : Fin m → HH Ω) :
    ((∑ i, |y i| : HH Ω) : Sp dm → ℝ) =ᵐ[𝓛 Ω] fun x => ∑ i, |y i x| := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x ∂𝓛 Ω, ∀ i, (|y i| : HH Ω) x = |y i x| :=
    ae_all_iff.2 fun i => Lp.coeFn_abs (y i)
  filter_upwards [h] with x hx
  simp only [Finset.sum_apply, hx]

private theorem nem_norm (hb : Bornology.IsBounded Ω) (hC0 : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ F : (Fin m → ℝ) → ℝ, Continuous F → (∀ z, |F z| ≤ C * (1 + ‖z‖)) → ∀ y : Fin m → HH Ω,
      ‖mk Ω fun x => F fun i => y i x‖ ≤ C' * (1 + ∑ i, ‖y i‖) := by
  have := conv_finite hb
  let e : HH Ω := mk Ω fun _ => 1
  refine ⟨C * (‖e‖ + 1), by positivity, fun F hF hC y => ?_⟩
  have h1 : ‖mk Ω fun x => F fun i => y i x‖ ≤ C * ‖e + ∑ i, |y i|‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mk_ae (nem_memLp hb hF hC y), Lp.coeFn_add e (∑ i, |y i|),
      conv_sum_ae y, mk_ae (Ω := Ω) (f := fun _ => 1) (memLp_const 1)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact (add_le_add_right (conv_sup_le _) 1).trans (le_abs_self _)
  have h2 : ‖e + ∑ i, |y i|‖ ≤ ‖e‖ + ∑ i, ‖y i‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
    exact (Finset.sum_congr rfl fun i _ => norm_abs_eq_norm _).le
  have h3 : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hC0)
  nlinarith [norm_nonneg e, mul_nonneg (norm_nonneg e) h3]

private theorem mk_mono {f : Sp dm → ℝ} {g : HH Ω} {c : ℝ}
    (hf : AEStronglyMeasurable f (𝓛 Ω))
    (h : ∀ᵐ x ∂𝓛 Ω, |f x| ≤ c * |g x|) :
    MemLp f 2 (𝓛 Ω) ∧ ‖mk Ω f‖ ≤ |c| * ‖g‖ := by
  have h1 : MemLp f 2 (𝓛 Ω) := (Lp.memLp g).of_le_mul hf h
  refine ⟨h1, (Lp.norm_le_mul_norm_of_ae_le_mul (c := c) ?_).trans
    (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))⟩
  filter_upwards [mk_ae h1, h] with x hx h2
  rw [hx]
  exact h2

/-- Superposition operators converge continuously on `L²(Ω)`. -/
private theorem conv_nem_hl (hb : Bornology.IsBounded Ω) {F : ℕ → (Fin m → ℝ) → ℝ}
    {F0 : (Fin m → ℝ) → ℝ} (hF : ∀ n, Continuous (F n)) (hF0 : Continuous F0)
    (hC : ∀ n z, |F n z| ≤ C * (1 + ‖z‖)) (hC0 : ∀ z, |F0 z| ≤ C * (1 + ‖z‖))
    (hl : ∀ (z : Fin m → ℝ) (zn : ℕ → Fin m → ℝ), Tendsto zn atTop (𝓝 z) →
      Tendsto (fun n => F n (zn n)) atTop (𝓝 (F0 z)))
    (y0 : Fin m → HH Ω) (y : ℕ → Fin m → HH Ω) (hy : Tendsto y atTop (𝓝 y0)) :
    Tendsto (fun n => mk Ω fun x => F n fun i => y n i x) atTop
      (𝓝 (mk Ω fun x => F0 fun i => y0 i x)) := by
  have := conv_finite hb
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  simp only [conv_mk_sub (nem_memLp hb (hF _) (hC _) _) (nem_memLp hb hF0 hC0 _)]
  refine conv_core hF hF0 hC hC0 hl (fun n => conv_vec (y n)) (conv_vec y0) ?_
  have h1 : Tendsto (fun n => ∑ i, ‖y n i - y0 i‖ₑ) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin m)))]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_iff_eNorm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 hy i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 : ∀ i, ‖y n i - y0 i‖ₑ = eLpNorm (fun x => y n i x - y0 i x) 2 (𝓛 Ω) :=
    fun i => by
      have h := conv_mk_sub (Lp.memLp (y n i)) (Lp.memLp (y0 i))
      rwa [mk_coe, mk_coe] at h
  simp only [h2]
  exact conv_pi_le fun i => (Lp.memLp (y n i)).sub (Lp.memLp (y0 i))

private theorem nem_cont (hb : Bornology.IsBounded Ω) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (hC : ∀ z, |F z| ≤ C * (1 + ‖z‖)) :
    Continuous fun y : Fin m → HH Ω => mk Ω fun x => F fun i => y i x :=
  continuous_iff_seqContinuous.2 fun y y0 hy =>
    conv_nem_hl hb (F := fun _ => F) (fun _ => hF) hF (fun _ => hC) hC
      (fun z _ h => (hF.tendsto z).comp h) y0 y hy

private theorem nem_meas (hb : Bornology.IsBounded Ω) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (hC : ∀ z, |F z| ≤ C * (1 + ‖z‖)) {y : Fin m → ℝ → HH Ω}
    (hy : ∀ i, AEStronglyMeasurable (y i) (tm T)) :
    AEStronglyMeasurable (fun t => mk Ω fun x => F fun i => y i t x) (tm T) :=
  (nem_cont hb hF hC).comp_aestronglyMeasurable (conv_pi_meas hy)

end Nem

end

/-! ### Measurability of slices and representatives -/

section

variable {dm : ℕ}

/-- Fast convergence in `L²` implies convergence almost everywhere. -/
private theorem msc_fast {β : Type*} [MeasurableSpace β] {ν : Measure β} {u : ℕ → Lp ℝ 2 ν}
    {v : Lp ℝ 2 ν} (h : ∀ k, ‖u k - v‖ ≤ (1 / 2) ^ k) :
    ∀ᵐ x ∂ν, Tendsto (fun k => u k x) atTop (𝓝 (v x)) := by
  have hm : ∀ k, AEMeasurable (fun x => ‖(u k - v) x‖ₑ ^ 2) ν := fun k =>
    (Lp.aestronglyMeasurable (u k - v)).eNorm.pow_const 2
  have h1 : ∫⁻ x, ∑' k, ‖(u k - v) x‖ₑ ^ 2 ∂ν ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have h2 : ∀ k, ∫⁻ x, ‖(u k - v) x‖ₑ ^ 2 ∂ν ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
      rw [← conv_sq (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      have h3 : (2⁻¹ : ℝ≥0∞) ^ k = ofReal ((1 / 2) ^ k) := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [h3]
      refine ENNReal.ofReal_le_ofReal
        ((pow_le_of_le_one (norm_nonneg _) ?_ two_ne_zero).trans (h k))
      exact (h k).trans (pow_le_one₀ (by norm_num) (by norm_num))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
    rw [ENNReal.tsum_geometric]
    simp
  have h2 : ∀ᵐ x ∂ν, ∀ k, (u k - v : Lp ℝ 2 ν) x = u k x - v x :=
    ae_all_iff.2 fun k => Lp.coeFn_sub (u k) v
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1, h2] with x h3 h4
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h3.ne
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  have h6 := h5.ennrpow_const (1 / 2)
  refine (h6.congr fun n => ?_).trans (by simp)
  rw [← h4, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Jointly measurable representative of a strongly measurable `L²`-valued map. -/
private theorem msc_lift0 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}
    [SecondCountableTopology (Lp ℝ 2 ν)] {y : α → Lp ℝ 2 ν} (hy : StronglyMeasurable y) :
    ∃ f : α × β → ℝ, Measurable f ∧ ∀ t, (fun x => f (t, x)) =ᵐ[ν] y t := by
  classical
  let d := TopologicalSpace.denseSeq (Lp ℝ 2 ν)
  have hd : ∀ k : ℕ, ∀ t, ∃ j, ‖d j - y t‖ < (1 / 2) ^ k := fun k t => by
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 ν)).exists_dist_lt (y t)
      (ε := (1 / 2) ^ k) (by positivity)
    exact ⟨j, by rwa [dist_comm, dist_eq_norm] at hj⟩
  have hN : ∀ k, Measurable fun t => Nat.find (hd k t) := fun k =>
    measurable_find (hd k) fun j =>
      measurableSet_lt (stronglyMeasurable_const.sub hy).norm.measurable measurable_const
  have hR : Measurable fun p : ℕ × β => d p.1 p.2 :=
    measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (d j)).measurable
  refine ⟨fun z => limsup (fun k => d (Nat.find (hd k z.1)) z.2) atTop,
    Measurable.limsup fun k => hR.comp (((hN k).comp measurable_fst).prodMk measurable_snd),
    fun t => ?_⟩
  filter_upwards [msc_fast (u := fun k => d (Nat.find (hd k t))) (v := y t)
    fun k => (Nat.find_spec (hd k t)).le] with x hx
  exact hx.limsup_eq

/-- Measurability from distances. -/
private theorem msc_meas_edist {α X : Type*} [MeasurableSpace α] [PseudoEMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {f : α → X}
    (h : ∀ w, Measurable fun a => edist (f a) w) : Measurable f := by
  refine measurable_of_isOpen fun O hO => ?_
  choose r hr using fun x : O => EMetric.isOpen_iff.1 hO x x.2
  obtain ⟨I, hI, hIO⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : O => Metric.eball (x : X) (r x)) fun x => Metric.isOpen_eball
  have hO' : O = ⋃ i ∈ I, Metric.eball (i : X) (r i) := by
    rw [hIO]
    apply Subset.antisymm
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_eball_self (hr ⟨x, hx⟩).1⟩
    · exact iUnion_subset fun x => (hr x).2
  rw [hO', preimage_iUnion₂]
  exact MeasurableSet.biUnion hI fun i _ => measurableSet_lt (h i) measurable_const

open Classical in
/-- The class of `f` in `L²(ν)`; `0` if `f` is not in `L²(ν)`. -/
private noncomputable def msc_mk {β : Type*} [MeasurableSpace β] (ν : Measure β) (f : β → ℝ) :
    Lp ℝ 2 ν := if h : MemLp f 2 ν then h.toLp f else 0

private theorem msc_mk_of {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℝ}
    (h : MemLp f 2 ν) : msc_mk ν f = h.toLp f := by
  rw [msc_mk, dite_eq_left h]

private theorem msc_mk_congr {β : Type*} [MeasurableSpace β] {ν : Measure β} {f g : β → ℝ}
    (h : f =ᵐ[ν] g) : msc_mk ν f = msc_mk ν g := by
  by_cases hf : MemLp f 2 ν
  · rw [msc_mk_of hf, msc_mk_of (hf.ae_eq h), MemLp.toLp_eq_toLp_iff]
    exact h
  · rw [msc_mk, msc_mk, dite_eq_right hf, dite_eq_right fun hg => hf (hg.ae_eq h.symm)]

/-- Measurability of the `L²` seminorms of slices. -/
private theorem msc_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {v : α × β → ℝ} (hv : StronglyMeasurable v) :
    Measurable fun t => eLpNorm (fun x => v (t, x)) 2 ν := by
  have h2 : Measurable fun t => ∫⁻ x, ‖v (t, x)‖ₑ ^ 2 ∂ν :=
    (hv.eNorm.pow_const 2).lintegral_prod_right'
  have h3 : (fun t => eLpNorm (fun x => v (t, x)) 2 ν) =
      fun t => (∫⁻ x, ‖v (t, x)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    funext t
    have h4 : AEStronglyMeasurable (fun x => v (t, x)) ν :=
      (hv.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [← conv_sq h4, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h3]
  exact h2.pow_const _

/-- Slices of a jointly measurable function depend measurably on the parameter. -/
private theorem msc_mk_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] [SecondCountableTopology (Lp ℝ 2 ν)] {v : α × β → ℝ} (hv : StronglyMeasurable v) :
    StronglyMeasurable fun t => msc_mk ν fun x => v (t, x) := by
  have hS : MeasurableSet {t | eLpNorm (fun x => v (t, x)) 2 ν < ⊤} :=
    measurableSet_lt (msc_nm hv) measurable_const
  borelize ↥(Lp ℝ 2 ν)
  refine Measurable.stronglyMeasurable (msc_meas_edist fun w => ?_)
  classical
  have h1 : (fun t => edist (msc_mk ν fun x => v (t, x)) w) =
      {t | eLpNorm (fun x => v (t, x)) 2 ν < ⊤}.piecewise
        (fun t => eLpNorm (fun x => v (t, x) - w x) 2 ν) fun _ => edist 0 w := by
    funext t
    by_cases ht : eLpNorm (fun x => v (t, x)) 2 ν < ⊤
    · have ht' : MemLp (fun x => v (t, x)) 2 ν := ht
      rw [piecewise_eq_of_mem _ _ _ ht, eDist_eq_eNorm_sub, msc_mk_of ht', Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ht'.toLp _) w, ht'.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    · have ht' : ¬ MemLp (fun x => v (t, x)) 2 ν := ht
      rw [piecewise_eq_of_notMem _ _ _ ht, msc_mk, dite_eq_right ht']
  rw [h1]
  exact Measurable.piecewise hS (msc_nm (v := fun z => v z - w z.2)
    (hv.sub ((Lp.stronglyMeasurable w).comp_measurable measurable_snd))) measurable_const

private theorem msc_mk_aesm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] [SecondCountableTopology (Lp ℝ 2 ν)] {f : α → β → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν)) :
    AEStronglyMeasurable (fun t => msc_mk ν (f t)) μ := by
  obtain ⟨v, hv, hfv⟩ := hf
  refine (msc_mk_meas hv).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hfv] with t ht
  exact (msc_mk_congr ht).symm

private theorem msc_prod (T : ℝ) (Ω : Set (Sp dm)) :
    𝓛 (Ioo 0 T ×ˢ Ω) = (tm T).prod (𝓛 Ω) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

private theorem msc_fact : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Jointly a.e. strongly measurable representative with prescribed `𝓛 Ω`-a.e. slices. -/
private theorem lift_c {Ω : Set (Sp dm)} (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω) {T : ℝ}
    {y : ℝ → HH Ω} (hy : AEStronglyMeasurable y (tm T)) : ∃ f : ℝ → Sp dm → ℝ,
      AEStronglyMeasurable (Function.uncurry f) (𝓛 (Ioo 0 T ×ˢ Ω)) ∧
      ∀ t, f t =ᵐ[𝓛 Ω] y t := by
  classical
  have _ := hb
  have _ := hm
  have := msc_fact
  obtain ⟨y', hy', hae⟩ := hy
  obtain ⟨f, hf, hfy⟩ := msc_lift0 hy'
  refine ⟨fun t x => if y t = y' t then f (t, x) else y t x, ?_, fun t => ?_⟩
  · rw [msc_prod]
    refine hf.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with z hz
    rw [Function.uncurry, ite_eq_left hz]
  · by_cases h : y t = y' t
    · simp only [h, ite_true]
      exact hfy t
    · simp only [h, ite_false]
      exact .rfl

private theorem mul_meas {Ω : Set (Sp dm)} (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    {T : ℝ}
    {y z : ℝ → HH Ω} (hy : AEStronglyMeasurable y (tm T)) (hz : AEStronglyMeasurable z (tm T)) :
    AEStronglyMeasurable (fun t => mk Ω fun x => y t x * z t x) (tm T) := by
  have _ := hb
  have _ := hm
  have := msc_fact
  obtain ⟨y', hy', hy1⟩ := hy
  obtain ⟨z', hz', hz1⟩ := hz
  obtain ⟨f, hf, hf1⟩ := msc_lift0 hy'
  obtain ⟨g, hg, hg1⟩ := msc_lift0 hz'
  refine (msc_mk_meas (ν := 𝓛 Ω)
    (hf.mul hg).stronglyMeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hy1, hz1] with t h1 h2
  refine msc_mk_congr ?_
  filter_upwards [hf1 t, hg1 t] with x h3 h4
  rw [Pi.mul_apply, h1, h2, h3, h4]

end

/-! ### A global defining function of the domain -/

section

variable {dm : ℕ}

variable {Ω : Set (Sp dm)}

/-- A `C³` function on a ball times a smooth cutoff supported there is `C³`. -/
private theorem def_mul {η f : Sp dm → ℝ} {U : Set (Sp dm)} (hU : IsOpen U)
    (hη : ContDiff ℝ 3 η) (hs : tsupport η ⊆ U) (hf : ContDiffOn ℝ 3 f U) :
    ContDiff ℝ 3 fun y => η y * f y := by
  refine contDiff_of_contDiffOn_union_of_isOpen (s := U) (t := (tsupport η)ᶜ)
    (hη.contDiffOn.mul hf) ?_ ?_ hU (isClosed_tsupport η).isOpen_compl
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · exact eq_univ_of_forall fun y => (em (y ∈ tsupport η)).imp (fun h => hs h) id

/-- A function above `f` on the ray `y + s ν`, `s > 0`, with `Df(y) ν > 0` has nonzero
derivative. -/
private theorem def_der {ρ f : Sp dm → ℝ} {y ν : Sp dm} (hρ : DifferentiableAt ℝ ρ y)
    (hf : DifferentiableAt ℝ f y) (h0 : ρ y = 0) (h1 : f y = 0) (hp : 0 < fderiv ℝ f y ν)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, f (y + s • ν) ≤ ρ (y + s • ν)) : fderiv ℝ ρ y ≠ 0 := by
  intro hd
  have h2 : HasDerivAt (fun s : ℝ => ρ (y + s • ν) - f (y + s • ν)) (0 - fderiv ℝ f y ν) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => y + s • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
    have h4 : HasFDerivAt ρ (0 : Sp dm →L[ℝ] ℝ) (y + (0 : ℝ) • ν) := by
      simpa using (hd ▸ hρ.hasFDerivAt : HasFDerivAt ρ (0 : Sp dm →L[ℝ] ℝ) y)
    have h5 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • ν) := by simpa using hf.hasFDerivAt
    exact (h4.comp_hasDerivAt (0 : ℝ) h3).sub (h5.comp_hasDerivAt (0 : ℝ) h3)
  have h7 : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs => (mem_Ioi.1 hs).ne'
  have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left (nhdsWithin_mono 0 h7)
  have h6 : 0 ≤ 0 - fderiv ℝ f y ν := by
    refine ge_of_tendsto h5 ?_
    filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
    have hs0 : 0 < s := hs0
    simp only [zero_add, zero_smul, add_zero, h0, h1, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs0.le) (sub_nonneg.2 hs)
  linarith

/-- A function vanishing at `y` with `Dp(y) ν > 0` is positive on `y + s ν` for small `s > 0`. -/
private theorem def_pos {p : Sp dm → ℝ} {y ν : Sp dm} (hp : DifferentiableAt ℝ p y)
    (h0 : p y = 0) (hc : 0 < fderiv ℝ p y ν) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < p (y + s • ν) := by
  have h2 : HasDerivAt (fun s : ℝ => p (y + s • ν)) (fderiv ℝ p y ν) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => y + s • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
    have h5 : HasFDerivAt p (fderiv ℝ p y) (y + (0 : ℝ) • ν) := by simpa using hp.hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  have h7 : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs => (mem_Ioi.1 hs).ne'
  have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left (nhdsWithin_mono 0 h7)
  filter_upwards [h5.eventually_const_lt hc, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hs
  exact pos_of_mul_pos_right hs (inv_nonneg.2 hs0.le)

private theorem def_fun (hΩ : Dm Ω) : ∃ ρ : Sp dm → ℝ, ContDiff ℝ 3 ρ ∧
    Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0 := by
  obtain ⟨ho, hb, hx⟩ := hΩ
  have hK : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  have key : ∀ x : frontier Ω, ∃ (η p : Sp dm → ℝ) (ν : Sp dm) (U : Set (Sp dm)), IsOpen U ∧
      ContDiff ℝ 3 η ∧ tsupport η ⊆ U ∧ (∀ y, 0 ≤ η y) ∧ η x = 1 ∧ ContDiff ℝ 3 p ∧
      (∀ y ∈ U, y ∈ Ω ↔ p y < 0) ∧ ∀ y ∈ U, 0 < fderiv ℝ p y ν := by
    rintro ⟨x, hxf⟩
    obtain ⟨r, hr, p, hp, hpx, hΩp⟩ := hx x hxf
    obtain ⟨ν, hν⟩ : ∃ ν, 0 < fderiv ℝ p x ν := by
      by_contra! hn
      refine hpx (ContinuousLinearMap.ext fun ν => le_antisymm (hn ν) ?_)
      have := hn (-ν)
      rw [map_neg] at this
      change 0 ≤ _
      linarith
    have hU : IsOpen (ball x r ∩ {y | 0 < fderiv ℝ p y ν}) :=
      isOpen_ball.inter (isOpen_lt continuous_const
        ((hp.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    obtain ⟨η, h1, -, h2, h3, h4⟩ := exists_contDiff_tsupport_subset (n := 3)
      (hU.mem_nhds ⟨mem_ball_self hr, hν⟩)
    refine ⟨η, p, ν, _, hU, h2, h1, fun y => (h3 (mem_range_self y)).1, h4, hp, fun y hy => ?_,
      fun y hy => hy.2⟩
    have := Set.ext_iff.1 hΩp y
    simpa only [mem_inter_iff, hy.1, and_true, mem_ofPred_eq, true_and] using this
  choose η p ν U hU hη hs h0 h1 hp hΩp hpν using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => Function.support (η x))
    (fun x => (hη x).continuous.isOpen_support)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by simp [h1 ⟨x, hx⟩]⟩)
  obtain ⟨a, ha, ha3, ha0⟩ := ho.exists_contDiff_support_eq (n := 3)
  obtain ⟨b, hb, hb3, hb0⟩ :=
    (isClosed_closure (s := Ω)).isOpen_compl.exists_contDiff_support_eq (n := 3)
  have ha1 : ∀ y, 0 ≤ a y := fun y => (ha0 (mem_range_self y)).1
  have hb1 : ∀ y, 0 ≤ b y := fun y => (hb0 (mem_range_self y)).1
  have hin : ∀ y ∈ Ω, ∀ i, η i y * p i y ≤ 0 := fun y hy i => by
    by_cases h : y ∈ U i
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 i y) ((hΩp i y h).1 hy).le
    · rw [image_eq_zero_of_notMem_tsupport fun h' => h (hs i h'), zero_mul]
  have hout : ∀ y ∉ Ω, ∀ i, 0 ≤ η i y * p i y := fun y hy i => by
    by_cases h : y ∈ U i
    · exact mul_nonneg (h0 i y) (not_lt.1 fun h' => hy ((hΩp i y h).2 h'))
    · rw [image_eq_zero_of_notMem_tsupport fun h' => h (hs i h'), zero_mul]
  have haz : ∀ y ∉ Ω, a y = 0 := fun y hy => Function.notMem_support.1 (ha ▸ hy)
  let ρ : Sp dm → ℝ := fun y => (∑ i ∈ t, η i y * p i y) - a y + b y
  have hρ : ContDiff ℝ 3 ρ :=
    ((ContDiff.sum fun i _ => def_mul (hU i) (hη i) (hs i) ((hp i).contDiffOn)).sub ha3).add hb3
  have hneg : ∀ y ∈ Ω, ρ y < 0 := fun y hy => by
    have e1 : 0 < a y := (ha1 y).lt_of_ne' (Function.mem_support.1 (ha.symm ▸ hy))
    have e2 : b y = 0 := Function.notMem_support.1 (hb ▸ fun h => h (subset_closure hy))
    have e3 := Finset.sum_nonpos fun i (_ : i ∈ t) => hin y hy i
    change (∑ i ∈ t, η i y * p i y) - a y + b y < 0
    linarith
  have hge : ∀ y ∉ Ω, ∀ i ∈ t, η i y * p i y + b y ≤ ρ y := fun y hy i hi => by
    have e3 := Finset.single_le_sum (fun j (_ : j ∈ t) => hout y hy j) hi
    change _ ≤ (∑ i ∈ t, η i y * p i y) - a y + b y
    linarith [haz y hy]
  have hge' : ∀ y ∉ Ω, b y ≤ ρ y := fun y hy => by
    have e3 := Finset.sum_nonneg fun i (_ : i ∈ t) => hout y hy i
    change _ ≤ (∑ i ∈ t, η i y * p i y) - a y + b y
    linarith [haz y hy]
  refine ⟨ρ, hρ, Set.ext fun y => ⟨hneg y, fun h => ?_⟩, fun y hy => ?_⟩
  · by_contra hn
    exact absurd ((hb1 y).trans (hge' y hn)) (not_le.2 h)
  · have hn : y ∉ Ω := fun h => (hneg y h).ne hy
    have hbz : b y = 0 := le_antisymm (hy ▸ hge' y hn) (hb1 y)
    have hc : y ∈ closure Ω := by
      by_contra h
      exact Function.mem_support.1 (hb.symm ▸ h : y ∈ Function.support b) hbz
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 (ht ⟨hc, by rwa [ho.interior_eq]⟩)
    have hpos : 0 < η i y := (h0 i y).lt_of_ne' hiy
    have hyU : y ∈ U i := hs i (subset_tsupport _ hiy)
    have hpz : p i y = 0 := by
      have := le_antisymm (by linarith [hge y hn i hi, hb1 y]) (hout y hn i)
      exact (mul_eq_zero.1 this).resolve_left hiy
    have hpd : DifferentiableAt ℝ (p i) y := (hp i).differentiable (by norm_num) y
    have hηd : DifferentiableAt ℝ (η i) y := (hη i).differentiable (by norm_num) y
    refine def_der (ν := ν i) (hρ.differentiable (by norm_num) y) (hηd.mul hpd) hy
      (by simp [hpz]) ?_ ?_
    · rw [fderiv_mul hηd hpd, hpz]
      simpa using mul_pos hpos (hpν i y hyU)
    have hl : Tendsto (fun s : ℝ => y + s • ν i) (𝓝 0) (𝓝 y) := by
      have : Continuous fun s : ℝ => y + s • ν i := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [nhdsWithin_le_nhds (hl ((hU i).mem_nhds hyU)), def_pos hpd hpz (hpν i y hyU)]
      with s hsU hs0
    have e2 : y + s • ν i ∉ Ω := fun h => ((hΩp i _ hsU).1 h).not_gt hs0
    exact (le_add_of_nonneg_right (hb1 _)).trans (hge _ e2 i hi)

end

/-! ### Density of smooth functions in `H¹(Ω)` -/

section

variable {dm : ℕ}

section GeoTools

open Function Metric
open scoped Convolution

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-- Smooth compactly supported functions. -/
private def GeoTest (ψ : (ℝ^N) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- `G` is the weak gradient (as a vector field) of `f` on `U`. -/
private def GeoWG (U : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn G U ∧
    ∀ ψ : (ℝ^N) → ℝ, GeoTest ψ → tsupport ψ ⊆ U → ∀ v : ℝ^N,
      ∫ x in U, f x * fderiv ℝ ψ x v = -∫ x in U, ⟪G x, v⟫ * ψ x

/-- `f ∈ W^{1,p}(U)` with weak gradient `G`. -/
private def GeoW1 (p : ℝ≥0∞) (U : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  MemLp f p (𝓛 U) ∧ GeoWG U f G ∧ MemLp G p (𝓛 U)

/-- Bounded `C²` domain `{ρ < 0}`. -/
private def GeoC2 (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- Classical gradients are weak gradients. -/
private theorem geo_wg_smooth {f : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x) (hG : Continuous G) (U : Set (ℝ^N)) :
    GeoWG U f G := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  refine ⟨hfc.locallyIntegrable.locallyIntegrableOn U, hG.locallyIntegrable.locallyIntegrableOn U,
    ?_⟩
  intro ψ hψ hsupp v
  have hψc : Continuous ψ := hψ.1.continuous
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hdψc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : ∀ x, fderiv ℝ f x v = ⟪G x, v⟫ := fun x => by rw [(hf x).fderiv]; rfl
  have hGv : Continuous fun x => ⟪G x, v⟫ := hG.inner continuous_const
  have hcs1 : HasCompactSupport fun x => f x * fderiv ℝ ψ x v :=
    (hψ.2.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hcs2 : HasCompactSupport fun x => ⟪G x, v⟫ * ψ x := hψ.2.mul_left
  have hcs3 : HasCompactSupport fun x => f x * ψ x := hψ.2.mul_left
  have hout : ∀ x, x ∉ U → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun h => hx (hsupp h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx',
      by_contra fun h => hx' (support_fderiv_subset ℝ h)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).2],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).1]]
  have i2 : Integrable (fun x => ⟪G x, v⟫ * ψ x) (volume : Measure (ℝ^N)) :=
    (hGv.mul hψc).integrable_of_hasCompactSupport hcs2
  have i1 : Integrable (fun x => f x * fderiv ℝ ψ x v) (volume : Measure (ℝ^N)) :=
    (hfc.mul hdψc).integrable_of_hasCompactSupport hcs1
  have i3 : Integrable (fun x => f x * ψ x) (volume : Measure (ℝ^N)) :=
    (hfc.mul hψc).integrable_of_hasCompactSupport hcs3
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := ψ)
    (v := v) (by simpa only [hdf] using i2) i1 i3
    (fun x _ => (hf x).differentiableAt) (fun x _ => hψd x)
  simpa only [hdf] using h

private lemma geo_a_open {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : GeoC2 Ω ρ) : IsOpen Ω := by
  rw [h.2.2.2.1]
  exact isOpen_lt h.2.2.1.continuous continuous_const

private lemma geo_a_line {ρ : (ℝ^N) → ℝ} (hρ : ContDiff ℝ 2 ρ) {x w : ℝ^N} (hx : ρ x ≤ 0)
    (hw : ∀ θ ∈ Icc (0 : ℝ) 1, fderiv ℝ ρ (x + θ • w) w < 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ρ (x + t • w) < 0 := by
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => ρ (x + θ • w)) (fderiv ℝ ρ (x + θ • w) w) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => x + θ • w) w θ := by
      simpa using ((hasDerivAt_id θ).smul_const w).const_add x
    exact ((hρ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ h1
  have hanti : StrictAntiOn (fun θ : ℝ => ρ (x + θ • w)) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
    intro θ hθ
    rw [(hd θ).deriv]
    exact hw θ (interior_subset hθ)
  have := hanti (left_mem_Icc.2 zero_le_one) ⟨ht.1.le, ht.2⟩ ht.1
  simp only [zero_smul, add_zero] at this
  linarith

private theorem geo_cone {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : GeoC2 Ω ρ) {b : ℝ^N}
    (hb : b ∈ closure Ω) : ∃ r > 0, ∃ a : ℝ^N, ∃ δ > 0, ∀ x ∈ closure Ω ∩ ball b r,
      ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω := by
  have hO := geo_a_open h
  obtain ⟨-, -, hρ, hΩ, hD⟩ := h
  have hcl : closure Ω ⊆ {x | ρ x ≤ 0} := by
    apply closure_minimal _ (isClosed_le hρ.continuous continuous_const)
    rw [hΩ]
    intro x hx
    exact (show ρ x < 0 from hx).le
  have hnear (x w : ℝ^N) (e R W : ℝ) (hx : x ∈ ball b R) (hw : ‖w‖ < W) (hRW : R + W ≤ e)
      (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : x + θ • w ∈ ball b e := by
    have h1 : ‖θ • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg w) hθ.2
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h2 : ‖x + θ • w - b‖ ≤ ‖x - b‖ + ‖θ • w‖ := by
      rw [show x + θ • w - b = (x - b) + θ • w by abel]
      exact norm_add_le _ _
    linarith
  rcases lt_or_eq_of_le (show ρ b ≤ 0 from hcl hb) with hlt | heq
  · obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hO b (by rw [hΩ]; exact hlt)
    refine ⟨e / 2, half_pos he, 0, e / 2, half_pos he, fun x hx w hw t ht => ?_⟩
    exact hball (hnear x w e (e / 2) (e / 2) hx.2 (mem_ball_zero_iff.mp hw) (by linarith) t
      ⟨ht.1.le, ht.2⟩)
  · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ρ b v < 0 := by
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ρ b v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hD b heq (ContinuousLinearMap.ext hc)
      rcases lt_or_gt_of_ne hv with h1 | h1
      · exact ⟨v, h1⟩
      · exact ⟨-v, by simpa using h1⟩
    have hc : Continuous (fun p : (ℝ^N) × (ℝ^N) => fderiv ℝ ρ p.1 p.2) :=
      hρ.continuous_fderiv_apply (by simp)
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) (b, v) hv
    have hpos : 0 < ‖v‖ + e := by positivity
    obtain ⟨s, hs, hse⟩ : ∃ s > 0, s * (‖v‖ + e) = e / 2 :=
      ⟨e / (2 * (‖v‖ + e)), by positivity, by field_simp⟩
    have hball' (p q : ℝ^N) (hp : p ∈ ball b e) (hq : q ∈ ball v e) : fderiv ℝ ρ p q < 0 := by
      have h1 : (p, q) ∈ ball (b, v) e := by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hp hq
      have h2 : (p, q) ∈ {p : (ℝ^N) × (ℝ^N) | fderiv ℝ ρ p.1 p.2 < 0} := hball h1
      exact h2
    refine ⟨e / 2, half_pos he, s • v, s * e, by positivity, fun x hx w hw t ht => ?_⟩
    have hw' : s⁻¹ • w ∈ ball v e := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have h1 : s⁻¹ • w - v = s⁻¹ • (w - s • v) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
      exact hw
    have hwn : ‖w‖ < e / 2 := by
      rw [← hse, mul_add]
      rw [mem_ball, dist_eq_norm] at hw
      have h1 : ‖w‖ ≤ ‖w - s • v‖ + ‖s • v‖ := by
        simpa using norm_add_le (w - s • v) (s • v)
      rw [norm_smul, Real.norm_of_nonneg hs.le] at h1
      linarith
    rw [hΩ]
    apply geo_a_line hρ (hcl hx.1) _ ht
    intro θ hθ
    have h3 := hball' (x + θ • w) (s⁻¹ • w)
      (hnear x w e (e / 2) (e / 2) hx.2 hwn (by linarith) θ hθ) hw'
    rw [map_smul, smul_eq_mul] at h3
    exact neg_of_mul_neg_right h3 (inv_nonneg.2 hs.le)

/-- `Σ a_i` tends to zero in `L²` when each term does. -/
private lemma geo_a_sum {ι : Type*} [Fintype ι] {μ : Measure (ℝ^N)} {g : ι → ℕ → (ℝ^N) → ℝ}
    (hg : ∀ i, Tendsto (fun n => eLpNorm (g i n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (∑ i, g i n) 2 μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ∑ i, eLpNorm (g i n) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hg i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    (fun n => eLpNorm_sum_le (by norm_num))

/-- Multiplication by a bounded function supported in `S`. -/
private lemma geo_a_mul {Ω S : Set (ℝ^N)} (hS : MeasurableSet S)
    {g : ℕ → (ℝ^N) → ℝ} {c : (ℝ^N) → ℝ} {C : ℝ} (hc : ∀ x, |c x| ≤ C) (hcS : ∀ x ∉ S, c x = 0)
    (hm : ∀ n, AEStronglyMeasurable (fun x => c x * g n x) (𝓛 Ω))
    (hg : Tendsto (fun n => eLpNorm (g n) 2 (𝓛 (Ω ∩ S))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => c x * g n x) 2 (𝓛 Ω)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ofReal C * eLpNorm (g n) 2 (𝓛 (Ω ∩ S)))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    (fun n => ?_)
  have h1 : eLpNorm (fun x => c x * g n x) 2 (𝓛 Ω) =
      eLpNorm (fun x => c x * g n x) 2 (𝓛 (Ω ∩ S)) := by
    have h2 : (fun x => c x * g n x) = S.indicator (fun x => c x * g n x) := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hcS x hx, zero_mul]
    conv_lhs => rw [h2]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
      Measure.restrict_restrict hS, inter_comm]
  rw [h1]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hm n).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

/-- Differentiating a one-sided mollification. -/
private lemma geo_a_deriv {Ω : Set (ℝ^N)} (hΩ : IsOpen Ω) {f K : (ℝ^N) → ℝ} {Df : (ℝ^N) → ℝ^N}
    (hf : GeoW1 2 Ω f Df) (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {x : ℝ^N}
    (hs : tsupport (fun y => K (x - y)) ⊆ Ω) (v : ℝ^N) :
    fderiv ℝ (Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x v =
      (Ω.indicator (fun y => ⟪Df y, v⟫) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x := by
  have hloc : LocallyIntegrable (Ω.indicator f) volume :=
    ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr
      hf.1).locallyIntegrable (by norm_num)
  have hconv (g B : (ℝ^N) → ℝ) : (Ω.indicator g ⋆[ContinuousLinearMap.lsmul ℝ ℝ] B) x =
      ∫ y in Ω, g y * B (x - y) := by
    rw [convolution_lsmul, ← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [hy, smul_eq_mul]
  have h1 : fderiv ℝ (Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x v =
      (Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => fderiv ℝ K y v)) x := by
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc
      (hK.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hloc (hc.fderiv ℝ)
        (hK.continuous_fderiv (by simp))]
  have hd (y : ℝ^N) : fderiv ℝ (fun y => K (x - y)) y v = -fderiv ℝ K (x - y) v := by
    have hs : HasFDerivAt (fun z : ℝ^N => x - z) (-ContinuousLinearMap.id ℝ (ℝ^N)) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    have hD := ((hK.differentiable (by simp) (x - y)).hasFDerivAt.comp y hs)
    have hD' : HasFDerivAt (fun y => K (x - y)) _ y := hD
    rw [hD'.fderiv]
    simp
  have h := hf.2.1.2.2 (fun y => K (x - y)) ⟨hK.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x)⟩ hs v
  rw [h1, hconv, hconv]
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

open MathlibExt.Analysis.PDE.WeakMollification in
private lemma geo_a_lim {Ω : Set (ℝ^N)} (hO : IsOpen Ω) {ψ : (ℝ^N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψn : ∀ y, 0 ≤ ψ y) (hψm : ∫ y, ψ y = 1) {a : ℝ^N} {δ : ℝ}
    (hψs : tsupport ψ ⊆ ball a δ) {g : (ℝ^N) → ℝ} (hg : MemLp g 2 (𝓛 Ω)) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => (Ω.indicator g ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      inward_kernel ψ (((n : ℝ) + 2)⁻¹)) x - g x) 2 (𝓛 Ω)) atTop (𝓝 0) := by
  have h1 := (smooth_tendsto (p := 2) (by norm_num) (by norm_num)
    ((memLp_indicator_iff_restrict hO.measurableSet.nullMeasurableSet).mpr hg)
    hψ hψc hψn hψm hψs).comp scale_sequence.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    (fun n => ?_)
  have h2 := eLpNorm_mono_measure (p := 2) (μ := volume)
    (Ω.indicator g ⋆[ContinuousLinearMap.lsmul ℝ ℝ] inward_kernel ψ (((n : ℝ) + 2)⁻¹) -
      Ω.indicator g)
      (Measure.restrict_le_self (s := Ω))
  refine le_trans (le_of_eq ?_) h2
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp [Pi.sub_apply, indicator_of_mem hx]

open MathlibExt.Analysis.PDE.WeakMollification in
private lemma geo_a_lim_deriv {Ω S : Set (ℝ^N)} (hO : IsOpen Ω) (hS : MeasurableSet S)
    {ψ : (ℝ^N) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψn : ∀ y, 0 ≤ ψ y)
    (hψm : ∫ y, ψ y = 1) {a : ℝ^N} {δ : ℝ} (hψs : tsupport ψ ⊆ ball a δ)
    (hcone : ∀ x ∈ Ω ∩ S, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {f : (ℝ^N) → ℝ} {Df : (ℝ^N) → ℝ^N} (hf : GeoW1 2 Ω f Df) (v : ℝ^N) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => fderiv ℝ (Ω.indicator f
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] inward_kernel ψ (((n : ℝ) + 2)⁻¹)) x v - ⟪Df x, v⟫) 2
        (𝓛 (Ω ∩ S))) atTop (𝓝 0) := by
  have hv : MemLp (fun x => ⟪Df x, v⟫) 2 (𝓛 Ω) := hf.2.2.inner_const v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (geo_a_lim hO hψ hψc hψn hψm hψs hv) (fun _ => zero_le) (fun n => ?_)
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _
    (Measure.restrict_mono (s := Ω ∩ S) (s' := Ω) inter_subset_left le_rfl))
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (hO.measurableSet.inter hS)] with x hx
  have ht := scale_sequence.1 n
  have hK := inward_kernel_properties hψ hψc hψn hψm ht.1
  have hsup := inward_kernel_supported ht.1
    (fun w hw => hcone x hx w hw _ ⟨ht.1, ht.2.trans (by norm_num)⟩) hψs
  rw [geo_a_deriv hO hf hK.1 hK.2.1 hsup v]

open MathlibExt.Analysis.PDE.WeakMollification in
private lemma geo_a_test {Ω : Set (ℝ^N)} (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω)
    {ψ : (ℝ^N) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψn : ∀ y, 0 ≤ ψ y)
    (hψm : ∫ y, ψ y = 1) {f : (ℝ^N) → ℝ} (hf : MemLp f 2 (𝓛 Ω)) (n : ℕ) :
    GeoTest (Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      inward_kernel ψ (((n : ℝ) + 2)⁻¹)) := by
  have hK := inward_kernel_properties hψ hψc hψn hψm (scale_sequence.1 n).1
  have hF : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hO.measurableSet.nullMeasurableSet).mpr hf
  have hcF : HasCompactSupport (Ω.indicator f) :=
    HasCompactSupport.of_support_subset_isCompact hB.isCompact_closure
      ((support_indicator_subset).trans subset_closure)
  exact ⟨hK.2.1.contDiff_convolution_right _ (hF.locallyIntegrable (by norm_num)) hK.1,
    hcF.convolution _ hK.2.1⟩

open MathlibExt.Analysis.PDE.WeakMollification in
private lemma geo_a_local {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : GeoC2 Ω ρ) {f : (ℝ^N) → ℝ}
    {Df : (ℝ^N) → ℝ^N} (hf : GeoW1 2 Ω f Df) {b : ℝ^N} (hb : b ∈ closure Ω) :
    ∃ r > 0, ∃ u : ℕ → (ℝ^N) → ℝ, (∀ n, GeoTest (u n)) ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 (𝓛 Ω)) atTop (𝓝 0) ∧
      ∀ v : ℝ^N, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (u n) x v - ⟪Df x, v⟫) 2
        (𝓛 (Ω ∩ ball b r))) atTop (𝓝 0) := by
  have hO := geo_a_open h
  obtain ⟨r, hr, a, δ, hδ, hcone⟩ := geo_cone h hb
  obtain ⟨ψ, hψ, hψc, hψn, hψm, hψs⟩ := unit_mass_in_ball a hδ
  exact ⟨r, hr, _, geo_a_test hO h.2.1 hψ hψc hψn hψm hf.1, geo_a_lim hO hψ hψc hψn hψm hψs hf.1,
    geo_a_lim_deriv hO measurableSet_ball hψ hψc hψn hψm hψs
      (fun x hx => hcone x ⟨subset_closure hx.1, hx.2⟩) hf⟩

/-- A finite smooth partition of unity on `closure Ω`. -/
private lemma geo_a_partition {Ω : Set (ℝ^N)} (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω)
    {r : closure Ω → ℝ} (hr : ∀ b, 0 < r b) :
    ∃ (I : Finset (closure Ω)) (χ : I → (ℝ^N) → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ ball (i : closure Ω) (r i)) ∧ (∀ i x, |χ i x| ≤ 1) ∧
      (∀ x ∈ Ω, ∑ i, χ i x = 1) ∧ ∀ x ∈ Ω, ∀ v, ∑ i, fderiv ℝ (χ i) x v = 0 := by
  obtain ⟨I, hI⟩ := hB.isCompact_closure.elim_finite_subcover
    (fun b : closure Ω => ball (b : ℝ^N) (r b))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (ℝ^N)) (isClosed_closure (s := Ω))
    (fun i : I => ball ((i : closure Ω) : ℝ^N) (r i)) (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  have hsm (i : I) : ContDiff ℝ ∞ (χ i) := (χ i).contMDiff.contDiff
  have hsum : ∀ x ∈ Ω, ∑ i, χ i x = 1 := by
    intro x hx
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (subset_closure hx)
  refine ⟨I, fun i => χ i, hsm, hχ, fun i x => ?_, hsum, fun x hx v => ?_⟩
  · rw [abs_of_nonneg (χ.nonneg i x)]
    exact χ.le_one i x
  · have h1 : (fun y => ∑ i, χ i y) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hO.mem_nhds hx] with y hy using hsum y hy
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    have h3 : fderiv ℝ (fun y => ∑ i, χ i y) x = ∑ i, fderiv ℝ (χ i) x :=
      fderiv_fun_sum fun i _ => (hsm i).differentiable (by simp) x
    rw [h3] at h2
    simpa using congrArg (fun L => L v) h2

private lemma geo_a_grad (g : (ℝ^N) → ℝ) (x v : ℝ^N) : ⟪gradient g x, v⟫ = fderiv ℝ g x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Componentwise `L²` convergence of vector fields. -/
private lemma geo_a_vec {μ : Measure (ℝ^N)} {V : ℕ → (ℝ^N) → ℝ^N}
    (hm : ∀ n, AEStronglyMeasurable (V n) μ)
    (hV : ∀ i, Tendsto (fun n => eLpNorm (fun x => ⟪V n x, EuclideanSpace.single i 1⟫) 2 μ)
      atTop (𝓝 0)) : Tendsto (fun n => eLpNorm (V n) 2 μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ∑ i : Fin N, eLpNorm (fun x => ⟪V n x, EuclideanSpace.single i 1⟫)
      2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hV i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    (fun n => ?_)
  have h1 : V n = ∑ i : Fin N, fun x => ⟪V n x, 𝐞 i⟫ •
      (𝐞 i : ℝ^N) := by
    funext x
    ext j
    simp [EuclideanSpace.inner_single_right, Finset.sum_apply, Pi.single_apply]
  have hi (i : Fin N) : AEStronglyMeasurable
      (fun x => ⟪V n x, 𝐞 i⟫) μ := (hm n).inner_const
  conv_lhs => rw [h1]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  apply eLpNorm_congr_norm_ae
  · exact (hi i).smul_const _
  · exact hi i
  · refine Eventually.of_forall fun x => ?_
    simp [norm_smul]

private lemma geo_a_test_meas {u : (ℝ^N) → ℝ} (hu : GeoTest u) (v : ℝ^N)
    (μ : Measure (ℝ^N)) : AEStronglyMeasurable u μ ∧
      AEStronglyMeasurable (fun x => fderiv ℝ u x v) μ :=
  ⟨hu.1.continuous.aestronglyMeasurable,
    ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable⟩

private theorem geo_density {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : GeoC2 Ω ρ) {f : (ℝ^N) → ℝ}
    {Df : (ℝ^N) → ℝ^N} (hf : GeoW1 2 Ω f Df) :
    ∃ ψ : ℕ → (ℝ^N) → ℝ, (∀ n, GeoTest (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - f) 2 (𝓛 Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - Df) 2 (𝓛 Ω)) atTop (𝓝 0) := by
  have hO := geo_a_open h
  choose r hr u hu hu0 hu1 using fun b : closure Ω => geo_a_local h hf b.2
  obtain ⟨I, χ, hχ, hχs, hχ1, hsum, hdsum⟩ := geo_a_partition hO h.2.1 hr
  have hfm := hf.1.aestronglyMeasurable
  have hDm (v : ℝ^N) := hf.2.2.aestronglyMeasurable.inner_const (𝕜 := ℝ) (c := v)
  have hχcs (i : I) : HasCompactSupport (χ i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ (r i))
      ((subset_tsupport _).trans ((hχs i).trans ball_subset_closedBall))
  have hψ (n : ℕ) : GeoTest (fun x => ∑ i, χ i x * u i n x) :=
    ⟨ContDiff.sum fun i _ => (hχ i).mul (hu i n).1, by
      have h1 : HasCompactSupport (∑ i, fun x => χ i x * u i n x) :=
        HasCompactSupport.finset_sum fun i _ => (hχcs i).mul_right
      convert h1 using 1
      funext x
      simp⟩
  have hfd (n : ℕ) (x v : ℝ^N) : fderiv ℝ (fun x => ∑ i, χ i x * u i n x) x v =
      ∑ i, (χ i x * fderiv ℝ (u i n) x v + fderiv ℝ (χ i) x v * u i n x) := by
    rw [fderiv_fun_sum (fun i _ => ((hχ i).mul (hu i n).1).differentiable (by simp) x)]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul ((hχ i).differentiable (by simp) x)
      ((hu i n).1.differentiable (by simp) x)]
    simp [mul_comm]
  refine ⟨fun n x => ∑ i, χ i x * u i n x, hψ, ?_, ?_⟩
  · have h1 : Tendsto (fun n => eLpNorm (∑ i, fun x => χ i x * (u i n x - f x)) 2
        (𝓛 Ω)) atTop (𝓝 0) := by
      refine geo_a_sum (g := fun i n x => χ i x * (u i n x - f x)) fun i => ?_
      refine geo_a_mul MeasurableSet.univ (hχ1 i) (by simp) (fun n => ?_) (by simpa using hu0 i)
      exact (hχ i).continuous.aestronglyMeasurable.mul ((geo_a_test_meas (hu i n) 0 _).1.sub hfm)
    refine h1.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    simp only [Finset.sum_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum x hx, one_mul]
  · apply geo_a_vec
    · intro n
      refine AEStronglyMeasurable.sub ?_ hf.2.2.aestronglyMeasurable
      exact ((InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp
        ((hψ n).1.continuous_fderiv (by simp))).aestronglyMeasurable
    intro j
    generalize 𝐞 j = v
    have h1 : Tendsto (fun n => eLpNorm (∑ i, fun x => χ i x *
        (fderiv ℝ (u i n) x v - ⟪Df x, v⟫)) 2 (𝓛 Ω)) atTop (𝓝 0) := by
      refine geo_a_sum (g := fun i n x => χ i x * (fderiv ℝ (u i n) x v - ⟪Df x, v⟫)) fun i => ?_
      refine geo_a_mul measurableSet_ball (hχ1 i) (fun x hx => ?_) (fun n => ?_) (hu1 i v)
      · exact image_eq_zero_of_notMem_tsupport fun hx' => hx (hχs i hx')
      · exact (hχ i).continuous.aestronglyMeasurable.mul
          ((geo_a_test_meas (hu i n) v _).2.sub (hDm v))
    have h2 : Tendsto (fun n => eLpNorm (∑ i, fun x => fderiv ℝ (χ i) x v * (u i n x - f x)) 2
        (𝓛 Ω)) atTop (𝓝 0) := by
      refine geo_a_sum (g := fun i n x => fderiv ℝ (χ i) x v * (u i n x - f x)) fun i => ?_
      have hc : Continuous fun x => fderiv ℝ (χ i) x v :=
        ((hχ i).continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨C, hC⟩ := ((hχcs i).fderiv_apply ℝ v).exists_bound_of_continuous hc
      refine geo_a_mul MeasurableSet.univ hC (by simp) (fun n => ?_) (by simpa using hu0 i)
      exact hc.aestronglyMeasurable.mul ((geo_a_test_meas (hu i n) 0 _).1.sub hfm)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      (fun n => ?_)
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le (by norm_num))
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    have h4 := hdsum x hx v
    simp only [Pi.sub_apply, inner_sub_left, geo_a_grad, hfd, Pi.add_apply, Finset.sum_apply,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum x hx, h4]
    ring

private lemma geo_c_grad {ψ : (ℝ^N) → ℝ} (h : GeoTest ψ) :
    Continuous (gradient ψ) ∧ ∀ x, HasFDerivAt ψ (innerSL ℝ (gradient ψ x)) x := by
  constructor
  · exact (InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp
      (h.1.continuous_fderiv (by simp))
  · intro x
    exact ((h.1.differentiable (by simp)) x).hasGradientAt.hasFDerivAt

private lemma geo_c_cont_memLp {Ω : Set (ℝ^N)} (hb : Bornology.IsBounded Ω) {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] {g : (ℝ^N) → E} (hg : Continuous g)
    (p : ℝ≥0∞) : MemLp g p (𝓛 Ω) := by
  have : IsFiniteMeasure (𝓛 (closure Ω)) :=
    isFiniteMeasure_restrict.2 hb.closure.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have : MemLp g p (𝓛 (closure Ω)) :=
    MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_iff' isClosed_closure.measurableSet).2 (ae_of_all _ hC))
  exact this.mono_measure (Measure.restrict_mono subset_closure le_rfl)

end GeoTools

private lemma geo_dir (ψ : Sp dm → ℝ) (x v : Sp dm) :
    fderiv ℝ ψ x v = ∑ i, v i * ∂ₚ i ψ x := by
  have h : v = ∑ i, v i • (𝐞 i : Sp dm) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private lemma geo_inner (a v : Sp dm) : ⟪a, v⟫ = ∑ i, v i * a i := by
  simp [PiLp.inner_apply]

private lemma geo_vec {μ : Measure (Sp dm)} {g : Fin dm → Sp dm → ℝ} (h : ∀ i, MemLp (g i) 2 μ) :
    MemLp (fun x => (WithLp.toLp 2 fun i => g i x : Sp dm)) 2 μ :=
  memLp_piLp_iff.2 h

private lemma geo_to_vec {Ω : Set (Sp dm)} {f : Sp dm → ℝ} {g : Fin dm → Sp dm → ℝ}
    (hf : MemLp f 2 (𝓛 Ω)) (hg : ∀ i, MemLp (g i) 2 (𝓛 Ω))
    (h : ∀ i, IsWeakPartialDerivOn Ω i f (g i)) :
    GeoW1 2 Ω f (fun x => WithLp.toLp 2 fun i => g i x) := by
  have hv := geo_vec hg
  have l1 := locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  have l2 := locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable (by norm_num))
  refine ⟨hf, ⟨l1, l2, fun ψ hψ hs v => ?_⟩, hv⟩
  have ht := test_memLp (Ω := Ω) hψ.1 hψ.2
  have i1 (i : Fin dm) : Integrable (fun x => f x * ∂ₚ i ψ x) (𝓛 Ω) :=
    hf.integrable_mul (ht.2 i)
  have i2 (i : Fin dm) : Integrable (fun x => g i x * ψ x) (𝓛 Ω) :=
    (hg i).integrable_mul ht.1
  have e1 : ∫ x in Ω, f x * fderiv ℝ ψ x v = ∑ i, v i * ∫ x in Ω, f x * ∂ₚ i ψ x := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (i1 i).const_mul _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [geo_dir, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∫ x in Ω, ⟪(WithLp.toLp 2 fun i => g i x : Sp dm), v⟫ * ψ x =
      ∑ i, v i * ∫ x in Ω, g i x * ψ x := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (i2 i).const_mul _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [geo_inner, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h i ψ ⟨hψ.1, hψ.2, hs⟩, mul_neg]

/-- Elements of `H¹(Ω)` from functions. -/
private lemma geo_mkVV {Ω : Set (Sp dm)} {f : Sp dm → ℝ} {g : Fin dm → Sp dm → ℝ}
    (hf : MemLp f 2 (𝓛 Ω)) (hg : ∀ i, MemLp (g i) 2 (𝓛 Ω))
    (h : ∀ i, IsWeakPartialDerivOn Ω i f (g i)) :
    ∃ w : VV Ω, inc Ω w = mk Ω f ∧ ∀ i, gr Ω w i = mk Ω (g i) := by
  refine ⟨⟨WithLp.toLp 2 (mk Ω f, WithLp.toLp 2 fun i => mk Ω (g i)), ?_⟩, rfl, fun i => rfl⟩
  refine (mem_gradSub _).2 fun i ψ hψ => ?_
  have e1 : ∫ x in Ω, mk Ω f x * ∂ₚ i ψ x = ∫ x in Ω, f x * ∂ₚ i ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [mk_ae hf] with x hx
    rw [hx]
  have e2 : ∫ x in Ω, mk Ω (g i) x * ψ x = ∫ x in Ω, g i x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [mk_ae (hg i)] with x hx
    rw [hx]
  exact e1.trans ((h i ψ hψ).trans (congrArg Neg.neg e2.symm))

private lemma geo_vv_vec {Ω : Set (Sp dm)} (v : VV Ω) :
    GeoW1 2 Ω (inc Ω v) (fun x => WithLp.toLp 2 fun i => gr Ω v i x) :=
  geo_to_vec (Lp.memLp _) (fun _ => Lp.memLp _) (vv_weak v)

private theorem res_ex {Ω : Set (Sp dm)} (hΩ : IsOpen Ω) {ζ : Sp dm → ℝ} (h1 : ContDiff ℝ ∞ ζ)
    (h2 : HasCompactSupport ζ) : ∃ w : VV Ω, IsRes Ω ζ w := by
  have _ := hΩ
  have ht := test_memLp (Ω := Ω) h1 h2
  obtain ⟨c, e⟩ := geo_c_grad ⟨h1, h2⟩
  have hw := geo_wg_smooth e c Ω
  obtain ⟨w, a, b⟩ := geo_mkVV ht.1 ht.2 fun i ψ hψ => by
    have h3 := hw.2.2 ψ ⟨hψ.1, hψ.2.1⟩ hψ.2.2 (EuclideanSpace.single i 1)
    simp only [geo_a_grad] at h3
    exact h3
  exact ⟨w, h1, h2, a, b⟩

/-- An `L²` function orthogonal to all test functions vanishes. -/
private lemma geo_zero {Ω : Set (Sp dm)} (hΩ : IsOpen Ω) (f : HH Ω)
    (h : ∀ ζ, IsTestFunctionOn Ω ζ → ∫ x in Ω, f x * ζ x = 0) : f = 0 := by
  have hz : ∀ ζ : Sp dm → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
      ∫ x, ζ x • f x = 0 := by
    intro ζ h1 h2 h3
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (h3 hx'), zero_smul], ← h ζ ⟨h1, h2, h3⟩]
    exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])
  have hl : LocallyIntegrableOn f Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp f).locallyIntegrable (by norm_num))
  have h5 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl hz
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 h5, Lp.coeFn_zero ℝ 2
    (𝓛 Ω)] with x hx hx'
  rw [hx, hx']
  rfl

private theorem gel {Ω : Set (Sp dm)} (hΩ : IsOpen Ω) :
    Gel (H := HH Ω) (V := VV Ω) (K := KK Ω) (inc Ω) (gr Ω) := by
  refine ⟨vv_nsq, ?_⟩
  have h1 : Dense ((LinearMap.range (inc Ω).toLinearMap : Submodule ℝ (HH Ω)) : Set (HH Ω)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    refine fun f hf => geo_zero hΩ f fun ζ hζ => ?_
    obtain ⟨v, -, -, hv, -⟩ := res_ex hΩ hζ.1 hζ.2.1
    have h4 := (Submodule.mem_orthogonal _ _).1 hf (inc Ω v) ⟨v, rfl⟩
    rw [hv, hh_inner] at h4
    rw [← h4]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae (test_memLp (Ω := Ω) hζ.1 hζ.2.1).1] with x hx
    rw [hx, mul_comm]
  exact h1

private theorem inc_inj {Ω : Set (Sp dm)} (hΩ : IsOpen Ω) : Function.Injective (inc Ω) := by
  intro u w h
  have h0 : inc Ω (u - w) = 0 := by rw [map_sub, h, sub_self]
  refine sub_eq_zero.1 (vv_ext (h0.trans (map_zero _).symm) ?_)
  rw [map_zero]
  ext1 i
  refine geo_zero hΩ _ fun ζ hζ => ?_
  have h1 := vv_weak (u - w) i ζ hζ
  have h2 : ∫ x in Ω, inc Ω (u - w) x * ∂ₚ i ζ x = 0 := by
    rw [h0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x hx
    rw [hx]
    simp
  rw [h2] at h1
  linarith

private theorem res_bd {Ω : Set (Sp dm)} {ζ : Sp dm → ℝ} {w : VV Ω} (h : IsRes Ω ζ w) :
    Bd Ω w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht := test_memLp (Ω := Ω) h1 h2
  obtain ⟨A, hA⟩ := h1.continuous.bounded_above_of_compact_support h2
  have hc (i : Fin dm) : ∃ C, ∀ x, ‖∂ₚ i ζ x‖ ≤ C :=
    Continuous.bounded_above_of_compact_support
      ((h1.continuous_fderiv (by simp)).clm_apply continuous_const) (h2.fderiv_apply (𝕜 := ℝ) _)
  choose C hC using hc
  refine ⟨A + ∑ i, |C i|, ?_, fun i => ?_⟩
  · rw [h3]
    filter_upwards [mk_ae ht.1] with x hx
    rw [hx]
    exact (hA x).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
  · rw [h4]
    filter_upwards [mk_ae (ht.2 i)] with x hx
    rw [hx]
    have h5 := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h6 : |∂ₚ i ζ x| ≤ C i := hC i x
    have h7 := (norm_nonneg _).trans (hA x)
    linarith [le_abs_self (C i)]

private lemma geo_dist {Ω : Set (Sp dm)} {f : Sp dm → ℝ} (hf : MemLp f 2 (𝓛 Ω))
    (g : HH Ω) : ‖mk Ω f - g‖ = (eLpNorm (fun x => f x - g x) 2 (𝓛 Ω)).toReal := by
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (mk Ω f) g, mk_ae hf] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

private lemma geo_near_i {Ω : Set (Sp dm)} (hb : Bornology.IsBounded Ω) (v : VV Ω)
    {ψ : Sp dm → ℝ} (hψ : GeoTest ψ) (i : Fin dm) :
    ‖mk Ω (∂ₚ i ψ) - gr Ω v i‖ ≤ (eLpNorm (gradient ψ -
      fun x => (WithLp.toLp 2 fun i => gr Ω v i x : Sp dm)) 2 (𝓛 Ω)).toReal := by
  have ht := (test_memLp (Ω := Ω) hψ.1 hψ.2).2 i
  have h5 : MemLp (gradient ψ - fun x => (WithLp.toLp 2 fun i => gr Ω v i x : Sp dm)) 2
      (𝓛 Ω) :=
    (geo_c_cont_memLp hb (geo_c_grad hψ).1 2).sub (geo_vv_vec v).2.2
  rw [geo_dist ht]
  refine ENNReal.toReal_mono h5.ne (eLpNorm_mono_ae
    (ht.aestronglyMeasurable.sub (Lp.memLp _).aestronglyMeasurable) (.of_forall fun x => ?_))
  have h6 := geo_a_grad ψ x (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h6
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  congr 1
  simp only [Pi.sub_apply, PiLp.sub_apply, h6]
  rfl

private lemma geo_near {Ω : Set (Sp dm)} (hb : Bornology.IsBounded Ω) {v w : VV Ω}
    {ψ : Sp dm → ℝ} (hψ : GeoTest ψ) (hw : inc Ω w = mk Ω ψ)
    (hw' : ∀ i, gr Ω w i = mk Ω (∂ₚ i ψ)) :
    ‖w - v‖ ^ 2 ≤ (eLpNorm (ψ - (inc Ω v : Sp dm → ℝ)) 2 (𝓛 Ω)).toReal ^ 2 +
      ∑ _i : Fin dm, (eLpNorm (gradient ψ - fun x =>
        (WithLp.toLp 2 fun i => gr Ω v i x : Sp dm)) 2 (𝓛 Ω)).toReal ^ 2 := by
  rw [vv_nsq, PiLp.norm_sq_eq_of_L2]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [map_sub, hw, geo_dist (test_memLp (Ω := Ω) hψ.1 hψ.2).1]
    rfl
  · have h4 : gr Ω (w - v) i = mk Ω (∂ₚ i ψ) - gr Ω v i := by
      rw [map_sub, ← hw']
      rfl
    rw [h4]
    exact pow_le_pow_left₀ (norm_nonneg _) (geo_near_i hb v hψ i) 2

private theorem density {Ω : Set (Sp dm)} (hΩ : Dm Ω) (v : VV Ω) {η : ℝ} (hη :
    0 < η) :
    ∃ ζ w, IsRes Ω ζ w ∧ ‖w - v‖ < η := by
  obtain ⟨ρ, hρ, hs, hd⟩ := def_fun hΩ
  obtain ⟨ψ, hψ, h1, h2⟩ := geo_density
    ⟨hΩ.1, hΩ.2.1, hρ.of_le (by norm_num), hs, hd⟩ (geo_vv_vec v)
  have h3 := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).pow 2).add
    (tendsto_finsetSum Finset.univ fun (_ : Fin dm) _ =>
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).pow 2)
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero] at h3
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const (by positivity : 0 < η ^ 2)).exists
  obtain ⟨w, hw⟩ := res_ex hΩ.1 (hψ n).1 (hψ n).2
  exact ⟨ψ n, w, hw,
    lt_of_pow_lt_pow_left₀ 2 hη.le ((geo_near hΩ.2.1 (hψ n) hw.2.2.1 hw.2.2.2).trans_lt hn)⟩

end

/-! ### Sobolev inequalities -/

section

variable {dm : ℕ} {Ω S B : Set (Sp dm)} {R σ : ℝ} {F : Sp dm → ℝ≥0∞}

/-- `S` is a part of `Ω` such that the cones `x + (0,1] B` with `x ∈ S` lie in `Ω`. -/
private structure SobC (Ω S B : Set (Sp dm)) (R : ℝ) : Prop where
  mS : MeasurableSet S
  sS : S ⊆ Ω
  oB : IsOpen B
  nB : B.Nonempty
  bd : ∀ w ∈ B, ‖w‖ ≤ R
  mem : ∀ x ∈ S, ∀ w ∈ B, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω

private lemma SobC.vol (h : SobC Ω S B R) : volume B ≠ 0 ∧ volume B ≠ ⊤ :=
  ⟨(h.oB.measure_pos _ h.nB).ne', ((Metric.isBounded_closedBall (x := 0) (r := R)).subset
    fun w hw => mem_closedBall_zero_iff.2 (h.bd w hw)).measure_lt_top.ne⟩

private lemma sob_dom (hΩ : Dm Ω) :
    IsOpen Ω ∧ MeasurableSet Ω ∧ volume Ω ≠ ⊤ :=
  ⟨hΩ.1, hΩ.1.measurableSet, hΩ.2.1.measure_lt_top.ne⟩

open scoped Pointwise in
private lemma sob_cone (hd : Dm Ω) {b : Sp dm} (hb : b ∈ closure Ω) :
    ∃ U ∈ 𝓝 b, ∃ B R, SobC Ω (Ω ∩ U) B R := by
  obtain ⟨ρ, hρ, h1, h2⟩ := def_fun hd
  have hO := hd.1
  obtain ⟨v, hv⟩ : ∃ v, ∀ᶠ q in 𝓝 (b, v, (0 : ℝ)),
      q.1 ∈ Ω → 0 < q.2.2 → q.1 + q.2.2 • q.2.1 ∈ Ω := by
    have hq (v) : Tendsto (fun q : Sp dm × Sp dm × ℝ => q.1 + q.2.2 • q.2.1) (𝓝 (b, v, 0))
        (𝓝 b) := by
      have : Continuous fun q : Sp dm × Sp dm × ℝ => q.1 + q.2.2 • q.2.1 := by fun_prop
      simpa using this.tendsto (b, v, 0)
    by_cases hbΩ : b ∈ Ω
    · exact ⟨0, ((hq 0).eventually (hO.mem_nhds hbΩ)).mono fun q h _ _ => h⟩
    have h0 : ρ b = 0 := le_antisymm (closure_minimal (t := {x | ρ x ≤ 0})
      (fun x hx => (show ρ x < 0 from h1.subset hx).le)
      (isClosed_le hρ.continuous continuous_const) hb)
      (not_lt.1 fun h => hbΩ (h1.superset h))
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ρ b v < 0 := by
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (h2 b h0)
      rcases lt_or_gt_of_ne hv with h | h
      exacts [⟨v, h⟩, ⟨-v, by simpa using h⟩]
    refine ⟨v, ?_⟩
    set L := fderiv ℝ ρ b
    obtain ⟨c, hc, hcv⟩ : ∃ c > 0, L v + c * ‖v‖ < 0 := by
      refine ⟨-L v / (‖v‖ + 1), div_pos (neg_pos.2 hv) (by positivity), ?_⟩
      have h3 : -L v / (‖v‖ + 1) * (‖v‖ + 1) = -L v := div_mul_cancel₀ _ (by positivity)
      linarith [div_pos (neg_pos.2 hv) (by positivity : 0 < ‖v‖ + 1)]
    have h3 := (hρ.hasStrictFDerivAt (x := b) (by simp)).isLittleO.def hc
    have h4 : ∀ᶠ q in 𝓝 (b, v, (0 : ℝ)), L q.2.1 + c * ‖q.2.1‖ < 0 :=
      ((by fun_prop : Continuous fun q : Sp dm × Sp dm × ℝ =>
        L q.2.1 + c * ‖q.2.1‖).tendsto (b, v, 0)).eventually_lt_const hcv
    filter_upwards [((hq v).prodMk_nhds (continuous_fst.tendsto _)).eventually h3, h4]
      with q h5 h6 h7 h8
    rw [h1] at h7 ⊢
    simp only [add_sub_cancel_left, map_smul, norm_smul, smul_eq_mul,
      Real.norm_of_nonneg h8.le] at h5
    have h9 : ρ q.1 < 0 := h7
    change ρ _ < 0
    nlinarith [mul_neg_of_pos_of_neg h8 h6, (abs_le.1 h5).2]
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff_ball.1 hv
  refine ⟨_, Metric.ball_mem_nhds b he, (e / 2) • ball v e, e / 2 * (‖v‖ + e),
    hO.measurableSet.inter measurableSet_ball, inter_subset_left,
    isOpen_ball.smul₀ (half_pos he).ne', (Metric.nonempty_ball.2 he).smul_set, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (half_pos he).le]
    gcongr
    linarith [norm_le_norm_add_norm_sub v w, norm_sub_rev w v, mem_ball_iff_norm.1 hw]
  · rintro x hx _ ⟨w, hw, rfl⟩ t ht
    have h0 : 0 < t * (e / 2) := mul_pos ht.1 (half_pos he)
    have := h (x, w, t * (e / 2)) (by
      simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right,
        Real.norm_of_nonneg h0.le]
      exact ⟨hx.2, hw, by nlinarith [ht.2]⟩) hx.1 h0
    simpa [smul_smul] using this

private lemma sob_cover (hd : Dm Ω) : ∃ (ι : Type) (_ : Fintype ι)
    (S B : ι → Set (Sp dm)) (R : ι → ℝ), (∀ i, SobC Ω (S i) (B i) (R i)) ∧ Ω = ⋃ i, S i := by
  choose U hU B R h using fun b : closure Ω => sob_cone hd b.2
  obtain ⟨t, ht⟩ := hd.2.1.isCompact_closure.elim_nhds_subcover' (fun b hb => U ⟨b, hb⟩)
    fun b hb => hU ⟨b, hb⟩
  refine ⟨t, inferInstance, fun i => Ω ∩ U i, fun i => B i, fun i => R i, fun i => h i,
    subset_antisymm (fun x hx => ?_) (iUnion_subset fun i => inter_subset_left)⟩
  simpa [hx] using ht (subset_closure hx)

private lemma sob_hm (h : HH Ω) : Measurable (h : Sp dm → ℝ) :=
  (Lp.stronglyMeasurable h).measurable

/-- Convolution of `F` with the image of the measure `P` under `θ`. -/
private lemma sob_T1 {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [SFinite P] {θ : Z → Sp dm}
    (hθ : Measurable θ) (hF : Measurable F) : Measurable (fun x => ∫⁻ z, F (x + θ z) ∂P) ∧
      ∫⁻ x, ∫⁻ z, F (x + θ z) ∂P = P univ * ∫⁻ x, F x := by
  refine ⟨Measurable.lintegral_prod_right' (f := fun q : _ × Z => F (q.1 + θ q.2))
    (by fun_prop), ?_⟩
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp [lintegral_add_right_eq_self, mul_comm]

/-- Average of `F` over the segments from `x` to `x + σ B`. -/
private noncomputable def sobG (B : Set (Sp dm)) (σ : ℝ) (F : Sp dm → ℝ≥0∞) (x : Sp dm) : ℝ≥0∞ :=
  ∫⁻ p, F (x + p.1 • σ • p.2) ∂((𝓛 (Ioc (0 : ℝ) 1)).prod (𝓛 B))

/-- Taylor's formula along the segment from `x` to `x + w`. -/
private lemma sob_ftc {ψ : Sp dm → ℝ} (hψ : ContDiff ℝ 1 ψ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1)
    (x w : Sp dm) : ‖ψ x - (1 - κ) * ψ (x + w)‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1,
      (‖κ * ψ (x + s • w)‖ₑ + ofReal ‖w‖ * ∑ i, ‖∂ₚ i ψ (x + s • w)‖ₑ) := by
  have h : ContDiff ℝ 1 fun s : ℝ => (1 - κ * s) * ψ (x + s • w) := by fun_prop
  have h0 := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc h.contDiffOn zero_le_one
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero, sub_zero, one_mul] at h0
  rw [eNorm_sub_rev, restrict_Ioc_eq_restrict_Icc]
  refine h0.trans (setLIntegral_mono' measurableSet_Icc fun s hs => ?_)
  have h1 : HasDerivAt (fun s : ℝ => x + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have h2 := (((hasDerivAt_id s).const_mul κ).const_sub 1).mul
    ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1)
  have h3 : fderiv ℝ ψ (x + s • w) w = ∑ i, w i * ∂ₚ i ψ (x + s • w) := by
    simpa [partialDeriv] using congrArg (fderiv ℝ ψ (x + s • w))
      ((EuclideanSpace.basisFun (Fin dm) ℝ).sum_repr w).symm
  have h4 : deriv (fun s : ℝ => (1 - κ * s) * ψ (x + s • w)) s =
      -(κ * ψ (x + s • w)) + (1 - κ * s) * fderiv ℝ ψ (x + s • w) w := by
    refine h2.deriv.trans ?_
    simp
  rw [h4]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_neg, h3, Finset.mul_sum, Finset.mul_sum]
  gcongr
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc, eNorm_mul]
  gcongr
  rw [ofReal_norm, eNorm_le_iff_norm_le, norm_mul, Real.norm_eq_abs, ← one_mul ‖w‖]
  gcongr
  · exact abs_le.2 ⟨by nlinarith [hκ.1, hκ.2, hs.1, hs.2], by nlinarith [hκ.1, hs.1]⟩
  · exact PiLp.norm_apply_le w i

/-- Hölder's inequality on a set of finite measure. -/
private lemma sob_ho {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0∞} {r : ℝ}
    (hr : 1 ≤ r) (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂μ ≤ μ univ ^ (1 - 1 / r) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun _ => 1)
    (g := fun x => g x ^ r) aemeasurable_const (hg.pow_const _) (p := 1 - 1 / r) (q := 1 / r)
    (by rw [sub_nonneg, div_le_one hr0]; exact hr) (by positivity) (by ring)
  simpa only [ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul, lintegral_const, mul_one_div_cancel
    hr0.ne', ENNReal.rpow_one] using h

private lemma sob_rt (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x ∧ (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  constructor <;> rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul] <;> norm_num

private lemma sob_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ x, g x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := pow_le_pow_left' (sob_ho one_le_two hg) 2
  rw [mul_pow, (sob_rt _).1] at h
  norm_num [(sob_rt _).1] at h ⊢
  exact h

private lemma sob_n2 (h : HH Ω) : ∫⁻ x in Ω, ‖h x‖ₑ ^ 2 = ‖h‖ₑ ^ 2 := by
  have h1 := eLpNorm_nnreal_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable h)
  have h2 : ‖h‖ₑ = (∫⁻ x in Ω, ‖h x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    (Lp.eNorm_def h).trans (by simpa using h1)
  rw [h2, (sob_rt _).1]

private lemma sob_le (v : VV Ω) : ‖inc Ω v‖ₑ ≤ ‖v‖ₑ ∧ ∀ i, ‖gr Ω v i‖ₑ ≤ ‖v‖ₑ := by
  have h := vv_nsq v
  simp only [eNorm_le_iff_norm_le]
  refine ⟨?_, fun i => (PiLp.norm_apply_le (gr Ω v) i).trans ?_⟩ <;>
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by
      nlinarith [sq_nonneg ‖gr Ω v‖, sq_nonneg ‖inc Ω v‖])

private lemma sob_u2 (u : VV Ω) : ∫⁻ x in Ω, ‖inc Ω u x‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 ∧
    ∀ i, ∫⁻ x in Ω, ‖gr Ω u i x‖ₑ ^ 2 ≤ ‖u‖ₑ ^ 2 := by
  simp only [sob_n2]
  exact ⟨pow_le_pow_left' (sob_le u).1 2, fun i => pow_le_pow_left' ((sob_le u).2 i) 2⟩

private lemma sob_res {ζ : Sp dm → ℝ} {w : VV Ω} (h : IsRes Ω ζ w) :
    inc Ω w =ᵐ[𝓛 Ω] ζ ∧ ∀ i, gr Ω w i =ᵐ[𝓛 Ω] ∂ₚ i ζ := by
  have hm := test_memLp (Ω := Ω) h.1 h.2.1
  exact ⟨h.2.2.1 ▸ mk_ae hm.1, fun i => h.2.2.2 i ▸ mk_ae (hm.2 i)⟩

/-- Approximation of functions in `H¹(Ω)` by smooth functions. -/
private lemma sob_dn (hd : Dm Ω) (u : VV Ω) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ ε : ℝ, 0 < ε → ∃ (ζ : Sp dm → ℝ) (e : Sp dm → ℝ≥0∞), ContDiff ℝ 1 ζ ∧ Measurable e ∧
      (∀ x ∈ Ω, ‖ζ x - inc Ω u x‖ₑ + ∑ i, ‖∂ₚ i ζ x - gr Ω u i x‖ₑ ≤ e x) ∧
      ∫⁻ x, e x ≤ K * ofReal ε := by
  obtain ⟨-, hΩ, hΩf⟩ := sob_dom hd
  have hK : volume Ω ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩf
  refine ⟨(1 + dm) * volume Ω ^ (1 / 2 : ℝ), by finiteness, fun ε hε => ?_⟩
  obtain ⟨ζ, w, hr, hw⟩ := density hd u hε
  have h1 : ContDiff ℝ 1 ζ := hr.1.of_le (by exact_mod_cast le_top)
  have hm0 : Measurable fun x => ‖ζ x - inc Ω u x‖ₑ :=
    (h1.continuous.measurable.sub (sob_hm _)).eNorm
  have hm (i) : Measurable fun x => ‖∂ₚ i ζ x - gr Ω u i x‖ₑ :=
    (((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.sub
      (sob_hm _)).eNorm
  have key (h : HH Ω) (f : Sp dm → ℝ) (hh : ‖h‖ₑ ≤ ‖w - u‖ₑ) (hf : h =ᵐ[𝓛 Ω] f) :
      ∫⁻ x in Ω, ‖f x‖ₑ ≤ volume Ω ^ (1 / 2 : ℝ) * ofReal ε := by
    have h5 := sob_ho (μ := 𝓛 Ω) one_le_two (Lp.aestronglyMeasurable h).eNorm
    simp only [ENNReal.rpow_two, sob_n2, sob_rt, Measure.restrict_apply_univ] at h5
    rw [← lintegral_congr_ae (hf.mono fun x hx => congrArg _ hx)]
    norm_num at h5 ⊢
    refine h5.trans ?_
    gcongr
    refine hh.trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hw.le
  refine ⟨ζ, Ω.indicator fun x => ‖ζ x - inc Ω u x‖ₑ + ∑ i, ‖∂ₚ i ζ x - gr Ω u i x‖ₑ,
    h1, (hm0.add (Finset.measurable_sum _ fun i _ => hm i)).indicator hΩ,
    fun x hx => by rw [indicator_of_mem hx], ?_⟩
  rw [lintegral_indicator hΩ, lintegral_add_left hm0, lintegral_finsetSum _ fun i _ => hm i,
    add_mul, add_mul, one_mul, mul_assoc]
  refine add_le_add (key _ _ (sob_le (w - u)).1 ?_) ((Finset.sum_le_card_nsmul Finset.univ _ _
    fun i _ => key _ _ ((sob_le (w - u)).2 i) ?_).trans (by simp))
  · rw [map_sub]
    filter_upwards [(sob_res hr).1, Lp.coeFn_sub (inc Ω w) (inc Ω u)] with x h2 h3
    rw [h3, Pi.sub_apply, h2]
  · rw [map_sub, PiLp.sub_apply]
    filter_upwards [(sob_res hr).2 i, Lp.coeFn_sub (gr Ω w i) (gr Ω u i)] with x h2 h3
    rw [h3, Pi.sub_apply, h2]

private lemma sob_Gi (hF : Measurable F) (x : Sp dm) : sobG B σ F x =
    ∫⁻ w in B, ∫⁻ s in Ioc (0 : ℝ) 1, F (x + s • σ • w) :=
  lintegral_prod_symm' (fun p : ℝ × Sp dm => F (x + p.1 • σ • p.2)) (by fun_prop)

private lemma sob_GG (hF : Measurable F) : Measurable (sobG B σ F) ∧
    ∫⁻ x, sobG B σ F x = volume B * ∫⁻ x, F x ∧
    ∫⁻ x, sobG B σ F x ^ 2 ≤ volume B ^ 2 * ∫⁻ x, F x ^ 2 := by
  have hθ : Measurable fun p : ℝ × Sp dm => p.1 • σ • p.2 := by fun_prop
  have h1 := sob_T1 ((𝓛 (Ioc (0 : ℝ) 1)).prod (𝓛 B)) hθ hF
  have h2 := sob_T1 ((𝓛 (Ioc (0 : ℝ) 1)).prod (𝓛 B)) hθ
    (hF.pow_const 2)
  have hP : (𝓛 (Ioc (0 : ℝ) 1)).prod (𝓛 B) univ = volume B := by
    rw [← univ_prod_univ, Measure.prod_prod]
    simp
  rw [hP] at h1 h2
  refine ⟨h1.1, h1.2, (lintegral_mono fun x => sob_cs (by fun_prop)).trans ?_⟩
  rw [hP, lintegral_const_mul _ h2.1, h2.2, ← mul_assoc, sq]

private lemma sob_dm {f g : Sp dm → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ∫⁻ w in B, ‖f x - g (x + σ • w)‖ₑ) :=
  Measurable.lintegral_prod_right' (f := fun q : Sp dm × Sp dm => ‖f q.1 - g (q.1 + σ • q.2)‖ₑ)
    (by fun_prop)

private lemma sob_px (h : SobC Ω S B R) (hσ : σ ∈ Ioc (0 : ℝ) 1) (u : VV Ω) {ζ : Sp dm → ℝ}
    (h1 : ContDiff ℝ 1 ζ) {e : Sp dm → ℝ≥0∞} (hem : Measurable e)
    (he : ∀ x ∈ Ω, ‖ζ x - inc Ω u x‖ₑ + ∑ i, ‖∂ₚ i ζ x - gr Ω u i x‖ₑ ≤ e x)
    (hFm : Measurable F) (hF : ∀ x ∈ Ω, ∑ i, ‖gr Ω u i x‖ₑ ≤ F x) {x : Sp dm} (hx : x ∈ S)
    {w : Sp dm} (hw : w ∈ B) : ‖inc Ω u x - Ω.indicator (inc Ω u) (x + σ • w)‖ₑ ≤
      e x + (e (x + σ • w) + ofReal (σ * R) *
        ((∫⁻ s in Ioc (0 : ℝ) 1, e (x + s • σ • w)) +
          ∫⁻ s in Ioc (0 : ℝ) 1, F (x + s • σ • w))) := by
  have hy : ∀ s ∈ Ioc (0 : ℝ) 1, x + s • σ • w ∈ Ω := fun s hs => by
    rw [smul_smul]
    exact h.mem x hx w hw _ ⟨mul_pos hs.1 hσ.1,
      (mul_le_of_le_one_left hσ.1.le hs.2).trans hσ.2⟩
  have hy1 : x + σ • w ∈ Ω := by simpa using hy 1 (by simp)
  have h3 := sob_ftc h1 (κ := 0) (by simp) x (σ • w)
  simp only [zero_mul, eNorm_zero, zero_add, sub_zero, one_mul] at h3
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    indicator_of_mem hy1]
  calc _ = ‖(ζ (x + σ • w) - inc Ω u (x + σ • w)) - (ζ x - inc Ω u x) +
        (ζ x - ζ (x + σ • w))‖ₑ := by congr 1; ring
    _ ≤ (e (x + σ • w) + e x) + ∫⁻ s in Ioc (0 : ℝ) 1, ofReal (σ * R) *
        (e (x + s • σ • w) + F (x + s • σ • w)) := by
      refine (eNorm_add_le _ _).trans (add_le_add (eNorm_sub_le.trans (add_le_add
        (le_self_add.trans (he _ hy1)) (le_self_add.trans (he _ (h.sS hx))))) (h3.trans ?_))
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => mul_le_mul' ?_ ?_
      · rw [norm_smul, Real.norm_of_nonneg hσ.1.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h.bd w hw) hσ.1.le)
      · refine le_trans ?_ (add_le_add (le_add_self.trans (he _ (hy s hs))) (hF _ (hy s hs)))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        simpa using eNorm_add_le (∂ₚ i ζ (x + s • σ • w) - gr Ω u i (x + s • σ • w))
          (gr Ω u i (x + s • σ • w))
    _ = _ := by ring

/-- The averaging estimate for functions in `H¹(Ω)`. -/
private lemma sob_pt (hd : Dm Ω) (h : SobC Ω S B R) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (u : VV Ω) (hFm : Measurable F) (hF : ∀ x ∈ Ω, ∑ i, ‖gr Ω u i x‖ₑ ≤ F x) :
    ∀ᵐ x ∂𝓛 S, ∫⁻ w in B, ‖inc Ω u x - Ω.indicator (inc Ω u) (x + σ • w)‖ₑ ≤
      ofReal (σ * R) * sobG B σ F x := by
  have hb := h.vol.2
  set c := ofReal (σ * R)
  have hθ' : Measurable fun w : Sp dm => σ • w := by fun_prop
  obtain ⟨X, hX⟩ : ∃ X : Sp dm → ℝ≥0∞, ∀ x, X x =
    (∫⁻ w in B, ‖inc Ω u x - Ω.indicator (inc Ω u) (x + σ • w)‖ₑ) - c * sobG B σ F x :=
    ⟨_, fun _ => rfl⟩
  have hXm : Measurable X := by
    rw [funext hX]
    exact (sob_dm (sob_hm _) ((sob_hm _).indicator hd.1.measurableSet)).sub
      ((sob_GG hFm).1.const_mul c)
  obtain ⟨K, hK, hζ⟩ := sob_dn hd u
  have key : ∀ ε : ℝ, 0 < ε → ∫⁻ x in S, X x ≤
      (volume B + (volume B + c * volume B)) * K * ofReal ε := by
    intro ε hε
    obtain ⟨ζ, e, h1, hem, he, heK⟩ := hζ ε hε
    have hp : ∀ x ∈ S, X x ≤
        volume B * e x + ((∫⁻ w in B, e (x + σ • w)) + c * sobG B σ e x) := by
      intro x hx
      rw [hX, tsub_le_iff_right]
      refine (setLIntegral_mono' h.oB.measurableSet fun w hw =>
        sob_px h hσ u h1 hem he hFm hF hx hw).trans (le_of_eq ?_)
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), sob_Gi hem,
        sob_Gi hFm, lintegral_const, Measure.restrict_apply_univ]
      ring
    calc ∫⁻ x in S, X x
        ≤ ∫⁻ x, (volume B * e x + ((∫⁻ w in B, e (x + σ • w)) + c * sobG B σ e x)) :=
          (setLIntegral_mono' h.mS hp).trans (setLIntegral_le_lintegral _ _)
      _ = (volume B + (volume B + c * volume B)) * ∫⁻ x, e x := by
          rw [lintegral_add_left (hem.const_mul _), lintegral_const_mul _ hem,
            lintegral_add_left (sob_T1 _ hθ' hem).1, (sob_T1 _ hθ' hem).2,
            lintegral_const_mul _ (sob_GG hem).1, (sob_GG hem).2.1, Measure.restrict_apply_univ]
          ring
      _ ≤ _ := by
          rw [mul_assoc _ K]
          gcongr
  have hz : ∫⁻ x in S, X x = 0 := by
    have h1 := (ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (Or.inr
      (by finiteness : (volume B + (volume B + c * volume B)) * K ≠ ⊤))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    rw [ENNReal.ofReal_zero, mul_zero] at h1
    refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
  filter_upwards [(lintegral_eq_zero_iff hXm).1 hz] with x hx
  exact tsub_eq_zero_iff_le.1 ((hX x).symm.trans hx)

private lemma sob_ind (hΩ : MeasurableSet Ω) (f : Sp dm → ℝ≥0∞) {r : ℕ} (hr : r ≠ 0) :
    ∫⁻ x, Ω.indicator f x ^ r = ∫⁻ x in Ω, f x ^ r := by
  rw [← lintegral_indicator hΩ]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ω <;> simp [hx, hr]

private lemma sob_F (hΩ : MeasurableSet Ω) {g : Fin dm → HH Ω} {r : ℕ} (hr : r ≠ 0) {N : ℝ≥0∞}
    (h : ∀ i, ∫⁻ x in Ω, ‖g i x‖ₑ ^ r ≤ N ^ r) :
    Measurable (Ω.indicator fun x => ∑ i, ‖g i x‖ₑ) ∧
      ∫⁻ x, Ω.indicator (fun x => ∑ i, ‖g i x‖ₑ) x ^ r ≤ (dm * (dm * N)) ^ r := by
  have hs (a : Fin dm → ℝ≥0∞) : (∑ i, a i) ^ r ≤ dm ^ r * ∑ i, a i ^ r := by
    rcases isEmpty_or_nonempty (Fin dm) with h | h
    · simp [hr]
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine (pow_le_pow_left' (b := dm * a j) (by
      simpa using Finset.sum_le_card_nsmul Finset.univ a (a j) hj) r).trans ?_
    rw [mul_pow]
    gcongr
    exact Finset.single_le_sum (f := fun i => a i ^ r) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hg (i) : Measurable fun x => ‖g i x‖ₑ := (sob_hm (g i)).eNorm
  refine ⟨(Finset.measurable_sum _ fun i _ => hg i).indicator hΩ, ?_⟩
  rw [sob_ind hΩ _ hr]
  refine (lintegral_mono fun x => hs _).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hg i).pow_const _),
    lintegral_finsetSum _ fun i _ => (hg i).pow_const _, mul_pow, mul_pow]
  gcongr
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h i).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast Nat.le_self_pow hr dm

private lemma sob_un {ι : Type} [Fintype ι] {S : ι → Set (Sp dm)} (hU : Ω = ⋃ i, S i) :
    (∀ f : Sp dm → ℝ≥0∞, ∫⁻ x in Ω, f x ≤ ∑ i, ∫⁻ x in S i, f x) ∧
      ∀ p : Sp dm → Prop, (∀ i, ∀ᵐ x ∂𝓛 (S i), p x) →
        ∀ᵐ x ∂𝓛 Ω, p x := by
  subst hU
  exact ⟨fun f => (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _),
    fun p => (ae_restrict_iUnion_iff _ _).2⟩

/-- The average of a function in `L²(Ω)` is an inner product. -/
private lemma sob_tw (hd : Dm Ω) (hB : MeasurableSet B) (hσ : 0 < σ) :
    ∃ K : ℝ, ∀ x, ∃ k : HH Ω, ‖k‖ ≤ K ∧ ∀ f : HH Ω,
      ∫ w in B, Ω.indicator f (x + σ • w) = ⟪f, k⟫ := by
  obtain ⟨-, hΩ, hΩf⟩ := sob_dom hd
  have : IsFiniteMeasure (𝓛 Ω) := isFiniteMeasure_restrict.2 hΩf
  refine ⟨measureUnivNNReal (𝓛 Ω) ^ (2 : ℝ≥0∞).toReal⁻¹ * (σ ^ dm)⁻¹,
    fun x => ?_⟩
  set k : Sp dm → ℝ := fun y => (σ ^ dm)⁻¹ * B.indicator (fun _ => 1) (σ⁻¹ • (y - x)) with hk
  have hkb (y) : ‖k y‖ ≤ (σ ^ dm)⁻¹ := by
    by_cases h : σ⁻¹ • (y - x) ∈ B <;> simp [hk, h, abs_of_pos hσ, hσ.le]
  have hkm : MemLp k 2 (𝓛 Ω) := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) _ (.of_forall hkb)
    exact ((measurable_const.indicator hB).comp (by fun_prop)).const_mul _
  refine ⟨mk Ω k, Lp.norm_le_of_ae_bound (by positivity) ?_, fun f => ?_⟩
  · filter_upwards [mk_ae hkm] with y hy
    rw [hy]
    exact hkb y
  have h1 : ⟪f, mk Ω k⟫ = ∫ y in Ω, f y * k y := by
    rw [hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae hkm] with y hy
    rw [hy]
  have h2 := Measure.integral_comp_smul volume
    (fun z => Ω.indicator (fun y => f y * k y) (x + z)) σ
  rw [integral_add_left_eq_self (Ω.indicator fun y => f y * k y), integral_indicator hΩ, ← h1,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity),
    ← div_eq_inv_mul, eq_div_iff (by positivity), ← integral_mul_const] at h2
  rw [← h2, ← integral_indicator hB]
  refine integral_congr_ae (.of_forall fun w => ?_)
  by_cases h : w ∈ B <;> by_cases h' : x + σ • w ∈ Ω <;>
    simp [hk, h, h', smul_smul, hσ.ne']

/-- Splitting of `u` into its average and the deviation from it. -/
private lemma sob_sp (hd : Dm Ω) (h : SobC Ω S B R) (hσ : 0 < σ) (f : HH Ω)
    (x : Sp dm) : volume B * ‖f x‖ₑ ≤ ‖∫ w in B, Ω.indicator f (x + σ • w)‖ₑ +
      ∫⁻ w in B, ‖f x - Ω.indicator f (x + σ • w)‖ₑ := by
  obtain ⟨-, hΩ, hΩf⟩ := sob_dom hd
  have : IsFiniteMeasure (𝓛 Ω) := isFiniteMeasure_restrict.2 hΩf
  have h1 : Integrable (Ω.indicator f) :=
    (integrable_indicator_iff hΩ).2 ((Lp.memLp f).integrable one_le_two)
  have h2 : IntegrableOn (fun w => Ω.indicator f (x + σ • w)) B :=
    ((h1.comp_add_left x).comp_smul hσ.ne').integrableOn
  have h3 : ∫ _ in B, f x = (∫ w in B, Ω.indicator f (x + σ • w)) +
      ∫ w in B, (f x - Ω.indicator f (x + σ • w)) := by
    rw [integral_sub (integrableOn_const h.vol.2) h2, add_sub_cancel]
  rw [setIntegral_const] at h3
  calc _ = ‖volume.real B • f x‖ₑ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal measureReal_nonneg, ofReal_measureReal h.vol.2]
    _ ≤ _ := by
        rw [h3]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_integral_le_lintegral_eNorm _))

set_option maxHeartbeats 400000 in
-- long proof with many measure-theoretic terms
private lemma sob_wS (hd : Dm Ω) (h : SobC Ω S B R) {u : ℕ → VV Ω}
    (hu : ∀ n, ‖u n‖ ≤ 2) (hu0 : ∀ h : HH Ω, Tendsto (fun n => ⟪inc Ω (u n), h⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in S, ‖inc Ω (u n) x‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨-, hΩ, hΩf⟩ := sob_dom hd
  obtain ⟨hb0, hbt⟩ := h.vol
  set b := volume B
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hb2t : b ^ 2 ≠ ⊤ := by finiteness
  set D : ℝ≥0∞ := b ^ 2 * (dm * (dm * 2)) ^ 2 with hD
  have hDt : D ≠ ⊤ := by finiteness
  have key : ∀ σ ∈ Ioc (0 : ℝ) 1, ∃ A : ℕ → ℝ≥0∞, Tendsto A atTop (𝓝 0) ∧
      ∀ n, ∫⁻ x in S, ‖inc Ω (u n) x‖ₑ ^ 2 ≤
        (b ^ 2)⁻¹ * (2 * (A n + ofReal (σ * R) ^ 2 * D)) := fun σ hσ => by
    obtain ⟨K, hK⟩ := sob_tw hd h.oB.measurableSet hσ.1
    have hm (n) : Measurable fun x => ‖∫ w in B, Ω.indicator (inc Ω (u n)) (x + σ • w)‖ₑ ^ 2 := by
      have h1 : StronglyMeasurable (Ω.indicator (inc Ω (u n))) :=
        (Lp.stronglyMeasurable _).indicator hΩ
      exact (StronglyMeasurable.integral_prod_right
        (f := fun x w => Ω.indicator (inc Ω (u n)) (x + σ • w))
        (h1.comp_measurable (by fun_prop))).measurable.eNorm.pow_const 2
    refine ⟨fun n => ∫⁻ x in S, ‖∫ w in B, Ω.indicator (inc Ω (u n)) (x + σ • w)‖ₑ ^ 2, ?_,
      fun n => ?_⟩
    · have h1 := tendsto_lintegral_of_dominated_convergence (μ := 𝓛 S)
        (f := fun _ => 0) (fun _ => ofReal (2 * K) ^ 2) hm (fun n => .of_forall fun x => by
          obtain ⟨k, hk, hk'⟩ := hK x
          simp only [hk', ← ofReal_norm]
          gcongr
          exact (norm_inner_le_norm _ _).trans (mul_le_mul
            ((eNorm_le_iff_norm_le.1 (sob_le (u n)).1).trans (hu n)) hk (norm_nonneg _) two_pos.le))
        (by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top (by finiteness) ((measure_mono h.sS).trans_lt hΩf.lt_top).ne)
        (.of_forall fun x => by
          obtain ⟨k, -, hk⟩ := hK x
          have h2 := ((ENNReal.continuous_pow 2).comp (continuous_eNorm (E := ℝ))).tendsto 0
            |>.comp (hu0 k)
          simpa [hk, Function.comp_def] using h2)
      simpa using h1
    · obtain ⟨hFm, hF⟩ := sob_F hΩ (g := fun i => gr Ω (u n) i) two_ne_zero (N := 2) fun i =>
        ((sob_u2 (u n)).2 i).trans (pow_le_pow_left' (by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (hu n)).trans_eq (by simp)) 2)
      set F := Ω.indicator fun x => ∑ i, ‖gr Ω (u n) i x‖ₑ with hFdef
      obtain ⟨hG, -, hG2⟩ := sob_GG (B := B) (σ := σ) hFm
      refine (ENNReal.mul_le_mul_iff_right hb2 hb2t).1 ?_
      rw [← mul_assoc (b ^ 2), ENNReal.mul_inv_cancel hb2 hb2t, one_mul,
        ← lintegral_const_mul _ ((sob_hm _).eNorm.pow_const 2)]
      calc ∫⁻ x in S, b ^ 2 * ‖inc Ω (u n) x‖ₑ ^ 2
          ≤ ∫⁻ x in S, 2 * (‖∫ w in B, Ω.indicator (inc Ω (u n)) (x + σ • w)‖ₑ ^ 2 +
              ofReal (σ * R) ^ 2 * sobG B σ F x ^ 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [sob_pt hd h hσ (u n) hFm fun x hx => by
              rw [hFdef, indicator_of_mem hx]] with x hx
            rw [← mul_pow, ← mul_pow]
            refine (pow_le_pow_left' ((sob_sp hd h hσ.1 _ x).trans
              (add_le_add le_rfl hx)) 2).trans ?_
            have h4 := fun a b : ℝ≥0∞ => ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
            norm_num at h4 ⊢
            exact h4 _ _
        _ = 2 * ((∫⁻ x in S, ‖∫ w in B, Ω.indicator (inc Ω (u n)) (x + σ • w)‖ₑ ^ 2) +
              ofReal (σ * R) ^ 2 * ∫⁻ x in S, sobG B σ F x ^ 2) := by
            have h5 := (hG.pow_const 2).const_mul (ofReal (σ * R) ^ 2)
            have h6 : Measurable fun x => ‖∫ w in B, Ω.indicator (inc Ω (u n)) (x + σ • w)‖ₑ ^ 2 +
              ofReal (σ * R) ^ 2 * sobG B σ F x ^ 2 := (hm n).add h5
            rw [lintegral_const_mul _ h6, lintegral_add_left (hm n),
              lintegral_const_mul _ (hG.pow_const 2)]
        _ ≤ _ := by
            gcongr
            exact (setLIntegral_le_lintegral _ _).trans (hG2.trans (by rw [hD]; gcongr))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h22 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hbi : (b ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hb2
  have h1 : Tendsto (fun σ : ℝ => (b ^ 2)⁻¹ * (2 * (0 + ofReal (σ * R) ^ 2 * D)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (((ENNReal.continuous_pow 2).comp (ENNReal.continuous_ofReal.comp
      (continuous_mul_const R))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := 0)).add (ENNReal.Tendsto.mul_const h0 (Or.inr hDt)))
        (Or.inr h22)) (Or.inr hbi)
  obtain ⟨σ, h2, hσ⟩ := ((h1.eventually_lt_const hε).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨A, hA, hAn⟩ := key σ hσ
  have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hA.add_const
    (ofReal (σ * R) ^ 2 * D)) (Or.inr h22)) (Or.inr hbi)
  filter_upwards [h3.eventually_lt_const h2] with n hn using (hAn n).trans hn.le

private theorem cpr_wk {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : V →L[ℝ] H) {v : ℕ → V} {z : V}
    (h : ∀ y, Tendsto (fun n => ⟪v n, y⟫) atTop (𝓝 ⟪z, y⟫)) (w : H) :
    Tendsto (fun n => ⟪L (v n), w⟫) atTop (𝓝 ⟪L z, w⟫) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    h (ContinuousLinearMap.adjoint L w)

/-- A bounded sequence in `H¹` has a subsequence that converges weakly in `H¹`, strongly in `L²`. -/
private theorem cpr_sub (hΩ : Dm Ω) {v : ℕ → VV Ω} (hv : ∀ n, ‖v n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : VV Ω, ‖z‖ ≤ 1 ∧
      Tendsto (fun n => inc Ω (v (φ n))) atTop (𝓝 (inc Ω z)) ∧
      ∀ w, Tendsto (fun n => ⟪gr Ω (v (φ n)), w⟫) atTop (𝓝 ⟪gr Ω z, w⟫) := by
  obtain ⟨φ, hφ, z, hz, h⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ) v hv
  have h1 := cpr_wk (V := VV Ω) (H := HH Ω) (inc Ω) h
  have h2 := cpr_wk (V := VV Ω) (H := KK Ω) (gr Ω) h
  refine ⟨φ, hφ, z, hz, tendsto_iff_norm_sub_tendsto_zero.2 ?_, h2⟩
  obtain ⟨ι, _, S, B, R, hS, hU⟩ := sob_cover hΩ
  have h3 := tendsto_finsetSum Finset.univ fun i _ => sob_wS hΩ (hS i)
    (u := fun n => v (φ n) - z) (fun n => (norm_sub_le _ _).trans (by linarith [hv (φ n)]))
      fun y => by simpa [inner_sub_left] using (h1 y).sub_const ⟪inc Ω z, y⟫
  rw [Finset.sum_const_zero] at h3
  have h4 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (sob_un hU).1 _
  simp only [sob_n2] at h4
  have h5 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h4
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
  simpa [Function.comp_def, (sob_rt _).2, -one_div] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5

private theorem rellich (hΩ : Dm Ω) : IsCompactOperator (inc Ω) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (inc Ω : VV Ω →ₗ[ℝ] HH Ω) one_pos).2 ⟨_, IsSeqCompact.isCompact fun x hx => ?_, Subset.rfl⟩
  choose v hv hx using hx
  obtain ⟨φ, hφ, z, hz, h, -⟩ := cpr_sub hΩ fun n => mem_closedBall_zero_iff.1 (hv n)
  refine ⟨inc Ω z, ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩, φ, hφ, h.congr fun n => hx _⟩

/-- `d` linearly independent directions in an open set. -/
private lemma sob_dir (hB : IsOpen B) (hB' : B.Nonempty) : ∃ L : (Fin dm → ℝ) ≃L[ℝ] Sp dm,
    ∀ i, L (Pi.single i 1) ∈ B := by
  obtain ⟨a, ha⟩ := hB'
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 hB a ha
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < δ ∧ c + ∑ i, a i ≠ 0 := by
    by_cases h : δ / 2 + ∑ i, a i = 0
    · exact ⟨δ / 3, by positivity, by linarith, fun h1 => by linarith⟩
    · exact ⟨δ / 2, by positivity, by linarith, h⟩
  set f : (Fin dm → ℝ) →ₗ[ℝ] Sp dm := c • (WithLp.linearEquiv 2 ℝ (Fin dm → ℝ)).symm.toLinearMap +
    (∑ i, LinearMap.proj i : (Fin dm → ℝ) →ₗ[ℝ] ℝ).smulRight a with hf
  have hfa : ∀ y j, f y j = c * y j + (∑ i, y i) * a j := fun y j => by simp [hf]
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun y hy => ?_
    have h1 : ∀ j, c * y j + (∑ i, y i) * a j = 0 := fun j => by rw [← hfa, hy]; rfl
    have h2 : (c + ∑ i, a i) * ∑ i, y i = 0 := by
      rw [add_mul, mul_comm (∑ i, a i), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => h1 j
    funext j
    simpa [(mul_eq_zero.1 h2).resolve_left hc, hc0.ne'] using h1 j
  refine ⟨(LinearMap.linearEquivOfInjective f hinj (by simp)).toContinuousLinearEquiv,
    fun i => hδB ?_⟩
  have h1 : (LinearMap.linearEquivOfInjective f hinj (by simp)).toContinuousLinearEquiv
      (Pi.single i 1) = c • 𝐞 i + a := by
    change f (Pi.single i 1) = _
    ext j
    simp [hfa, Pi.single_apply]
  rw [h1, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul]
  simpa [abs_of_pos hc0] using hc1

/-- The Gagliardo inequality on a part of `Ω`. -/
private lemma sob_gS (hΩ : MeasurableSet Ω) (hS : SobC Ω S B R) {p : ℝ}
    (hp : Real.HolderConjugate (Fintype.card (Fin dm)) p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Sp dm → ℝ, ContDiff ℝ 1 v → ∫⁻ x in S, ‖v x‖ₑ ^ p ≤
      C * (∫⁻ x in Ω, (‖v x‖ₑ + ∑ i, ‖∂ₚ i v x‖ₑ)) ^ p := by
  obtain ⟨L, hL⟩ := sob_dir hS.oB hS.nB
  have hp0 : 0 < p := hp.symm.pos
  obtain ⟨k, hk0, hkt, hk⟩ : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧ (volume : Measure (Sp dm)) =
      k • Measure.map L (volume : Measure (Fin dm → ℝ)) :=
    ⟨_, ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
      ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hkL : ∀ g : Sp dm → ℝ≥0∞, Measurable g → ∫⁻ x, g x = k * ∫⁻ y, g (L y) := fun g hg => by
    conv_lhs => rw [hk, lintegral_smul_measure, lintegral_map hg L.continuous.measurable]
    rfl
  refine ⟨k * (k⁻¹ * (1 + ofReal R)) ^ p, ENNReal.mul_ne_top hkt
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hk0)
      (by simp))), fun v hv => ?_⟩
  have hHm : Measurable fun x => ‖v x‖ₑ + ∑ i, ‖∂ₚ i v x‖ₑ :=
    hv.continuous.measurable.eNorm.add (Finset.measurable_sum _ fun i _ =>
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.eNorm)
  obtain ⟨G, hG⟩ : ∃ G : Sp dm → ℝ≥0∞, G = Ω.indicator fun x => (1 + ofReal R) *
    (‖v x‖ₑ + ∑ i, ‖∂ₚ i v x‖ₑ) := ⟨_, rfl⟩
  have hGm : Measurable G := hG ▸ (hHm.const_mul _).indicator hΩ
  have h1 : ∀ x ∈ S, ∀ i, ‖v x‖ₑ ≤ ∫⁻ t : ℝ, G (x + t • L (Pi.single i 1)) := fun x hx i => by
    have h2 := sob_ftc hv (κ := 1) (by simp) x (L (Pi.single i 1))
    rw [sub_self, zero_mul, sub_zero] at h2
    refine h2.trans ((setLIntegral_mono' measurableSet_Ioc fun s hs => ?_).trans
      (setLIntegral_le_lintegral _ _))
    rw [hG, indicator_of_mem (hS.mem x hx _ (hL i) s hs), one_mul, mul_add]
    gcongr
    · exact le_mul_of_one_le_left zero_le le_self_add
    · exact (ENNReal.ofReal_le_ofReal (hS.bd _ (hL i))).trans le_add_self
  have h2 : ∀ y i, ∫⁻ s : ℝ, G (L (Function.update y i s)) =
      ∫⁻ t : ℝ, G (L y + t • L (Pi.single i 1)) := fun y i => by
    rw [← lintegral_sub_right_eq_self (fun t => G (L y + t • L (Pi.single i 1))) (y i)]
    refine lintegral_congr fun s => ?_
    rw [← map_smul, ← map_add]
    congr 2
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have hcd : (1 : ℝ) < Fintype.card (Fin dm) := hp.lt
  have hpe : 1 / ((Fintype.card (Fin dm) : ℝ) - 1) * (Fintype.card (Fin dm) : ℕ) = p := by
    have h3 := hp.sub_one_mul_conj
    have h4 : (Fintype.card (Fin dm) : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    linarith
  have h3 : ∀ y, S.indicator (fun x => ‖v x‖ₑ ^ p) (L y) ≤
      ∏ i, (∫⁻ s : ℝ, G (L (Function.update y i s))) ^
        ((1 : ℝ) / (Fintype.card (Fin dm) - 1 : ℝ)) := fun y => by
    refine indicator_apply_le' (fun hy => ?_) fun _ => zero_le
    calc ‖v (L y)‖ₑ ^ p = ∏ _i : Fin dm, ‖v (L y)‖ₑ ^
          ((1 : ℝ) / (Fintype.card (Fin dm) - 1 : ℝ)) := by
          rw [Finset.prod_const, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          exact congrArg _ hpe.symm
      _ ≤ _ := Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow
          ((h1 _ hy i).trans_eq (h2 y i).symm) (one_div_nonneg.2 (by linarith))
  calc ∫⁻ x in S, ‖v x‖ₑ ^ p = k * ∫⁻ y, S.indicator (fun x => ‖v x‖ₑ ^ p) (L y) := by
        rw [← lintegral_indicator hS.mS,
          hkL _ ((hv.continuous.measurable.eNorm.pow_const p).indicator hS.mS)]
    _ ≤ k * (∫⁻ y, G (L y)) ^ p := by
        gcongr
        exact (lintegral_mono h3).trans (lintegral_prod_lintegral_pow_le (A := fun _ => ℝ)
          (fun _ => volume) hp (f := fun y => G (L y)) (hGm.comp L.continuous.measurable))
    _ = k * (k⁻¹ * ∫⁻ x, G x) ^ p := by
        rw [hkL G hGm, ← mul_assoc k⁻¹, ENNReal.inv_mul_cancel hk0 hkt, one_mul]
    _ = _ := by
        rw [hG, lintegral_indicator hΩ, lintegral_const_mul _ hHm, ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc]

/-- The Gagliardo inequality for powers of smooth functions. -/
private lemma sob_step (hd : Dm Ω) {p : ℝ}
    (hp : Real.HolderConjugate (Fintype.card (Fin dm)) p) (m k : ℕ)
    (hk : ((m + 1 : ℕ) : ℝ) * p = k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ζ (w : VV Ω), IsRes Ω ζ w →
      ∫⁻ x in Ω, ‖ζ x‖ₑ ^ k ≤ C * ((∫⁻ x in Ω, ‖ζ x‖ₑ ^ (2 * m)) ^ (1 / 2 : ℝ) * ‖w‖ₑ) ^ p := by
  have hp0 : 0 < p := hp.symm.pos
  obtain ⟨ι, _, S, B, R, hS, hU⟩ := sob_cover hd
  choose C hC h using fun i => sob_gS hd.1.measurableSet (hS i) hp
  refine ⟨(∑ i, C i) * (1 + dm * (m + 1 : ℕ)) ^ p, ENNReal.mul_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => hC i) (ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)),
    fun ζ w hw => ?_⟩
  have h1 : ContDiff ℝ 1 ζ := hw.1.of_le (by exact_mod_cast le_top)
  have hzm : Measurable fun x => ‖ζ x‖ₑ := h1.continuous.measurable.eNorm
  have hpm (i) : Measurable (∂ₚ i ζ) :=
    ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  set J := (∫⁻ x in Ω, ‖ζ x‖ₑ ^ (2 * m)) ^ (1 / 2 : ℝ)
  have cs {f : Sp dm → ℝ} {g : HH Ω} (hf : Measurable f) (hg : g =ᵐ[𝓛 Ω] f)
      (hgw : ∫⁻ x in Ω, ‖g x‖ₑ ^ 2 ≤ ‖w‖ₑ ^ 2) : ∫⁻ x in Ω, ‖ζ x‖ₑ ^ m * ‖f x‖ₑ ≤ J * ‖w‖ₑ := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      (hzm.pow_const m).aemeasurable hf.eNorm.aemeasurable).trans ?_
    simp only [ENNReal.rpow_two, ← pow_mul, mul_comm m]
    gcongr
    rw [← lintegral_congr_ae (hg.mono fun x hx => congrArg (‖·‖ₑ ^ 2) hx)]
    exact (ENNReal.rpow_le_rpow hgw (by norm_num)).trans_eq (sob_rt _).2
  have h2 : ∫⁻ x in Ω, (‖ζ x ^ (m + 1)‖ₑ + ∑ i, ‖∂ₚ i (fun x => ζ x ^ (m + 1)) x‖ₑ) ≤
      (1 + dm * (m + 1 : ℕ)) * (J * ‖w‖ₑ) := by
    have h4 (i x) : ‖∂ₚ i (fun x => ζ x ^ (m + 1)) x‖ₑ =
        (m + 1 : ℕ) * (‖ζ x‖ₑ ^ m * ‖∂ₚ i ζ x‖ₑ) := by
      change ‖fderiv ℝ (fun x => ζ x ^ (m + 1)) x _‖ₑ = _
      rw [((h1.differentiable one_ne_zero x).hasFDerivAt.pow (m + 1)).fderiv]
      simp only [smul_apply, smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul, eNorm_mul,
        Real.eNorm_natCast, eNorm_pow, mul_assoc, partialDeriv]
    have h5 (x) : ‖ζ x ^ (m + 1)‖ₑ = ‖ζ x‖ₑ ^ m * ‖ζ x‖ₑ := by rw [eNorm_pow, pow_succ]
    have hq (i) : Measurable fun x => ‖ζ x‖ₑ ^ m * ‖∂ₚ i ζ x‖ₑ :=
      (hzm.pow_const m).mul (hpm i).eNorm
    simp only [h4, h5]
    rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun i _ => (hq i).const_mul _,
      add_mul, one_mul]
    refine add_le_add (cs h1.continuous.measurable (sob_res hw).1 (sob_u2 w).1)
      ((Finset.sum_le_card_nsmul Finset.univ _ ((m + 1 : ℕ) * (J * ‖w‖ₑ)) fun i _ => ?_).trans
        (by simp [mul_assoc]))
    rw [lintegral_const_mul _ (hq i)]
    gcongr
    exact cs (hpm i) ((sob_res hw).2 i) ((sob_u2 w).2 i)
  calc ∫⁻ x in Ω, ‖ζ x‖ₑ ^ k = ∫⁻ x in Ω, ‖ζ x ^ (m + 1)‖ₑ ^ p := by
        refine lintegral_congr fun x => ?_
        rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hk]
    _ ≤ ∑ i, C i * ((1 + dm * (m + 1 : ℕ)) * (J * ‖w‖ₑ)) ^ p := ((sob_un hU).1 _).trans
        (Finset.sum_le_sum fun i _ => (h i _ (h1.pow (m + 1))).trans (by gcongr))
    _ = _ := by rw [← Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]

/-- The Sobolev inequality for smooth functions. -/
private lemma sob_s6 (hdm : dm = 2 ∨ dm = 3) (hd : Dm Ω) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ ζ (w : VV Ω), IsRes Ω ζ w → ∫⁻ x in Ω, ‖ζ x‖ₑ ^ 6 ≤ C * ‖w‖ₑ ^ 6 := by
  rcases hdm with rfl | rfl
  · have hp : Real.HolderConjugate (Fintype.card (Fin 2)) 2 := by
      simpa using Real.HolderConjugate.two_two
    obtain ⟨C, hC, h⟩ := sob_step hd hp 1 4 (by norm_num)
    obtain ⟨C', hC', h'⟩ := sob_step hd hp 2 6 (by norm_num)
    refine ⟨C' * C, ENNReal.mul_ne_top hC' hC, fun ζ w hw => ?_⟩
    have h1 := h ζ w hw
    have h2 := h' ζ w hw
    have h3 : ∫⁻ x in Ω, ‖ζ x‖ₑ ^ 2 ≤ ‖w‖ₑ ^ 2 :=
      (lintegral_congr_ae ((sob_res hw).1.mono fun x hx => by rw [hx])).ge.trans (sob_u2 w).1
    simp only [ENNReal.rpow_two, mul_pow, (sob_rt _).1] at h1 h2
    calc _ ≤ _ := h2
      _ ≤ C' * (C * (‖w‖ₑ ^ 2 * ‖w‖ₑ ^ 2) * ‖w‖ₑ ^ 2) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  · have hp : Real.HolderConjugate (Fintype.card (Fin 3)) (3 / 2) := by
      rw [Real.holderConjugate_iff]
      norm_num
    obtain ⟨C, hC, h⟩ := sob_step hd hp 3 6 (by norm_num)
    refine ⟨C ^ 4, by finiteness, fun ζ w hw => ?_⟩
    have h1 := h ζ w hw
    have hA : ∫⁻ x in Ω, ‖ζ x‖ₑ ^ 6 ≠ ⊤ := by
      have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 6) (by norm_num)
        (by norm_num) ((hw.1.continuous.memLp_of_hasCompactSupport (μ := volume)
          hw.2.1).restrict Ω)
      simpa using h2.ne
    norm_num only [Nat.reduceMul] at h1
    set A := ∫⁻ x in Ω, ‖ζ x‖ₑ ^ 6
    rcases eq_or_ne A 0 with h0 | h0
    · simp [h0]
    have e1 : A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) ≤ A ^ (3 / 4 : ℝ) * (C * ‖w‖ₑ ^ (3 / 2 : ℝ)) := by
      rw [← ENNReal.rpow_add _ _ h0 hA, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num,
        ENNReal.rpow_one]
      refine h1.trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 * (3 / 2) : ℝ) = 3 / 4 by norm_num]
      ring
    have e4 := pow_le_pow_left' ((ENNReal.mul_le_mul_iff_right (by simp [h0, hA])
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA)).1 e1) 4
    rw [mul_pow] at e4
    simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at e4 ⊢
    norm_num at e4 ⊢
    exact e4

private lemma sob_e6 {f : Sp dm → ℝ} (hf : AEStronglyMeasurable f (𝓛 Ω)) :
    eLpNorm f 6 (𝓛 Ω) = (∫⁻ x in Ω, ‖f x‖ₑ ^ 6) ^ (1 / 6 : ℝ) := by
  simpa using eLpNorm_nnreal_eq_lintegral (p := 6) (by norm_num) hf

private theorem sob6 {Ω : Set (Sp dm)} (hdm : dm = 2 ∨ dm = 3) (hΩ : Dm Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VV Ω, MemLp (inc Ω u) 6 (𝓛 Ω) ∧
      eLpNorm (inc Ω u) 6 (𝓛 Ω) ≤ ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, h⟩ := sob_s6 hdm hΩ
  have hC' : C ^ (1 / 6 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  suffices h1 : ∀ u : VV Ω, eLpNorm (inc Ω u) 6 (𝓛 Ω) ≤ C ^ (1 / 6 : ℝ) * ‖u‖ₑ by
    refine ⟨(C ^ (1 / 6 : ℝ)).toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC', ofReal_norm]
    exact ⟨(h1 u).trans_lt (by finiteness), h1 u⟩
  intro u
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 (show u ∈ closure {w | ∃ ζ, IsRes Ω ζ w} from
    Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨ζ, w, hw, h⟩ := density hΩ u hε
      exact ⟨w, ⟨ζ, hw⟩, by rwa [dist_comm, dist_eq_norm]⟩)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((inc Ω).continuous.tendsto u).comp hwt)).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => Lp.aestronglyMeasurable (inc Ω (w (ns k))))
    _ (Lp.aestronglyMeasurable (inc Ω u)) hae).trans ?_
  refine (liminf_le_liminf (.of_forall fun k => ?_)).trans_eq (ENNReal.Tendsto.const_mul
    ((continuous_eNorm.tendsto u).comp (hwt.comp hns.tendsto_atTop)) (Or.inr hC')).liminf_eq
  obtain ⟨ζ, hζ⟩ := hw (ns k)
  rw [eLpNorm_congr_ae (sob_res hζ).1, sob_e6 hζ.1.continuous.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow (h _ _ hζ) (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rfl

private lemma sob_hh (hdm : dm ≤ 3) (hF : Measurable F) {N : ℝ≥0∞} (hN : ∫⁻ x, F x ^ 6 ≤ N ^ 6)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (x : Sp dm) : ∫⁻ w in B, F (x + s • w) ≤
      ofReal (s ^ (-(1 / 2) : ℝ)) * (volume B ^ (5 / 6 : ℝ) * N) := by
  have hs0 : 0 < s := hs.1
  have h1 : ∫⁻ w in B, F (x + s • w) ^ 6 ≤ ofReal ((s ^ 3)⁻¹) * N ^ 6 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← lintegral_map (f := fun z => F (x + z) ^ 6) (by fun_prop) (by fun_prop :
      Measurable fun w : Sp dm => s • w), Measure.map_addHaar_smul _ hs0.ne',
      lintegral_smul_measure, lintegral_add_left_eq_self fun z => F z ^ 6, smul_eq_mul,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
      (pow_le_pow_of_le_one hs0.le hs.2 hdm))) hN
  have h3 := sob_ho (μ := 𝓛 B) (g := fun w => F (x + s • w)) (r := 6)
    (by norm_num) (by fun_prop)
  rw [Measure.restrict_apply_univ, show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num] at h3
  simp only [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h3
  refine h3.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow h1 (by positivity)) _).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← Real.rpow_natCast, ← Real.rpow_neg hs0.le,
    ← Real.rpow_mul hs0.le]
  norm_num
  ring

set_option maxHeartbeats 400000 in
-- long proof with many measure-theoretic terms
/-- The sup bound on a part of `Ω`. -/
private lemma sob_sup (hdm : dm ≤ 3) (hd : Dm Ω) (hS : SobC Ω S B R) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (h6 : ∀ v : VV Ω, ∫⁻ x in Ω, ‖inc Ω v x‖ₑ ^ 6 ≤ (C * ‖v‖ₑ) ^ 6) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ (u : VV Ω) (w : Fin dm → VV Ω), D1 Ω u w → u ≠ 0 →
      ∀ᵐ x ∂𝓛 S, ‖inc Ω u x‖ₑ ≤
        C' * ofReal √(‖u‖ * (‖u‖ + ∑ i, ‖w i‖)) := by
  have hΩ := hd.1.measurableSet
  obtain ⟨hV0, hVt⟩ := hS.vol
  set V := volume B
  set K := ∫⁻ s in Ioc (0 : ℝ) 1, ofReal (s ^ (-(1 / 2) : ℝ))
  have hK : K ≠ ⊤ := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num)).1).lintegral_lt_top.ne
  have hV5 : V ^ (5 / 6 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVt
  refine ⟨V⁻¹ * (V ^ (5 / 6 : ℝ) * (C * (1 + ofReal R * (K * (dm * dm))))), by
    have := ENNReal.inv_ne_top.2 hV0
    finiteness, fun u w hw hu => ?_⟩
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  set N := ‖u‖ + ∑ i, ‖w i‖ with hN
  have hW0 : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hN0 : 0 < N := by linarith
  obtain ⟨σ, hσN⟩ : ∃ σ, σ = ‖u‖ / N := ⟨_, rfl⟩
  have hσ : σ ∈ Ioc (0 : ℝ) 1 := hσN ▸ ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
  have e1 : ofReal σ * ofReal N = ‖u‖ₑ := by
    rw [← ENNReal.ofReal_mul hσ.1.le, hσN, div_mul_cancel₀ _ hN0.ne', ofReal_norm]
  have e2 : ofReal (σ ^ (-(1 / 2) : ℝ)) * ‖u‖ₑ = ofReal √(‖u‖ * N) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.1.le _), Real.rpow_neg hσ.1.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, hσN, inv_div]
    nth_rw 2 [← Real.sqrt_sq h0.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  obtain ⟨hFm, hF⟩ := sob_F hΩ (g := fun i => gr Ω u i) (r := 6) (by norm_num)
    (N := C * ofReal N) fun i => by
      rw [← hw i]
      refine (h6 (w i)).trans ?_
      rw [← ofReal_norm]
      gcongr
      exact (Finset.single_le_sum (f := fun i => ‖w i‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (by linarith)
  obtain ⟨F, hF0⟩ : ∃ F, F = Ω.indicator fun x => ∑ i, ‖gr Ω u i x‖ₑ := ⟨_, rfl⟩
  rw [← hF0] at hFm hF
  have hfm : Measurable (Ω.indicator (inc Ω u)) := (sob_hm _).indicator hΩ
  have hf : ∫⁻ x, ‖Ω.indicator (inc Ω u) x‖ₑ ^ 6 ≤ (C * ‖u‖ₑ) ^ 6 := by
    simp only [eNorm_indicator_eq_indicator_eNorm]
    exact (sob_ind hΩ _ (by norm_num)).trans_le (h6 u)
  filter_upwards [sob_pt hd hS hσ u hFm fun x hx => by rw [hF0, indicator_of_mem hx]] with x hx
  have hG : sobG B σ F x ≤ K * (ofReal (σ ^ (-(1 / 2) : ℝ)) *
      (V ^ (5 / 6 : ℝ) * (dm * (dm * (C * ofReal N))))) := by
    rw [sobG, lintegral_prod _ (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    simp only [smul_smul]
    refine (sob_hh hdm hFm hF ⟨mul_pos hs.1 hσ.1,
      (mul_le_of_le_one_left hσ.1.le hs.2).trans hσ.2⟩ x).trans_eq ?_
    rw [Real.mul_rpow hs.1.le hσ.1.le, ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), mul_assoc]
  generalize (inc Ω u : Sp dm → ℝ) = f at hfm hf hx ⊢
  calc ‖f x‖ₑ = V⁻¹ * ∫⁻ _ in B, ‖f x‖ₑ := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm (‖_‖ₑ), ← mul_assoc,
          ENNReal.inv_mul_cancel hV0 hVt, one_mul]
    _ ≤ V⁻¹ * (ofReal (σ ^ (-(1 / 2) : ℝ)) * (V ^ (5 / 6 : ℝ) * (C * ‖u‖ₑ)) +
        ofReal σ * ofReal R * (K * (ofReal (σ ^ (-(1 / 2) : ℝ)) *
          (V ^ (5 / 6 : ℝ) * (dm * (dm * (C * ofReal N))))))) := by
        gcongr
        refine (lintegral_mono fun w => ?_).trans ((lintegral_add_left (by fun_prop) _).trans_le
          (add_le_add (sob_hh hdm hfm.eNorm hf hσ x) ((hx.trans (mul_le_mul_right hG _)).trans_eq
            (by rw [ENNReal.ofReal_mul hσ.1.le]))))
        simpa using eNorm_add_le (Ω.indicator f (x + σ • w)) (f x - Ω.indicator f (x + σ • w))
    _ = _ := by
        rw [← e2, ← e1]
        ring

private theorem sup_ag {Ω : Set (Sp dm)} (hdm : dm = 2 ∨ dm = 3) (hΩ : Dm Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VV Ω) (w : Fin dm → VV Ω), D1 Ω u w →
      ∀ᵐ x ∂𝓛 Ω, |inc Ω u x| ≤ C * √(‖u‖ * (‖u‖ + ∑ i, ‖w i‖)) := by
  obtain ⟨C, hC, h⟩ := sob6 hdm hΩ
  obtain ⟨ι, _, S, B, R, hS, hU⟩ := sob_cover hΩ
  choose K hK hKu using fun i => sob_sup (by lia) hΩ (hS i) (C := ofReal C)
    ENNReal.ofReal_ne_top fun v => by
      have h1 := pow_le_pow_left' (h v).2 6
      rw [sob_e6 (Lp.aestronglyMeasurable _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ENNReal.ofReal_mul hC, ofReal_norm] at h1
      norm_num at h1 ⊢
      exact h1
  have hKt : ∑ i, K i ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hK i
  refine ⟨(∑ i, K i).toReal, ENNReal.toReal_nonneg, fun u w hw => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · rw [show inc Ω 0 = 0 from map_zero _]
    filter_upwards [Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x hx
    rw [hx]
    simp
  refine (sob_un hU).2 _ fun i => ?_
  filter_upwards [hKu i u w hw hu] with x hx
  have h1 := ENNReal.toReal_mono (by finiteness) (hx.trans (mul_le_mul_left
    (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ i)) _))
  simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h1

end

/-! ### Products in `H¹(Ω)` -/

section

variable {dm : ℕ}

variable {Ω : Set (Sp dm)}

private lemma cal_dense (hΩ : Dm Ω) {Φ : VV Ω → ℝ} (hc : Continuous Φ)
    (h : ∀ ζ w, IsRes Ω ζ w → Φ w = 0) (v : VV Ω) : Φ v = 0 := by
  have hcl : IsClosed {w | Φ w = 0} := isClosed_eq hc continuous_const
  have hs : {w | ∃ ζ, IsRes Ω ζ w} ⊆ {w | Φ w = 0} := fun w ⟨ζ, hw⟩ => h ζ w hw
  refine hcl.closure_subset_iff.2 hs ?_
  refine Metric.mem_closure_iff.2 fun η hη => ?_
  obtain ⟨ζ, w, hw, hd⟩ := density hΩ v hη
  exact ⟨w, ⟨ζ, hw⟩, by rwa [dist_comm, dist_eq_norm]⟩

private lemma cal_int {ψ : Sp dm → ℝ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ)
    (i : Fin dm) : ∫ x, ∂ₚ i ψ x = 0 := by
  have hd : Continuous (∂ₚ i ψ) := (h1.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have hs : HasCompactSupport (∂ₚ i ψ) := (h2.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : Sp dm →L[ℝ] ℝ => L (𝐞 i)) (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Sp dm)))
    (f := fun _ : (Sp dm) => (1 : ℝ)) (g := ψ) (v := 𝐞 i)
    (by simp) (by simp only [one_mul]; exact hd.integrable_of_hasCompactSupport hs)
    (by simpa using h1.continuous.integrable_of_hasCompactSupport h2)
    (fun x _ => differentiableAt_const _) (fun x _ => h1.differentiable (by simp) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] at h
  exact h

private lemma cal_pd {f g : Sp dm → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin dm)
    (x : Sp dm) : ∂ₚ i (fun y => f y * g y) x =
      f x * ∂ₚ i g x + g x * ∂ₚ i f x := by
  have h := fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp only [partialDeriv, h]
  simp

private lemma cal_ibp {f φ : Sp dm → ℝ} (hf : ContDiff ℝ 1 f) (hφ : IsTestFunctionOn Ω φ)
    (i : Fin dm) : ∫ x in Ω, (f x * ∂ₚ i φ x + φ x * ∂ₚ i f x) = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  rw [← cal_int (hf.mul h1) hφ.2.1.mul_left i]
  have e : ∀ x, f x * ∂ₚ i φ x + φ x * ∂ₚ i f x =
      ∂ₚ i (fun y => f y * φ y) x := fun x => (cal_pd hf h1 i x).symm
  simp only [e]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hx' : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  rw [← e, image_eq_zero_of_notMem_tsupport hx']
  have : ∂ₚ i φ x = 0 := by
    simp [partialDeriv, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx']
  simp [this]

private lemma cal_mkVV {f : Sp dm → ℝ} {g : Fin dm → Sp dm → ℝ}
    (hf : MemLp f 2 (𝓛 Ω)) (hg : ∀ i, MemLp (g i) 2 (𝓛 Ω))
    (h : ∀ i, IsWeakPartialDerivOn Ω i f (g i)) :
    ∃ w : VV Ω, inc Ω w = mk Ω f ∧ ∀ i, gr Ω w i = mk Ω (g i) := by
  refine ⟨⟨WithLp.toLp 2 (mk Ω f, WithLp.toLp 2 fun i => mk Ω (g i)), ?_⟩, rfl, fun i => rfl⟩
  refine (mem_gradSub _).2 fun i ψ hψ => ?_
  have e1 : ∫ x in Ω, mk Ω f x * ∂ₚ i ψ x = ∫ x in Ω, f x * ∂ₚ i ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [mk_ae hf] with x hx
    rw [hx]
  have e2 : ∫ x in Ω, mk Ω (g i) x * ψ x = ∫ x in Ω, g i x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [mk_ae (hg i)] with x hx
    rw [hx]
  exact e1.trans ((h i ψ hψ).trans (congrArg Neg.neg e2.symm))

private lemma cal_ii (a b : HH Ω) : Integrable (fun x => a x * b x) (𝓛 Ω) :=
  (Lp.memLp a).integrable_mul (Lp.memLp b)

private lemma cal_two (a b c d : HH Ω) :
    ⟪a, b⟫ + ⟪c, d⟫ = ∫ x in Ω, (a x * b x + c x * d x) := by
  rw [hh_inner, hh_inner, integral_add (cal_ii a b) (cal_ii c d)]

private lemma cal_three (a b c d e f : HH Ω) : ⟪a, b⟫ + (⟪c, d⟫ + ⟪e, f⟫) =
    ∫ x in Ω, (a x * b x + (c x * d x + e x * f x)) := by
  rw [cal_two, hh_inner]
  exact (integral_add (cal_ii a b) ((cal_ii c d).add (cal_ii e f))).symm

private lemma cal_nle (z : VV Ω) : ‖z‖ ≤ ‖inc Ω z‖ + ∑ i, ‖gr Ω z i‖ := by
  have h0 : 0 ≤ ∑ i, ‖gr Ω z i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h1 := vv_nsq z
  have h2 : ‖gr Ω z‖ ^ 2 ≤ (∑ i, ‖gr Ω z i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) h0)).1 ?_
  nlinarith [mul_nonneg (norm_nonneg (inc Ω z)) h0]

private lemma cal_inc_le (z : VV Ω) : ‖inc Ω z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (vv_nsq z).symm

private lemma cal_gr_le (z : VV Ω) (i : Fin dm) : ‖gr Ω z i‖ ≤ ‖z‖ := by
  refine (PiLp.norm_apply_le (gr Ω z) i).trans ?_
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (vv_nsq z).symm

/-- Multiplication by a bounded function. -/
private lemma cal_M {m : Sp dm → ℝ} {B : ℝ} (hm : Continuous m)
    (hB : ∀ᵐ x ∂𝓛 Ω, |m x| ≤ B) : ∃ M : HH Ω →L[ℝ] HH Ω, ∀ y,
      M y = mk Ω (fun x => m x * y x) ∧ M y =ᵐ[𝓛 Ω] fun x => m x * y x := by
  have h : ∀ y : HH Ω, MemLp (fun x => m x * y x) 2 (𝓛 Ω) ∧
      ‖mk Ω fun x => m x * y x‖ ≤ |B| * ‖y‖ := fun y => by
    refine mk_mono (hm.aestronglyMeasurable.mul (Lp.memLp y).aestronglyMeasurable) ?_
    filter_upwards [hB] with x hx
    rw [abs_mul]
    gcongr
  refine ⟨LinearMap.mkContinuous ⟨⟨fun y => mk Ω fun x => m x * y x, fun y z => ?_⟩,
    fun c y => ?_⟩ |B| fun y => (h y).2, fun y => ⟨rfl, mk_ae (h y).1⟩⟩
  · apply Lp.ext
    filter_upwards [mk_ae (h (y + z)).1, mk_ae (h y).1, mk_ae (h z).1, Lp.coeFn_add y z,
      Lp.coeFn_add (mk Ω fun x => m x * y x) (mk Ω fun x => m x * z x)] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  · apply Lp.ext
    filter_upwards [mk_ae (h (c • y)).1, mk_ae (h y).1, Lp.coeFn_smul c y,
      Lp.coeFn_smul c (mk Ω fun x => m x * y x)] with x h1 h2 h4 h5
    simp only [RingHom.id_apply]
    rw [h1, h5, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private lemma cal_tb {φ : Sp dm → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∃ B : ℝ, (∀ x, |φ x| ≤ B) ∧ ∀ i x, |∂ₚ i φ x| ≤ B := by
  obtain ⟨B, hB⟩ := h2.exists_bound_of_continuous h1.continuous
  have h : ∀ i : Fin dm, ∃ C, ∀ x, ‖∂ₚ i φ x‖ ≤ C := fun i => by
    refine HasCompactSupport.exists_bound_of_continuous ?_ ?_
    · exact (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Sp dm →L[ℝ] ℝ =>
        L (𝐞 i)) (by simp)
    · exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  choose C hC using h
  refine ⟨max B (∑ i, |C i|), fun x => (hB x).trans (le_max_left _ _), fun i x => ?_⟩
  refine ((hC i x).trans (le_abs_self _)).trans (le_trans ?_ (le_max_right _ _))
  exact Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)

private theorem vv_mul (hΩ : Dm Ω) (u w : VV Ω)
    (h0 : MemLp (fun x => inc Ω u x * inc Ω w x) 2 (𝓛 Ω))
    (h1 : ∀ i, MemLp (fun x => inc Ω u x * gr Ω w i x + inc Ω w x * gr Ω u i x) 2
      (𝓛 Ω)) :
    ∃ z : VV Ω, inc Ω z = mk Ω (fun x => inc Ω u x * inc Ω w x) ∧
      ∀ i, gr Ω z i = mk Ω fun x => inc Ω u x * gr Ω w i x + inc Ω w x * gr Ω u i x := by
  refine cal_mkVV h0 h1 fun i φ hφ => ?_
  obtain ⟨B, hB1, hB2⟩ := cal_tb hφ.1 hφ.2.1
  obtain ⟨M, hM⟩ := cal_M (Ω := Ω) hφ.1.continuous (.of_forall hB1)
  obtain ⟨N, hN⟩ := cal_M (Ω := Ω) (m := ∂ₚ i φ)
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const) (.of_forall (hB2 i))
  have hp : ∀ i, Continuous fun v : VV Ω => gr Ω v i := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dm => HH Ω) i).comp (gr Ω)).continuous
  let Φ : VV Ω → VV Ω → ℝ := fun u w => ⟪N (inc Ω u), inc Ω w⟫ +
    (⟪M (inc Ω u), gr Ω w i⟫ + ⟪M (inc Ω w), gr Ω u i⟫)
  have eΦ : ∀ u w, Φ u w = ∫ x in Ω, (inc Ω u x * inc Ω w x * ∂ₚ i φ x +
      (inc Ω u x * gr Ω w i x + inc Ω w x * gr Ω u i x) * φ x) := fun u w => by
    change ⟪N (inc Ω u), inc Ω w⟫ + (⟪M (inc Ω u), gr Ω w i⟫ + ⟪M (inc Ω w), gr Ω u i⟫) = _
    refine (cal_three _ _ _ _ _ _).trans (integral_congr_ae ?_)
    filter_upwards [(hN (inc Ω u)).2, (hM (inc Ω u)).2, (hM (inc Ω w)).2] with x a b c
    simp only [a, b, c]
    ring
  have key : Φ u w = 0 := by
    refine cal_dense hΩ (Φ := fun w => Φ u w) ?_ (fun ζ w hw => ?_) w
    · exact (continuous_const.inner (inc Ω).continuous).add ((continuous_const.inner (hp i)).add
        ((M.continuous.comp (inc Ω).continuous).inner continuous_const))
    refine cal_dense hΩ (Φ := fun u => Φ u w) ?_ (fun ξ u hu => ?_) u
    · exact ((N.continuous.comp (inc Ω).continuous).inner continuous_const).add
        (((M.continuous.comp (inc Ω).continuous).inner continuous_const).add
          (continuous_const.inner (hp i)))
    have hξ : ContDiff ℝ 1 ξ := hu.1.of_le (by simp)
    have hζ : ContDiff ℝ 1 ζ := hw.1.of_le (by simp)
    change Φ u w = 0
    refine (eΦ u w).trans ((integral_congr_ae ?_).trans (cal_ibp (hξ.mul hζ) hφ i))
    filter_upwards [(sob_res hu).1, (sob_res hu).2 i, (sob_res hw).1, (sob_res hw).2 i]
      with x a b c d
    have e := cal_pd hξ hζ i x
    change _ = ξ x * ζ x * ∂ₚ i φ x + φ x * ∂ₚ i (fun y => ξ y * ζ y) x
    simp only [a, b, c, d, e]
    ring
  rw [eΦ, integral_add] at key
  · exact eq_neg_of_add_eq_zero_left key
  · refine (cal_ii (N (inc Ω u)) (inc Ω w)).congr ?_
    filter_upwards [(hN (inc Ω u)).2] with x a
    simp only [a]
    ring
  · refine ((cal_ii (M (inc Ω u)) (gr Ω w i)).add (cal_ii (M (inc Ω w)) (gr Ω u i))).congr ?_
    filter_upwards [(hM (inc Ω u)).2, (hM (inc Ω w)).2] with x a b
    simp only [Pi.add_apply, a, b]
    ring

private lemma cal_open (hΩ : Dm Ω) : IsOpen Ω := by
  obtain ⟨ρ, h1, h2, -⟩ := def_fun hΩ
  rw [h2]
  exact isOpen_lt h1.continuous continuous_const

private lemma cal_e (a t : ℝ) (b : Fin dm → ℝ) :
    (a + ∑ i, (a + b i)) * t = a * t + ∑ i, (a * t + b i * t) := by
  simp only [add_mul, Finset.sum_mul]

set_option maxHeartbeats 1000000 in
-- many unifications in `Lp` spaces over `𝓛 Ω`
private theorem c1_mul (hΩ : Dm Ω) {g : Sp dm → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ L : VV Ω →L[ℝ] VV Ω, ∀ u, inc Ω (L u) = mk Ω (fun x => g x * inc Ω u x) ∧
      ∀ i, gr Ω (L u) i = mk Ω fun x => g x * gr Ω u i x + ∂ₚ i g x * inc Ω u x := by
  have hb : ∀ m : Sp dm → ℝ, Continuous m → ∃ B, ∀ᵐ x ∂𝓛 Ω, |m x| ≤ B :=
    fun m hm => by
      obtain ⟨B, hB⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hm.continuousOn
      refine ⟨B, ?_⟩
      filter_upwards [ae_restrict_mem (cal_open hΩ).measurableSet] with x hx
      exact hB x (subset_closure hx)
  have hd : ∀ i, Continuous (∂ₚ i g) := fun i =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := hb g hg.continuous
  obtain ⟨M, hM⟩ := cal_M (Ω := Ω) hg.continuous hB
  have hN : ∀ i, ∃ N : HH Ω →L[ℝ] HH Ω, ∀ y, N y = mk Ω (fun x => ∂ₚ i g x * y x) ∧
      N y =ᵐ[𝓛 Ω] fun x => ∂ₚ i g x * y x := fun i => by
    obtain ⟨C, hC⟩ := hb _ (hd i)
    exact cal_M (hd i) hC
  choose N hN using hN
  have hs : ∀ u i, (M (gr Ω u i) + N i (inc Ω u) : HH Ω) =ᵐ[𝓛 Ω]
      fun x => g x * gr Ω u i x + ∂ₚ i g x * inc Ω u x := fun u i => by
    filter_upwards [Lp.coeFn_add (M (gr Ω u i)) (N i (inc Ω u)), (hM (gr Ω u i)).2,
      (hN i (inc Ω u)).2] with x a b c
    exact a.trans (congrArg₂ (· + ·) b c)
  have hex : ∀ u : VV Ω, ∃ z : VV Ω, inc Ω z = M (inc Ω u) ∧
      ∀ i, gr Ω z i = M (gr Ω u i) + N i (inc Ω u) := fun u => by
    have := cal_mkVV (Ω := Ω) (f := M (inc Ω u))
      (g := fun i => (M (gr Ω u i) + N i (inc Ω u) : HH Ω))
      (Lp.memLp _) (fun i => Lp.memLp _) fun i φ hφ => ?_
    · simpa only [mk_coe] using this
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    have hφd : Continuous (∂ₚ i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφs : HasCompactSupport (∂ₚ i φ) := (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Sp dm →L[ℝ] ℝ => L (𝐞 i)) (by simp)
    have m1 : MemLp (fun x => g x * ∂ₚ i φ x + ∂ₚ i g x * φ x) 2
        (𝓛 Ω) := (((hg.continuous.mul hφd).add
      ((hd i).mul hφ.1.continuous)).memLp_of_hasCompactSupport
        (hφs.mul_left.add hφ.2.1.mul_left)).restrict Ω
    have m2 : MemLp (fun x => g x * φ x) 2 (𝓛 Ω) :=
      ((hg.continuous.mul hφ.1.continuous).memLp_of_hasCompactSupport hφ.2.1.mul_left).restrict Ω
    have key := cal_dense hΩ (Φ := fun v => ⟪mk Ω fun x => g x * ∂ₚ i φ x +
        ∂ₚ i g x * φ x, inc Ω v⟫ + ⟪mk Ω fun x => g x * φ x, gr Ω v i⟫) ?_
      (fun ζ w hw => ?_) u
    · replace key := (cal_two _ _ _ _).symm.trans key
      have h1 := cal_ii (M (inc Ω u)) (mk Ω (∂ₚ i φ))
      have h2 := cal_ii (M (gr Ω u i) + N i (inc Ω u)) (mk Ω φ)
      have t := test_memLp (Ω := Ω) hφ.1 hφ.2.1
      have h1' := h1.congr (g := fun x => M (inc Ω u) x * ∂ₚ i φ x) (by
        filter_upwards [mk_ae (t.2 i)] with x a
        simp only [a])
      have h2' := h2.congr (g := fun x => (M (gr Ω u i) + N i (inc Ω u) : HH Ω) x * φ x) (by
        filter_upwards [mk_ae t.1] with x a
        simp only [a])
      refine eq_neg_of_add_eq_zero_left ((integral_add h1' h2').symm.trans
        ((integral_congr_ae ?_).trans key))
      filter_upwards [mk_ae m1, mk_ae m2, hs u i, (hM (inc Ω u)).2] with x a b c d
      simp only [a, b, c, d]
      ring
    · exact (continuous_const.inner (inc Ω).continuous).add (continuous_const.inner
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dm => HH Ω) i).comp (gr Ω)).continuous)
    · have hζ : ContDiff ℝ 1 ζ := hw.1.of_le (by simp)
      refine (cal_two _ _ _ _).trans ((integral_congr_ae ?_).trans (cal_ibp (hg.mul hζ) hφ i))
      filter_upwards [mk_ae m1, mk_ae m2, (sob_res hw).1, (sob_res hw).2 i] with x a b c d
      have e := cal_pd hg hζ i x
      change _ = g x * ζ x * ∂ₚ i φ x + φ x * ∂ₚ i (fun y => g y * ζ y) x
      simp only [a, b, c, d, e]
      ring
  choose L hL1 hL2 using hex
  have hle : ∀ u, ‖L u‖ ≤ (‖M‖ + ∑ i, (‖M‖ + ‖N i‖)) * ‖u‖ := fun u => by
    refine (cal_nle _).trans ?_
    refine le_of_le_of_eq ?_ (cal_e ‖M‖ ‖u‖ fun i => ‖N i‖).symm
    rw [hL1]
    refine add_le_add ((M.le_opNorm _).trans (by gcongr; exact cal_inc_le u))
      (Finset.sum_le_sum fun i _ => ?_)
    rw [hL2]
    exact (norm_add_le _ _).trans (add_le_add
      ((M.le_opNorm _).trans (by gcongr; exact cal_gr_le u i))
      (((N i).le_opNorm _).trans (by gcongr; exact cal_inc_le u)))
  refine ⟨LinearMap.mkContinuous ⟨⟨L, fun u v => ?_⟩, fun c u => ?_⟩ _ hle, fun u =>
    ⟨(hL1 u).trans (hM _).1, fun i => (hL2 u i).trans ?_⟩⟩
  · refine vv_ext (by simp [hL1]) (PiLp.ext fun i => ?_)
    simp only [map_add, PiLp.add_apply, hL2]
    abel
  · refine vv_ext (by simp [hL1]) (PiLp.ext fun i => ?_)
    simp only [map_smul, PiLp.smul_apply, hL2, RingHom.id_apply, smul_add]
  · rw [← mk_congr (hs u i), mk_coe]

end

/-! ### Even extension across the boundary -/

section

variable {dm : ℕ}

/-- Normal reflection. -/
private noncomputable def rfl_R (ρ : Sp dm → ℝ) (x : Sp dm) : (Sp dm) :=
  x - ρ x • ((2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x)

private lemma rfl_grad (ρ : Sp dm → ℝ) (x v : Sp dm) : ⟪gradient ρ x, v⟫ = fderiv ℝ ρ x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private lemma rfl_grad_smooth {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) : ContDiff ℝ 2 (gradient ρ) :=
  (InnerProductSpace.toDual ℝ (Sp dm)).symm.contDiff.comp (h.fderiv_right (by norm_num))

private lemma rfl_grad_ne {ρ : Sp dm → ℝ} {x : Sp dm} (h : fderiv ℝ ρ x ≠ 0) :
    gradient ρ x ≠ 0 := by
  intro h0
  apply h
  ext v
  rw [← rfl_grad, h0]
  simp

private lemma rfl_W_smooth {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {x : Sp dm}
    (hx : gradient ρ x ≠ 0) :
    ContDiffAt ℝ 2 (fun x => (2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x) x := by
  have hg := (rfl_grad_smooth h).contDiffAt (x := x)
  refine ContDiffAt.smul (ContDiffAt.div contDiffAt_const (hg.norm_sq ℝ) ?_) hg
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)

private lemma rfl_R_smooth {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {x : Sp dm}
    (hx : gradient ρ x ≠ 0) : ContDiffAt ℝ 2 (rfl_R ρ) x :=
  contDiffAt_id.sub ((h.contDiffAt.of_le (by norm_num)).smul (rfl_W_smooth h hx))

private lemma rfl_R_fix {ρ : Sp dm → ℝ} {x : Sp dm} (h : ρ x = 0) : rfl_R ρ x = x := by
  simp [rfl_R, h]

private lemma rfl_R_deriv {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {z : Sp dm}
    (hz : gradient ρ z ≠ 0) (h0 : ρ z = 0) (v : Sp dm) :
    fderiv ℝ (rfl_R ρ) z v = v - (2 / ‖gradient ρ z‖ ^ 2 * ⟪gradient ρ z, v⟫) • gradient ρ z := by
  have h1 := (h.differentiable (by simp) z).hasFDerivAt
  have h2 := ((rfl_W_smooth h hz).differentiableAt (by simp)).hasFDerivAt
  have h3 := (hasFDerivAt_id z).sub (h1.smul h2)
  have h4 : fderiv ℝ (rfl_R ρ) z = _ := h3.fderiv
  rw [h4, rfl_grad]
  simp [h0, smul_smul, mul_comm]

private lemma rfl_strict {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) (x : Sp dm) :
    (fun p : (Sp dm) × (Sp dm) => ρ p.1 - ρ p.2 - fderiv ℝ ρ x (p.1 - p.2)) =o[𝓝 (x, x)]
      fun p : (Sp dm) × (Sp dm) => p.1 - p.2 :=
  (h.contDiffAt.hasStrictFDerivAt_fderiv (by simp)).isLittleO

/-- `R` changes the sign of `ρ` near a boundary point. -/
private lemma rfl_sign {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {x0 : Sp dm}
    (h0 : ρ x0 = 0) (hx : gradient ρ x0 ≠ 0) :
    ∃ K > 0, ∀ᶠ x in 𝓝 x0, |ρ (rfl_R ρ x) + ρ x| ≤ |ρ x| / 2 ∧ ‖rfl_R ρ x - x‖ ≤ K * |ρ x| := by
  set c : ℝ := ‖gradient ρ x0‖ / 2 with hc
  have hc0 : 0 < c := by have := norm_pos_iff.2 hx; positivity
  have e1 : ∀ᶠ x in 𝓝 x0, c < ‖gradient ρ x‖ :=
    ((rfl_grad_smooth h).continuous.norm.tendsto x0).eventually_const_lt (by linarith)
  have e2 : ∀ᶠ x in 𝓝 x0, ‖fderiv ℝ ρ x - fderiv ℝ ρ x0‖ < c / 8 := by
    have : Tendsto (fun x => ‖fderiv ℝ ρ x - fderiv ℝ ρ x0‖) (𝓝 x0) (𝓝 0) := by
      have := (((h.continuous_fderiv (by simp)).sub
        (continuous_const (y := fderiv ℝ ρ x0))).norm).tendsto x0
      simpa using this
    exact this.eventually_lt_const (by positivity)
  have e3 := (rfl_strict h x0).def
    (show (0 : ℝ) < c / 8 by positivity)
  have e4 : Tendsto (fun x => (rfl_R ρ x, x)) (𝓝 x0) (𝓝 (x0, x0)) := by
    have := (rfl_R_smooth h hx).continuousAt.tendsto
    rw [rfl_R_fix h0] at this
    exact this.prodMk_nhds tendsto_id
  refine ⟨2 / c, by positivity, ?_⟩
  filter_upwards [e1, e2, e4.eventually e3] with x h1 h2 h3
  have hN : 0 < ‖gradient ρ x‖ := hc0.trans h1
  have h5 : ‖rfl_R ρ x - x‖ = 2 * |ρ x| / ‖gradient ρ x‖ := by
    have : rfl_R ρ x - x = -(ρ x • ((2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x)) := by
      simp [rfl_R]
    rw [this, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 2 / ‖gradient ρ x‖ ^ 2 by positivity)]
    field_simp
  have h6 : ‖rfl_R ρ x - x‖ ≤ 2 / c * |ρ x| := by
    rw [h5, div_mul_eq_mul_div]
    gcongr
  refine ⟨?_, h6⟩
  have h7 : fderiv ℝ ρ x (rfl_R ρ x - x) = -2 * ρ x := by
    have : rfl_R ρ x - x = -(ρ x • ((2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x)) := by
      simp [rfl_R]
    rw [this, map_neg, map_smul, map_smul, ← rfl_grad, real_inner_self_eq_norm_sq]
    simp only [smul_eq_mul]
    field_simp
  have h8 := (fderiv ℝ ρ x - fderiv ℝ ρ x0).le_opNorm (rfl_R ρ x - x)
  rw [sub_apply, h7, Real.norm_eq_abs] at h8
  rw [Real.norm_eq_abs] at h3
  have h9 : c / 8 * ‖rfl_R ρ x - x‖ ≤ |ρ x| / 4 := by
    calc c / 8 * ‖rfl_R ρ x - x‖ ≤ c / 8 * (2 / c * |ρ x|) := by gcongr
      _ = |ρ x| / 4 := by field_simp; ring
  have h10 : ‖fderiv ℝ ρ x - fderiv ℝ ρ x0‖ * ‖rfl_R ρ x - x‖ ≤ c / 8 * ‖rfl_R ρ x - x‖ := by gcongr
  have h11 := abs_le.1 (h3.trans h9)
  have h12 := abs_le.1 (h8.trans (h10.trans h9))
  rw [abs_le]
  constructor <;> linarith [h11.1, h11.2, h12.1, h12.2]

/-- The zero set of `ρ` is null near a boundary point. -/
private lemma rfl_null {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {x0 : Sp dm}
    (hx : gradient ρ x0 ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (ball x0 r ∩ {x | ρ x = 0}) = 0 := by
  set N := gradient ρ x0
  have hN : 0 < ‖N‖ := norm_pos_iff.2 hx
  have e3 := (rfl_strict h x0).def
    (show (0 : ℝ) < ‖N‖ / 2 by positivity)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 e3
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine Measure.addHaar_eq_zero_of_disjoint_translates (μ := volume)
    (u := fun n : ℕ => (1 / ((n : ℝ) + 1)) • N) ?_ ?_ ?_
  · refine (Metric.isBounded_closedBall (x := (0 : Sp dm)) (r := ‖N‖)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    nlinarith
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro z hz hz'
    rw [Set.singleton_add, mem_image] at hz hz'
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hz
    obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := hz'
    set t : ℝ := 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) with ht
    have ht0 : t ≠ 0 := by
      intro h0
      apply hmn
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := sub_eq_zero.1 h0
      rw [one_div, one_div, inv_inj] at h1
      exact_mod_cast add_right_cancel h1
    have hd : y - x = t • N := by
      rw [ht, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm y, hxy]
    have h1 := hb (y, x) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.1 hy1).trans hr.2, (mem_ball.1 hx1).trans hr.2⟩)
    change ρ x = 0 at hx2
    change ρ y = 0 at hy2
    rw [hd, hx2, hy2, map_smul, ← rfl_grad, real_inner_self_eq_norm_sq, norm_smul] at h1
    simp only [sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_norm] at h1
    have : 0 < |t| := abs_pos.2 ht0
    nlinarith [mul_pos this (pow_pos hN 2)]
  · exact isOpen_ball.measurableSet.inter
      (isClosed_eq h.continuous continuous_const).measurableSet

/-- Jacobian matrix of `R`. -/
private noncomputable def rfl_G (R : Sp dm → Sp dm) (x : Sp dm) : Matrix (Fin dm) (Fin dm) ℝ :=
  Matrix.of fun m i => fderiv ℝ R x (EuclideanSpace.single i 1) m

private lemma rfl_det (R : Sp dm → Sp dm) (x : Sp dm) :
    (rfl_G R x).det = (fderiv ℝ R x).det := by
  have h : rfl_G R x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin dm) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin dm) ℝ).toBasis (fderiv ℝ R x : Sp dm →ₗ[ℝ] (Sp dm)) := by
    ext m i
    simp [rfl_G, LinearMap.toMatrix_apply]
  rw [h, LinearMap.det_toMatrix]

private lemma rfl_G_smooth {R : Sp dm → Sp dm} {x : Sp dm} (h : ContDiffAt ℝ 2 R x)
    (m i : Fin dm) : ContDiffAt ℝ 1 (fun x => rfl_G R x m i) x := by
  have h1 : ContDiffAt ℝ 1 (fun x => fderiv ℝ R x (EuclideanSpace.single i 1)) x :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.comp x h1

private lemma rfl_det_smooth {F : Sp dm → Matrix (Fin dm) (Fin dm) ℝ} {x : Sp dm}
    (h : ∀ i k, ContDiffAt ℝ 1 (fun x => F x i k) x) : ContDiffAt ℝ 1 (fun x => (F x).det) x := by
  simp only [Matrix.det_apply]
  exact ContDiffAt.sum fun s _ => (contDiffAt_prod fun i _ => h _ i).const_smul _

/-- Matrix of coefficients minus identity. -/
private noncomputable def rfl_M (R : Sp dm → Sp dm) (i k : Fin dm) (x : Sp dm) : ℝ :=
  |(rfl_G R x).det| * ((rfl_G R x)⁻¹ * ((rfl_G R x)⁻¹).transpose) i k - if i = k then 1 else 0

private lemma rfl_M_smooth {R : Sp dm → Sp dm} {x : Sp dm} (h : ContDiffAt ℝ 2 R x)
    (hd : (rfl_G R x).det ≠ 0) (i k : Fin dm) : ContDiffAt ℝ 1 (rfl_M R i k) x := by
  have h1 := rfl_det_smooth (F := rfl_G R) (rfl_G_smooth h)
  have h2 : ∀ i k, ContDiffAt ℝ 1 (fun x => (rfl_G R x)⁻¹ i k) x := by
    intro i k
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    refine (h1.inv hd).mul ?_
    simp only [Matrix.adjugate_apply]
    refine rfl_det_smooth fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffAt_const
    · exact rfl_G_smooth h a b
  unfold rfl_M
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ((h1.abs hd).mul (ContDiffAt.sum fun j _ => (h2 i j).mul (h2 k j))).sub contDiffAt_const

private lemma rfl_M_eq {R : Sp dm → Sp dm} {x : Sp dm} (hd : (rfl_G R x).det ≠ 0)
    (m l : Fin dm) :
    ∑ i, ∑ k, (rfl_M R i k x + if i = k then 1 else 0) * rfl_G R x m i * rfl_G R x l k =
      if m = l then |(rfl_G R x).det| else 0 := by
  set G := rfl_G R x with hG
  have h1 : G * (G⁻¹ * (G⁻¹).transpose) * G.transpose = 1 := by
    have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hd)
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have h3 := congrArg (fun B : Matrix (Fin dm) (Fin dm) ℝ => |G.det| * B m l) h1
  simp only [Matrix.one_apply] at h3
  rw [mul_ite, mul_one, mul_zero] at h3
  rw [← h3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rfl_M, ← hG, Matrix.transpose_apply]
  ring

private lemma rfl_refl_matrix {R : Sp dm → Sp dm} {x N : Sp dm} (hN : N ≠ 0)
    (h : ∀ v, fderiv ℝ R x v = v - (2 / ‖N‖ ^ 2 * ⟪N, v⟫) • N) :
    |(rfl_G R x).det| = 1 ∧ ∀ i k, rfl_M R i k x = 0 := by
  have hn : ‖N‖ ^ 2 = ∑ j, N j ^ 2 := EuclideanSpace.real_norm_sq_eq N
  have hn0 : ‖N‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hN)
  have hG : ∀ m i, rfl_G R x m i = (if m = i then 1 else 0) - 2 / ‖N‖ ^ 2 * N i * N m := by
    intro m i
    simp only [rfl_G, Matrix.of_apply, h]
    simp [EuclideanSpace.inner_single_right]
  have hc : 2 / ‖N‖ ^ 2 * ∑ j, N j ^ 2 = 2 := by
    rw [← hn]
    field_simp
  have h1 : rfl_G R x * rfl_G R x = 1 := by
    ext m i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hG]
    generalize 2 / ‖N‖ ^ 2 = c at hc
    have h4 : ∀ j, ((if m = j then 1 else 0) - c * N j * N m) *
        ((if j = i then 1 else 0) - c * N i * N j) =
        (if m = j then (if j = i then 1 else 0) - c * N i * N j else 0) -
          (if j = i then c * N j * N m else 0) + c * N m * N i * (c * N j ^ 2) := fun j => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', ← Finset.mul_sum, ← Finset.mul_sum, hc]
    simp only [Finset.mem_univ, ite_true]
    ring
  have h2 : (rfl_G R x).transpose = rfl_G R x := by
    ext m i
    rw [Matrix.transpose_apply, hG, hG]
    simp only [eq_comm (a := i)]
    ring
  have h3 : |(rfl_G R x).det| = 1 := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, ← abs_mul_abs_self] at this
    nlinarith [abs_nonneg (rfl_G R x).det]
  refine ⟨h3, fun i k => ?_⟩
  rw [rfl_M, h3, Matrix.inv_eq_left_inv h1, h2, h1, Matrix.one_apply]
  simp

/-- One-sided coefficients extend to Lipschitz functions. -/
private lemma rfl_ext {f ρ : Sp dm → ℝ} {x0 : Sp dm} {ε : ℝ} (hε : 0 < ε) (hρ : Continuous ρ)
    (hf : ContDiffAt ℝ 1 f x0) (h0 : f x0 = 0) (hz : ∀ᶠ x in 𝓝 x0, ρ x = 0 → f x = 0) :
    ∃ (K : NNReal) (g : Sp dm → ℝ), (∀ x, |g x| ≤ ε) ∧ LipschitzWith K g ∧
      ∀ᶠ x in 𝓝 x0, g x = if 0 < ρ x then f x else 0 := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  have h1 : ∀ᶠ x in 𝓝 x0, |f x| < ε := by
    have := hf.continuousAt.abs.tendsto
    rw [h0, abs_zero] at this
    exact this.eventually_lt_const hε
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hz.and ht).and h1)
  have hc : ∀ x ∈ ball x0 r, ∀ y ∈ ball x0 r, 0 < ρ x → ¬ 0 < ρ y →
      |f x| ≤ K * dist x y := by
    intro x hx y hy hx' hy'
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ρ (AffineMap.lineMap y x s) = 0 := by
      have h2 := intermediate_value_Icc (zero_le_one (α := ℝ))
        (hρ.comp (AffineMap.lineMap_continuous (p := y) (q := x))).continuousOn
      have h3 : (0 : ℝ) ∈ Icc ((ρ ∘ AffineMap.lineMap y x) (0 : ℝ))
          ((ρ ∘ AffineMap.lineMap y x) (1 : ℝ)) := by
        simp only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        exact ⟨not_lt.1 hy', hx'.le⟩
      exact h2 h3
    have hzb := (convex_ball x0 r).lineMap_mem hy hx hs
    have h4 := hK.dist_le_mul x (hb x hx).1.2 _ (hb _ hzb).1.2
    rw [(hb _ hzb).1.1 hs0, Real.dist_0_eq_abs] at h4
    refine h4.trans ?_
    gcongr
    rw [dist_comm x y, dist_right_lineMap]
    have : ‖1 - s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    calc ‖1 - s‖ * dist y x ≤ 1 * dist y x := by gcongr
      _ = dist y x := one_mul _
  have hL : LipschitzOnWith K (fun x => if 0 < ρ x then f x else 0) (ball x0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    by_cases hx' : 0 < ρ x <;> by_cases hy' : 0 < ρ y
    · simp only [hx', hy', ite_true]
      exact hK.dist_le_mul x (hb x hx).1.2 y (hb y hy).1.2
    · simp only [hx', hy', ite_true, ite_false]
      rw [Real.dist_0_eq_abs]
      exact hc x hx y hy hx' hy'
    · simp only [hx', hy', ite_true, ite_false]
      rw [dist_comm, Real.dist_0_eq_abs, dist_comm]
      exact hc y hy x hx hy' hx'
    · simp only [hx', hy', ite_false, dist_self]
      positivity
  obtain ⟨g, hg, hg'⟩ := hL.extend_real
  refine ⟨K, fun x => max (-ε) (min (g x) ε), fun x => ?_, ?_, ?_⟩
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · exact (hg.min_const _).const_max _
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    have h5 := abs_lt.1 (hb x hx).2
    simp only [← hg' hx]
    split_ifs
    · rw [min_eq_left h5.2.le, max_eq_right h5.1.le]
    · rw [min_eq_left hε.le, max_eq_right (by linarith)]

private lemma rfl_ell {ε : ℝ} (hε : ε * dm ≤ 1 / 2) (m : Fin dm → Fin dm → ℝ)
    (h : ∀ i k, |m i k| ≤ ε) (ξ : Fin dm → ℝ) :
    1 / 2 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ k, (m i k + if i = k then 1 else 0) * ξ i * ξ k := by
  have h1 : ∀ i k, -(ε / 2 * ξ i ^ 2 + ε / 2 * ξ k ^ 2) + (if i = k then ξ i * ξ k else 0) ≤
      (m i k + if i = k then 1 else 0) * ξ i * ξ k := by
    intro i k
    have h2 : |m i k * ξ i * ξ k| ≤ ε * (|ξ i| * |ξ k|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      gcongr
      exact h i k
    have h3 := neg_abs_le (m i k * ξ i * ξ k)
    have h4 := mul_nonneg ((abs_nonneg _).trans (h i k)) (sq_nonneg (|ξ i| - |ξ k|))
    have h5 : ε * (|ξ i| - |ξ k|) ^ 2 =
        ε * ξ i ^ 2 + ε * ξ k ^ 2 - 2 * (ε * (|ξ i| * |ξ k|)) := by
      rw [← sq_abs (ξ i), ← sq_abs (ξ k)]
      ring
    split_ifs <;> linarith
  refine le_trans ?_ (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 i k)
  have h6 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← sq]
  nlinarith [mul_le_mul_of_nonneg_right hε h6]

/-- Geometric facts on the reflection. -/
private structure E2Geo (ρ : Sp dm → ℝ) (x0 : Sp dm) (r K : ℝ) (R S : Sp dm → Sp dm)
    (A : Fin dm → Fin dm → Sp dm → ℝ) : Prop where
  r_pos : 0 < r
  K_pos : 1 ≤ K
  smR : ∀ x ∈ ball x0 r, ContDiffAt ℝ 2 R x
  inv : ∀ x ∈ ball x0 r, S (R x) = x
  smS : ∀ x ∈ ball x0 r, ContDiffAt ℝ 2 S (R x)
  op : IsOpen (R '' ball x0 r)
  neg : ∀ x ∈ ball x0 r, 0 < ρ x → ρ (R x) < 0
  pos : ∀ x ∈ ball x0 r, ρ x < 0 → 0 < ρ (R x)
  fix : ∀ x ∈ ball x0 r, ρ x = 0 → R x = x
  near : ∀ x ∈ ball x0 r, ‖R x - x‖ ≤ K * |ρ x|
  det_lb : ∀ x ∈ ball x0 r, 1 ≤ K * |(fderiv ℝ R x).det|
  det_ub : ∀ x ∈ ball x0 r, |(fderiv ℝ R x).det| ≤ K
  dR : ∀ x ∈ ball x0 r, ∀ m i, |rfl_G R x m i| ≤ K
  null : volume (ball x0 r ∩ {x | ρ x = 0}) = 0
  A_bd : ∀ i k x, |A i k x| ≤ K
  A_lip : ∀ i k x y, |A i k x - A i k y| ≤ K * ‖x - y‖
  A_ell : ∀ x (ξ : Fin dm → ℝ), 1 / 2 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ k, A i k x * ξ i * ξ k
  A_in : ∀ x ∈ ball x0 r, ρ x < 0 → ∀ i k, A i k x = if i = k then 1 else 0
  A_out : ∀ x ∈ ball x0 r, 0 < ρ x → ∀ m l,
    ∑ i, ∑ k, A i k x * rfl_G R x m i * rfl_G R x l k =
      if m = l then |(fderiv ℝ R x).det| else 0

private lemma rfl_geo {ρ : Sp dm → ℝ} (h : ContDiff ℝ 3 ρ) {x0 : Sp dm} (h0 : ρ x0 = 0)
    (hd : fderiv ℝ ρ x0 ≠ 0) : ∃ (r K : ℝ) (R S : Sp dm → Sp dm)
      (A : Fin dm → Fin dm → Sp dm → ℝ), E2Geo ρ x0 r K R S A := by
  set R := rfl_R ρ with hR
  have hN := rfl_grad_ne hd
  have hR0 := rfl_R_smooth h hN
  have e1 : ∀ᶠ x in 𝓝 x0, gradient ρ x ≠ 0 :=
    (rfl_grad_smooth h).continuous.continuousAt.eventually_ne hN
  obtain ⟨K1, hK1, e2⟩ := rfl_sign h h0 hN
  have hd1 : |(fderiv ℝ R x0).det| = 1 := by
    rw [← rfl_det]
    exact (rfl_refl_matrix hN (rfl_R_deriv h hN h0)).1
  have hd0 : (fderiv ℝ R x0).det ≠ 0 := by
    intro h1
    rw [h1] at hd1
    norm_num at hd1
  have hdc : ContinuousAt (fun x => |(fderiv ℝ R x).det|) x0 := by
    have := (rfl_det_smooth (F := rfl_G R) (rfl_G_smooth hR0)).continuousAt.abs
    simpa only [rfl_det] using this
  have e3 : ∀ᶠ x in 𝓝 x0, 1 / 2 < |(fderiv ℝ R x).det| :=
    hdc.tendsto.eventually_const_lt (by rw [hd1]; norm_num)
  have e4 : ∀ᶠ x in 𝓝 x0, |(fderiv ℝ R x).det| < 2 :=
    hdc.tendsto.eventually_lt_const (by rw [hd1]; norm_num)
  set K2 : ℝ := ∑ m, ∑ i, |rfl_G R x0 m i| + 1
  have e5 : ∀ᶠ x in 𝓝 x0, ∀ m i, |rfl_G R x m i| < K2 := by
    refine eventually_all.2 fun m => eventually_all.2 fun i => ?_
    refine (rfl_G_smooth hR0 m i).continuousAt.abs.tendsto.eventually_lt_const ?_
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    exact (Finset.single_le_sum (f := fun i => |rfl_G R x0 m i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun m => ∑ i, |rfl_G R x0 m i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ m))
  have hMd : (rfl_G R x0).det ≠ 0 := by rwa [rfl_det]
  have e6 : ∀ i k, ∀ᶠ x in 𝓝 x0, ρ x = 0 → rfl_M R i k x = 0 := fun i k => by
    filter_upwards [e1] with x hx hx0
    exact (rfl_refl_matrix hx (rfl_R_deriv h hx hx0)).2 i k
  have hε : 0 < 1 / (2 * ((dm : ℝ) + 1)) := by positivity
  have hε1 : 1 / (2 * ((dm : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg dm : (0 : ℝ) ≤ dm)]
  choose L g hg1 hg2 hg3 using fun i k => rfl_ext hε h.continuous (rfl_M_smooth hR0 hMd i k)
    ((e6 i k).self_of_nhds h0) (e6 i k)
  have e7 : ∀ᶠ x in 𝓝 x0, ∀ i k, g i k x = if 0 < ρ x then rfl_M R i k x else 0 :=
    eventually_all.2 fun i => eventually_all.2 fun k => hg3 i k
  set f' := (fderiv ℝ R x0).toContinuousLinearEquivOfDetNeZero hd0
  have hf' : HasFDerivAt R (f' : Sp dm →L[ℝ] (Sp dm)) x0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hR0.differentiableAt (by simp)).hasFDerivAt
  set e := hR0.toOpenPartialHomeomorph R hf' (by simp)
  have he : (e : Sp dm → Sp dm) = R := ContDiffAt.toOpenPartialHomeomorph_coe hR0 hf' _
  have e8 : ∀ᶠ x in 𝓝 x0, x ∈ e.source :=
    e.open_source.mem_nhds (ContDiffAt.mem_toOpenPartialHomeomorph_source hR0 hf' _)
  obtain ⟨r1, hr1, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (((e1.and e2).and (e3.and e4)).and ((e5.and e7).and e8))
  obtain ⟨r, hrn, hr0, hrr⟩ := ((rfl_null h hN).and (Ioo_mem_nhdsGT hr1)).exists
  have hb' : ∀ x ∈ ball x0 r, _ := fun x hx => hb x (ball_subset_ball hrr.le hx)
  set K : ℝ := K1 + K2 + 7 / 6 + 1 + ∑ i, ∑ k, (L i k : ℝ) with hK
  have hK2 : 0 < K2 := by positivity
  have hL : 0 ≤ ∑ i, ∑ k, (L i k : ℝ) := by positivity
  refine ⟨r, K, R, e.symm, fun i k x => g i k x + if i = k then 1 else 0, ?_⟩
  constructor
  · exact hr0
  · linarith
  · exact fun x hx => rfl_R_smooth h (hb' x hx).1.1.1
  · intro x hx
    rw [← he]
    exact e.left_inv (hb' x hx).2.2
  · intro x hx
    have h1 := (hb' x hx).2.2
    have h2 : e.symm (R x) = x := by
      rw [← he]
      exact e.left_inv h1
    have h3 : (fderiv ℝ R x).det ≠ 0 := by
      intro h4
      have := (hb' x hx).1.2.1
      rw [h4] at this
      norm_num at this
    have h5 := rfl_R_smooth h (hb' x hx).1.1.1
    refine e.contDiffAt_symm (f₀' := (fderiv ℝ R x).toContinuousLinearEquivOfDetNeZero h3) ?_ ?_ ?_
    · rw [← he]
      exact e.map_source h1
    · rw [h2, he, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (h5.differentiableAt (by simp)).hasFDerivAt
    · rw [h2, he]
      exact h5
  · rw [← he]
    exact e.isOpen_image_of_subset_source isOpen_ball fun x hx => (hb' x hx).2.2
  · intro x hx h1
    have h2 := (hb' x hx).1.1.2.1
    rw [abs_of_pos h1] at h2
    linarith [(abs_le.1 h2).2]
  · intro x hx h1
    have h2 := (hb' x hx).1.1.2.1
    rw [abs_of_neg h1] at h2
    linarith [(abs_le.1 h2).1]
  · exact fun x _ h1 => rfl_R_fix h1
  · intro x hx
    refine (hb' x hx).1.1.2.2.trans ?_
    gcongr
    linarith
  · intro x hx
    have := (hb' x hx).1.2.1
    nlinarith
  · intro x hx
    have := (hb' x hx).1.2.2
    linarith
  · intro x hx m i
    have := (hb' x hx).2.1.1 m i
    linarith
  · exact hrn
  · intro i k x
    have h1 := hg1 i k x
    have h2 : |if i = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro i k x y
    have h1 := (hg2 i k).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h1
    rw [add_sub_add_right_eq_sub]
    refine h1.trans ?_
    gcongr
    have h2 : (L i k : ℝ) ≤ ∑ i, ∑ k, (L i k : ℝ) :=
      (Finset.single_le_sum (f := fun k => (L i k : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, (L i k : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i))
    linarith
  · refine fun x ξ => rfl_ell ?_ (fun i k => g i k x) (fun i k => hg1 i k x) ξ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · intro x hx h1 i k
    simp only [(hb' x hx).2.1.2 i k, not_lt.2 h1.le, ite_false, zero_add]
  · intro x hx h1 m l
    have h3 : (rfl_G R x).det ≠ 0 := by
      intro h4
      have := (hb' x hx).1.2.1
      rw [← rfl_det, h4] at this
      norm_num at this
    rw [← rfl_det, ← rfl_M_eq h3 m l]
    simp only [(hb' x hx).2.1.2, h1, ite_true]

section Meas

variable {ρ : Sp dm → ℝ} {x0 : Sp dm} {r K : ℝ} {R S : Sp dm → Sp dm}
  {A : Fin dm → Fin dm → Sp dm → ℝ}

/-- Outer part of the ball. -/
private noncomputable abbrev rfl_P (ρ : Sp dm → ℝ) (x0 : Sp dm) (r : ℝ) : Set (Sp dm) :=
  ball x0 r ∩ {x | 0 < ρ x}

/-- Inner part of the ball. -/
private noncomputable abbrev rfl_Q (ρ : Sp dm → ℝ) (x0 : Sp dm) (r : ℝ) : Set (Sp dm) :=
  ball x0 r ∩ {x | ρ x < 0}

private lemma rfl_P_meas (hρ : ContDiff ℝ 3 ρ) : MeasurableSet (rfl_P ρ x0 r) :=
  (isOpen_ball.inter (isOpen_lt continuous_const hρ.continuous)).measurableSet

private lemma rfl_Q_meas (hρ : ContDiff ℝ 3 ρ) : MeasurableSet (rfl_Q ρ x0 r) :=
  (isOpen_ball.inter (isOpen_lt hρ.continuous continuous_const)).measurableSet

private lemma rfl_contOn (h : E2Geo ρ x0 r K R S A) : ContinuousOn R (ball x0 r) :=
  fun x hx => (h.smR x hx).continuousAt.continuousWithinAt

private lemma rfl_deriv (h : E2Geo ρ x0 r K R S A) {x : Sp dm} (hx : x ∈ ball x0 r) :
    HasFDerivAt R (fderiv ℝ R x) x :=
  ((h.smR x hx).differentiableAt (by simp)).hasFDerivAt

private lemma rfl_inj (h : E2Geo ρ x0 r K R S A) : InjOn R (ball x0 r) :=
  LeftInvOn.injOn (f₁' := S) h.inv

/-- Change of variables. -/
private lemma rfl_cov (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) (f : Sp dm → ℝ) :
    ∫ x in R '' rfl_P ρ x0 r, f x = ∫ x in rfl_P ρ x0 r, |(fderiv ℝ R x).det| * f (R x) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume (rfl_P_meas hρ)
    (fun _ hx => (rfl_deriv h hx.1).hasFDerivWithinAt) ((rfl_inj h).mono inter_subset_left) f

private lemma rfl_image (h : E2Geo ρ x0 r K R S A) :
    R '' rfl_P ρ x0 r = R '' ball x0 r ∩ {x | ρ x < 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, h.neg x hx.1 hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, h1⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    change ρ (R x) < 0 at h1
    change 0 < ρ x
    rcases lt_trichotomy (ρ x) 0 with h2 | h2 | h2
    · exact absurd (h.pos x hx h2) (not_lt.2 h1.le)
    · rw [h.fix x hx h2, h2] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h2

private lemma rfl_R_aem (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) :
    AEMeasurable R (𝓛 (rfl_P ρ x0 r)) :=
  ((rfl_contOn h).mono inter_subset_left).aemeasurable (rfl_P_meas hρ)

private lemma rfl_map (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) :
    (𝓛 (rfl_P ρ x0 r)).map R ≤ ofReal K • 𝓛 {x | ρ x < 0} := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [← lintegral_indicator_one hs, lintegral_map' ((measurable_one.indicator hs).aemeasurable)
    (rfl_R_aem hρ h), smul_apply, smul_eq_mul, ← lintegral_indicator_one hs]
  have hP := rfl_P_meas (x0 := x0) (r := r) hρ
  have hK : 0 ≤ K := zero_le_one.trans h.K_pos
  calc ∫⁻ x in rfl_P ρ x0 r, s.indicator (1 : Sp dm → ℝ≥0∞) (R x)
      ≤ ∫⁻ x in rfl_P ρ x0 r, ofReal K *
          (ofReal |(fderiv ℝ R x).det| * s.indicator (1 : Sp dm → ℝ≥0∞) (R x)) := by
        refine setLIntegral_mono' hP fun x hx => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
        refine le_mul_of_one_le_left zero_le ?_
        rw [ENNReal.one_le_ofReal]
        exact h.det_lb x hx.1
    _ = ofReal K * ∫⁻ x in R '' rfl_P ρ x0 r, s.indicator (1 : Sp dm → ℝ≥0∞) x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP
            (fun x hx => (rfl_deriv h hx.1).hasFDerivWithinAt)
            ((rfl_inj h).mono inter_subset_left)]
    _ ≤ _ := by
        gcongr
        rw [rfl_image h]
        exact inter_subset_right

private lemma rfl_ac (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) :
    (𝓛 (rfl_P ρ x0 r)).map R ≪ 𝓛 {x | ρ x < 0} :=
  (Measure.absolutelyContinuous_of_le (rfl_map hρ h)).trans Measure.smul_absolutelyContinuous

private lemma rfl_ae (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {f g : Sp dm → ℝ}
    (hfg : f =ᵐ[𝓛 {x | ρ x < 0}] g) :
    (fun x => f (R x)) =ᵐ[𝓛 (rfl_P ρ x0 r)] fun x => g (R x) :=
  ae_of_ae_map (rfl_R_aem hρ h) ((rfl_ac hρ h).ae_le hfg)

private lemma rfl_norm (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {f : Sp dm → ℝ}
    (hf : MemLp f 2 (𝓛 {x | ρ x < 0})) :
    MemLp (fun x => f (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ∧
    eLpNorm (fun x => f (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ≤
      ofReal K * eLpNorm f 2 (𝓛 {x | ρ x < 0}) := by
  have h1 : eLpNorm (fun x => f (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ≤
      ofReal K * eLpNorm f 2 (𝓛 {x | ρ x < 0}) := by
    have h2 := eLpNorm_map_measure (p := 2)
      (hf.aestronglyMeasurable.mono_ac (rfl_ac (x0 := x0) (r := r) hρ h)) (rfl_R_aem hρ h)
    change _ = eLpNorm (fun x => f (R x)) 2 _ at h2
    rw [← h2]
    refine (eLpNorm_mono_measure f (rfl_map hρ h)).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top (p := 2) (by simp) f _ hf.aestronglyMeasurable,
      smul_eq_mul]
    gcongr
    have h3 : (1 : ℝ≥0∞) ≤ ofReal K := by
      rw [ENNReal.one_le_ofReal]
      exact h.K_pos
    refine (ENNReal.rpow_le_rpow_of_exponent_le h3 (z := 1) ?_).trans (ENNReal.rpow_one _).le
    norm_num
  exact ⟨h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf), h1⟩

end Meas

private lemma rfl_chi_deriv : ∃ M : ℝ, 0 ≤ M ∧ (∀ s, |s * deriv Real.smoothTransition s| ≤ M) ∧
    ∀ s, 1 < s ∨ s < 0 → deriv Real.smoothTransition s = 0 := by
  have h1 : ∀ s, 1 < s ∨ s < 0 → deriv Real.smoothTransition s = 0 := by
    rintro s (hs | hs)
    · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hs] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hs] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [this.deriv_eq, deriv_const]
  have h2 : Continuous fun s => s * deriv Real.smoothTransition s :=
    continuous_id.mul ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    h2.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s => ?_, h1⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hM s hs).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rw [h1 s hs.symm]
    simp

/-- A smooth function vanishing on `ρ = 0` has no boundary term. -/
private lemma rfl_ibp {ρ ψ : Sp dm → ℝ} (hρ : ContDiff ℝ 3 ρ) (h1 : ContDiff ℝ 1 ψ)
    (h2 : HasCompactSupport ψ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |ψ x| ≤ C * |ρ x|) (k : Fin dm) :
    ∫ x in {x | 0 < ρ x}, ∂ₚ k ψ x = 0 := by
  obtain ⟨M, hM0, hM, hz⟩ := rfl_chi_deriv
  set e : (Sp dm) := EuclideanSpace.single k 1
  set χ := Real.smoothTransition with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have hP : MeasurableSet {x | 0 < ρ x} := (isOpen_lt continuous_const hρ.continuous).measurableSet
  have hk : Continuous (∂ₚ k ψ) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hks : HasCompactSupport (∂ₚ k ψ) :=
    (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Sp dm →L[ℝ] ℝ => L e) (by simp)
  have hki : Integrable (∂ₚ k ψ) := hk.integrable_of_hasCompactSupport hks
  have hke : Continuous fun x => fderiv ℝ ρ x e :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF : ∀ n : ℕ, ContDiff ℝ 3 fun x => χ (n * ρ x) := fun n =>
    (hχs.of_le (by simp)).comp (contDiff_const.mul hρ)
  have hFd : ∀ (n : ℕ) x, fderiv ℝ (fun x => χ (n * ρ x)) x e =
      deriv χ (n * ρ x) * (n * fderiv ℝ ρ x e) := by
    intro n x
    have a1 := ((hρ.differentiable (by simp) x).hasFDerivAt).const_mul (n : ℝ)
    have a2 := ((hχs.differentiable (by simp) (n * ρ x)).hasDerivAt).comp_hasFDerivAt x a1
    have a3 : fderiv ℝ (fun x => χ (n * ρ x)) x = _ := a2.fderiv
    rw [a3]
    simp
  have key : ∀ n : ℕ, ∫ x, χ (n * ρ x) * ∂ₚ k ψ x =
      -∫ x, fderiv ℝ (fun x => χ (n * ρ x)) x e * ψ x := by
    intro n
    have c1 := ((hF n).continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => (hF n).differentiable (by simp) x) fun x _ => h1.differentiable (by simp) x
    · exact (c1.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
    · exact ((hF n).continuous.mul hk).integrable_of_hasCompactSupport hks.mul_left
    · exact ((hF n).continuous.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
  have lim1 : Tendsto (fun n : ℕ => ∫ x, χ (n * ρ x) * ∂ₚ k ψ x) atTop
      (𝓝 (∫ x, {x | 0 < ρ x}.indicator (∂ₚ k ψ) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖∂ₚ k ψ x‖)
      (fun n => ((hF n).continuous.mul hk).aestronglyMeasurable) hki.norm ?_ ?_
    · refine fun n => .of_forall fun x => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · refine .of_forall fun x => ?_
      by_cases hx : 0 < ρ x
      · rw [indicator_of_mem (show x ∈ {x | 0 < ρ x} from hx)]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ x)
        filter_upwards [eventually_ge_atTop N] with n hn
        have : 1 ≤ (n : ℝ) * ρ x := by
          rw [div_lt_iff₀ hx] at hN
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        rw [hχ, Real.smoothTransition.one_of_one_le this, one_mul]
      · rw [indicator_of_notMem (show x ∉ {x | 0 < ρ x} from hx)]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hχ, Real.smoothTransition.zero_of_nonpos, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 hx)
  have lim2 : Tendsto (fun n : ℕ => ∫ x, fderiv ℝ (fun x => χ (n * ρ x)) x e * ψ x) atTop
      (𝓝 (∫ _ : Sp dm, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      ((tsupport ψ).indicator fun x => M * C * |fderiv ℝ ρ x e|) (fun n => ?_) ?_ ?_ ?_
    · exact ((((hF n).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        h1.continuous).aestronglyMeasurable
    · rw [integrable_indicator_iff (isClosed_tsupport ψ).measurableSet]
      exact (continuous_const.mul hke.abs).continuousOn.integrableOn_compact h2
    · refine fun n => .of_forall fun x => ?_
      by_cases hx : x ∈ tsupport ψ
      · rw [indicator_of_mem hx, hFd, Real.norm_eq_abs]
        have b1 := hM (n * ρ x)
        have b2 : |deriv χ (n * ρ x) * (n * fderiv ℝ ρ x e) * ψ x| ≤
            |deriv χ (n * ρ x)| * (n * |fderiv ℝ ρ x e|) * (C * |ρ x|) := by
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast]
          gcongr
          exact hC x
        refine b2.trans ?_
        rw [abs_mul, abs_mul, Nat.abs_cast] at b1
        nlinarith [mul_le_mul_of_nonneg_right b1 (mul_nonneg hC0 (abs_nonneg (fderiv ℝ ρ x e)))]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
    · refine .of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      by_cases hx : ρ x = 0
      · have : ψ x = 0 := by
          have := hC x
          rw [hx, abs_zero, mul_zero] at this
          exact abs_nonpos_iff.1 this
        exact .of_forall fun n => by simp [this]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / |ρ x|)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [hFd, hz, zero_mul, zero_mul]
        have hp := abs_pos.2 hx
        have h3 : 1 < (n : ℝ) * |ρ x| := by
          rw [div_lt_iff₀ hp] at hN
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        rcases lt_or_gt_of_ne hx with h4 | h4
        · rw [abs_of_neg h4] at h3
          right
          linarith
        · rw [abs_of_pos h4] at h3
          exact .inl h3
  rw [← integral_indicator hP]
  have := tendsto_nhds_unique lim1 ((lim2.neg).congr fun n => (key n).symm)
  simpa using this

private lemma rfl_lin (L : Sp dm →L[ℝ] ℝ) (v : Sp dm) :
    L v = ∑ l, L (EuclideanSpace.single l 1) * v l := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin dm) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  simp

private lemma rfl_chain {ζ : Sp dm → ℝ} {R : Sp dm → Sp dm} {x : Sp dm}
    (hζ : DifferentiableAt ℝ ζ (R x)) (hR : DifferentiableAt ℝ R x) (k : Fin dm) :
    ∂ₚ k (fun x => ζ (R x)) x = ∑ l, ∂ₚ l ζ (R x) * rfl_G R x l k := by
  have h1 : fderiv ℝ (fun x => ζ (R x)) x = _ := (hζ.hasFDerivAt.comp x hR.hasFDerivAt).fderiv
  rw [partialDeriv, h1, ContinuousLinearMap.comp_apply, rfl_lin]
  rfl

private lemma rfl_mul_test {B : Set (Sp dm)} {q φ : Sp dm → ℝ} (hq : ∀ x ∈ B, ContDiffAt ℝ 1 q x)
    (hφ : IsTestFunctionOn B φ) : ContDiff ℝ 1 (fun x => q x * φ x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact (hq x (hφ.2.2 hx)).mul (hφ.1.contDiffAt.of_le (by simp))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private lemma rfl_pd_zero {φ : Sp dm → ℝ} {x : Sp dm} (hx : x ∉ tsupport φ) (k : Fin dm) :
    ∂ₚ k φ x = 0 := by
  rw [partialDeriv, image_eq_zero_of_notMem_tsupport
    fun h => hx (tsupport_fderiv_subset ℝ h)]
  rfl

private lemma rfl_pd_cont {φ : Sp dm → ℝ} (h : ContDiff ℝ 1 φ) (k : Fin dm) :
    Continuous (∂ₚ k φ) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma rfl_pd_mul {f g : Sp dm → ℝ} {x : Sp dm} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin dm) :
    ∂ₚ k (fun x => f x * g x) x =
      f x * ∂ₚ k g x + ∂ₚ k f x * g x := by
  rw [partialDeriv, fderiv_fun_mul hf hg]
  simp [partialDeriv]
  ring

private lemma rfl_mul_cont {B : Set (Sp dm)} (hB : IsOpen B) {q φ : Sp dm → ℝ}
    (hq : ContinuousOn q B) (h1 : Continuous φ) (h3 : tsupport φ ⊆ B) :
    Continuous (fun x => q x * φ x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact (hq.continuousAt (hB.mem_nhds (h3 hx))).mul h1.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private lemma rfl_mul_int {B : Set (Sp dm)} (hB : IsOpen B) {q φ : Sp dm → ℝ}
    (hq : ContinuousOn q B) (h1 : Continuous φ) (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ B) :
    Integrable (fun x => q x * φ x) :=
  (rfl_mul_cont hB hq h1 h3).integrable_of_hasCompactSupport h2.mul_left

private lemma rfl_pd_test {B : Set (Sp dm)} {φ : Sp dm → ℝ} (h : IsTestFunctionOn B φ)
    (k : Fin dm) :
    HasCompactSupport (∂ₚ k φ) ∧ tsupport (∂ₚ k φ) ⊆ B := by
  have h1 : tsupport (∂ₚ k φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra h2
    exact hx (rfl_pd_zero h2 k)
  exact ⟨h.2.1.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans h.2.2⟩

section Smooth

variable {ρ : Sp dm → ℝ} {x0 : Sp dm} {r K : ℝ} {R S : Sp dm → Sp dm}
  {A : Fin dm → Fin dm → Sp dm → ℝ}

private lemma rfl_G_cont (h : E2Geo ρ x0 r K R S A) (m i : Fin dm) :
    ContinuousOn (fun x => rfl_G R x m i) (ball x0 r) := fun x hx =>
  (rfl_G_smooth (h.smR x hx) m i).continuousAt.continuousWithinAt

private lemma rfl_split (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {f : Sp dm → ℝ}
    (hf : IntegrableOn f (ball x0 r)) :
    ∫ x in ball x0 r, f x = (∫ x in rfl_Q ρ x0 r, f x) + ∫ x in rfl_P ρ x0 r, f x := by
  rw [← setIntegral_union ?_ (rfl_P_meas hρ) (hf.mono_set inter_subset_left)
    (hf.mono_set inter_subset_left)]
  · refine setIntegral_congr_set ?_
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null ?_ h.null
      rintro x ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      by_contra h1
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · exact hx' (.inl ⟨hx, h2⟩)
      · exact hx' (.inr ⟨hx, h2⟩)
    · rw [sdiff_eq_empty.2 (union_subset inter_subset_left inter_subset_left), measure_empty]
  · refine disjoint_left.2 fun x hx hx' => ?_
    exact lt_asymm (show ρ x < 0 from hx.2) hx'.2

/-- Weak derivative of the reflected smooth function. -/
private lemma rfl_smooth (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {ζ φ : Sp dm → ℝ}
    (h1 : ContDiff ℝ ∞ ζ) (h2 : HasCompactSupport ζ)
    (hφ : IsTestFunctionOn (ball x0 r) φ) (k : Fin dm) :
    (∫ x in rfl_Q ρ x0 r, (ζ x * ∂ₚ k φ x + ∂ₚ k ζ x * φ x)) +
      ∫ x in rfl_P ρ x0 r, (ζ (R x) * ∂ₚ k φ x +
        (∑ l, ∂ₚ l ζ (R x) * rfl_G R x l k) * φ x) = 0 := by
  have a1 : ∫ x in ball x0 r, (ζ x * ∂ₚ k φ x + ∂ₚ k ζ x * φ x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← cal_int ((h1.mul hφ.1).of_le (by simp)) hφ.2.1.mul_left k]
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact (rfl_pd_mul (h1.differentiable (by simp) x) (hφ.1.differentiable (by simp) x) k).symm
    · intro x hx
      have hx' : x ∉ tsupport φ := fun h' => hx (hφ.2.2 h')
      rw [rfl_pd_zero hx', image_eq_zero_of_notMem_tsupport hx']
      simp
  have i1 : IntegrableOn (fun x => ζ x * ∂ₚ k φ x + ∂ₚ k ζ x * φ x)
      (ball x0 r) :=
    (((h1.continuous.mul (rfl_pd_cont (hφ.1.of_le (by simp)) k)).add
      ((rfl_pd_cont (h1.of_le (by simp)) k).mul
      hφ.1.continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBall x0 r)).mono_set Metric.ball_subset_closedBall
  rw [rfl_split hρ h i1] at a1
  set q : Sp dm → ℝ := fun x => ζ (R x) - ζ x
  have hq : ∀ x ∈ ball x0 r, ContDiffAt ℝ 1 q x := fun x hx =>
    have h1' : ContDiff ℝ 1 ζ := h1.of_le (by simp)
    (h1'.contDiffAt.comp x ((h.smR x hx).of_le (by norm_num))).sub h1'.contDiffAt
  have hψ := rfl_mul_test hq hφ
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) h2 h1 (by simp)
  obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hK : 0 ≤ K := zero_le_one.trans h.K_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0)
  have a2 := rfl_ibp hρ hψ hφ.2.1.mul_left (C := L * K * M) (by positivity) (fun x => by
    by_cases hx : x ∈ ball x0 r
    · have b1 := hL.dist_le_mul (R x) x
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at b1
      have b2 := h.near x hx
      have b3 : |φ x| ≤ M := hM x
      rw [abs_mul]
      calc |q x| * |φ x| ≤ (L * (K * |ρ x|)) * M := by
            gcongr
            exact b1.trans (by gcongr)
        _ = L * K * M * |ρ x| := by ring
    · have hx' : x ∉ tsupport φ := fun h' => hx (hφ.2.2 h')
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero, abs_zero]
      positivity) k
  have a3 : ∫ x in rfl_P ρ x0 r, ∂ₚ k (fun x => q x * φ x) x = 0 := by
    rw [← a2]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_lt continuous_const hρ.continuous).measurableSet inter_subset_right ?_ |>.symm
    rintro x ⟨hx, hx1⟩
    refine rfl_pd_zero (fun hx' => hx1 ⟨hφ.2.2 (closure_mono ?_ hx'), hx⟩) k
    exact Function.support_mul_subset_right _ _
  rw [← a1, add_right_inj, ← sub_eq_zero, ← integral_sub ?_ ?_, ← a3]
  · refine setIntegral_congr_fun (rfl_P_meas hρ) fun x hx => ?_
    have d1 : DifferentiableAt ℝ R x := (rfl_deriv h hx.1).differentiableAt
    have d2 := h1.differentiable (by simp)
    have d3 : DifferentiableAt ℝ (fun x => ζ (R x)) x := (d2 (R x)).comp x d1
    have d5 : DifferentiableAt ℝ q x := d3.sub (d2 x)
    have d6 := rfl_chain (d2 (R x)) d1 k
    rw [rfl_pd_mul d5 (hφ.1.differentiable (by simp) x), ← d6]
    have d4 : ∂ₚ k q x = ∂ₚ k (fun x => ζ (R x)) x - ∂ₚ k ζ x := by
      simp only [partialDeriv, q]
      rw [fderiv_fun_sub d3 (d2 x)]
      rfl
    rw [d4]
    simp only [q]
    ring
  · have c1 := h1.continuous.comp_continuousOn (rfl_contOn h)
    have c2 : ContinuousOn (fun x => ∑ l, ∂ₚ l ζ (R x) * rfl_G R x l k)
        (ball x0 r) := continuousOn_finsetSum _ fun l _ =>
      ((rfl_pd_cont (h1.of_le (by simp)) l).comp_continuousOn (rfl_contOn h)).mul (rfl_G_cont h l k)
    have c3 := rfl_pd_test hφ k
    exact ((rfl_mul_int isOpen_ball c1 (rfl_pd_cont (hφ.1.of_le (by simp)) k) c3.1 c3.2).add
      (rfl_mul_int isOpen_ball c2 hφ.1.continuous hφ.2.1 hφ.2.2)).integrableOn
  · exact i1.mono_set inter_subset_left

end Smooth

private lemma rfl_cs {μ : Measure (Sp dm)} {f g : Sp dm → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx']
    simp [mul_comm]
  rw [← h1, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private lemma rfl_im {μ : Measure (Sp dm)} {f g : Sp dm → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

private lemma rfl_func {μ ν : Measure (Sp dm)} {T : Sp dm → Sp dm} {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ f : Sp dm → ℝ, MemLp f 2 μ → MemLp (fun x => f (T x)) 2 ν ∧
      eLpNorm (fun x => f (T x)) 2 ν ≤ ofReal K * eLpNorm f 2 μ)
    (h2 : ∀ f g : Sp dm → ℝ, f =ᵐ[μ] g → (fun x => f (T x)) =ᵐ[ν] fun x => g (T x))
    {b : Sp dm → ℝ} (hb : MemLp b 2 ν) :
    Continuous fun f : Lp ℝ 2 μ => ∫ x, f (T x) * b x ∂ν := by
  refine LipschitzWith.continuous (K := (K * (eLpNorm b 2 ν).toReal).toNNReal)
    (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have e1 := h1 _ (Lp.memLp f)
  have e2 := h1 _ (Lp.memLp g)
  have e3 := h1 _ (Lp.memLp (f - g))
  rw [← integral_sub (rfl_im e1.1 hb) (rfl_im e2.1 hb)]
  have e4 : ∫ x, (f (T x) * b x - g (T x) * b x) ∂ν = ∫ x, (f - g : Lp ℝ 2 μ) (T x) * b x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h2 _ _ (Lp.coeFn_sub f g)] with x hx
    rw [hx, Pi.sub_apply]
    ring
  rw [e4, Real.norm_eq_abs]
  refine (rfl_cs e3.1 hb).trans ?_
  have e5 : (eLpNorm (fun x => (f - g : Lp ℝ 2 μ) (T x)) 2 ν).toReal ≤ K * ‖f - g‖ := by
    rw [Lp.norm_def]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (f - g)).ne)
      e3.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at this
  calc _ ≤ K * ‖f - g‖ * (eLpNorm b 2 ν).toReal := by gcongr
    _ = _ := by ring

section Limit

variable {ρ : Sp dm → ℝ} {x0 : Sp dm} {r K : ℝ} {R S : Sp dm → Sp dm}
  {A : Fin dm → Fin dm → Sp dm → ℝ}

private lemma rfl_Q_le : 𝓛 (rfl_Q ρ x0 r) ≤ 𝓛 {x | ρ x < 0} :=
  Measure.restrict_mono inter_subset_right le_rfl

private lemma rfl_func_Q {b : Sp dm → ℝ} (hb : MemLp b 2 (𝓛 (rfl_Q ρ x0 r))) :
    Continuous fun f : HH {x | ρ x < 0} => ∫ x in rfl_Q ρ x0 r, f x * b x :=
  rfl_func (T := id) zero_le_one (fun f hf => ⟨hf.mono_measure rfl_Q_le, by
    rw [ENNReal.ofReal_one, one_mul]
    exact eLpNorm_mono_measure f rfl_Q_le⟩) (fun _ _ h => ae_mono rfl_Q_le h) hb

private lemma rfl_func_P (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {b : Sp dm → ℝ}
    (hb : MemLp b 2 (𝓛 (rfl_P ρ x0 r))) :
    Continuous fun f : HH {x | ρ x < 0} => ∫ x in rfl_P ρ x0 r, f (R x) * b x :=
  rfl_func (zero_le_one.trans h.K_pos) (fun _ hf => rfl_norm hρ h hf) (fun _ _ => rfl_ae hρ h) hb

/-- Weak derivative identity, split. -/
private noncomputable def rfl_I (ρ : Sp dm → ℝ) (x0 : Sp dm) (r : ℝ) (R : Sp dm → Sp dm)
    (φ : Sp dm → ℝ) (k : Fin dm) (f0 : Sp dm → ℝ) (f : Fin dm → Sp dm → ℝ) : ℝ :=
  (∫ x in rfl_Q ρ x0 r, f0 x * ∂ₚ k φ x) + (∫ x in rfl_Q ρ x0 r, f k x * φ x) +
    (∫ x in rfl_P ρ x0 r, f0 (R x) * ∂ₚ k φ x) +
      ∑ l, ∫ x in rfl_P ρ x0 r, f l (R x) * (rfl_G R x l k * φ x)

private lemma rfl_test_mem (h : E2Geo ρ x0 r K R S A) {φ : Sp dm → ℝ}
    (hφ : IsTestFunctionOn (ball x0 r) φ) (k : Fin dm) (s : Set (Sp dm)) :
    MemLp φ 2 (𝓛 s) ∧ MemLp (∂ₚ k φ) 2 (𝓛 s) ∧
      ∀ l, MemLp (fun x => rfl_G R x l k * φ x) 2 (𝓛 s) := by
  refine ⟨(test_memLp hφ.1 hφ.2.1).1, (test_memLp hφ.1 hφ.2.1).2 k, fun l => ?_⟩
  exact ((rfl_mul_cont isOpen_ball (rfl_G_cont h l k) hφ.1.continuous
    hφ.2.2).memLp_of_hasCompactSupport hφ.2.1.mul_left).restrict s

private lemma rfl_I_eq (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {φ : Sp dm → ℝ}
    (hφ : IsTestFunctionOn (ball x0 r) φ) (k : Fin dm) {f0 : Sp dm → ℝ}
    {f : Fin dm → Sp dm → ℝ} (h0 : MemLp f0 2 (𝓛 {x | ρ x < 0}))
    (h1 : ∀ l, MemLp (f l) 2 (𝓛 {x | ρ x < 0})) :
    rfl_I ρ x0 r R φ k f0 f =
      (∫ x in rfl_Q ρ x0 r, (f0 x * ∂ₚ k φ x + f k x * φ x)) +
      ∫ x in rfl_P ρ x0 r, (f0 (R x) * ∂ₚ k φ x +
        (∑ l, f l (R x) * rfl_G R x l k) * φ x) := by
  obtain ⟨a1, a2, -⟩ := rfl_test_mem h hφ k (rfl_Q ρ x0 r)
  obtain ⟨-, b2, b3⟩ := rfl_test_mem h hφ k (rfl_P ρ x0 r)
  have c1 : ∀ l, Integrable (fun x => f l (R x) * (rfl_G R x l k * φ x))
      (𝓛 (rfl_P ρ x0 r)) := fun l =>
    rfl_im (rfl_norm hρ h (h1 l)).1 (b3 l)
  rw [rfl_I, integral_add (rfl_im (h0.mono_measure rfl_Q_le) a2)
    (rfl_im ((h1 k).mono_measure rfl_Q_le) a1)]
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_add (rfl_im (rfl_norm hρ h h0).1 b2) (integrable_finsetSum _ fun l _ => c1 l),
    integral_finsetSum _ fun l _ => c1 l]
  ring

private lemma rfl_I_congr (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {φ : Sp dm → ℝ}
    (k : Fin dm) {f0 g0 : Sp dm → ℝ} {f g : Fin dm → Sp dm → ℝ}
    (h0 : f0 =ᵐ[𝓛 {x | ρ x < 0}] g0)
    (h1 : ∀ l, f l =ᵐ[𝓛 {x | ρ x < 0}] g l) :
    rfl_I ρ x0 r R φ k f0 f = rfl_I ρ x0 r R φ k g0 g := by
  have q : ∀ {f g : Sp dm → ℝ} (b : Sp dm → ℝ), f =ᵐ[𝓛 {x | ρ x < 0}] g →
      ∫ x in rfl_Q ρ x0 r, f x * b x = ∫ x in rfl_Q ρ x0 r, g x * b x := fun {f g} b hfg => by
    have hfg' : f =ᵐ[𝓛 (rfl_Q ρ x0 r)] g := ae_mono rfl_Q_le hfg
    exact integral_congr_ae (hfg'.mono fun x hx => by simp only [hx])
  have p : ∀ {f g : Sp dm → ℝ} (b : Sp dm → ℝ), f =ᵐ[𝓛 {x | ρ x < 0}] g →
      ∫ x in rfl_P ρ x0 r, f (R x) * b x = ∫ x in rfl_P ρ x0 r, g (R x) * b x := fun b hfg =>
    integral_congr_ae ((rfl_ae hρ h hfg).mono fun x hx => by simp only [hx])
  simp only [rfl_I]
  rw [q _ h0, q _ (h1 k), p _ h0]
  congr 1
  exact Finset.sum_congr rfl fun l _ => p _ (h1 l)

private lemma rfl_I_cont (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {φ : Sp dm → ℝ}
    (hφ : IsTestFunctionOn (ball x0 r) φ) (k : Fin dm) :
    Continuous fun w : VV {x | ρ x < 0} =>
      rfl_I ρ x0 r R φ k (inc _ w) (fun l => gr _ w l) := by
  obtain ⟨a1, a2, -⟩ := rfl_test_mem h hφ k (rfl_Q ρ x0 r)
  obtain ⟨-, b2, b3⟩ := rfl_test_mem h hφ k (rfl_P ρ x0 r)
  have g : ∀ l, Continuous fun w : VV {x | ρ x < 0} => gr _ w l := fun l =>
    (PiLp.proj 2 (fun _ : Fin dm => HH {x | ρ x < 0}) (𝕜 := ℝ) l).continuous.comp (gr _).continuous
  exact ((((rfl_func_Q a2).comp (inc _).continuous).add ((rfl_func_Q a1).comp (g k))).add
    ((rfl_func_P hρ h b2).comp (inc _).continuous)).add
      (continuous_finsetSum _ fun l _ => (rfl_func_P hρ h (b3 l)).comp (g l))

/-- Weak derivative of the even extension. -/
private lemma rfl_weak (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A)
    (hd : ∀ v : VV {x | ρ x < 0}, ∀ η > 0, ∃ ζ : Sp dm → ℝ, ContDiff ℝ ∞ ζ ∧
      HasCompactSupport ζ ∧ ∃ w : VV {x | ρ x < 0}, inc _ w = mk {x | ρ x < 0} ζ ∧
        (∀ i, gr _ w i = mk {x | ρ x < 0} (∂ₚ i ζ)) ∧ ‖w - v‖ < η)
    {φ : Sp dm → ℝ} (hφ : IsTestFunctionOn (ball x0 r) φ) (k : Fin dm)
    (v : VV {x | ρ x < 0}) : rfl_I ρ x0 r R φ k (inc _ v) (fun l => gr _ v l) = 0 := by
  have hc := isClosed_singleton (x := (0 : ℝ)).preimage (rfl_I_cont hρ h hφ k)
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
  obtain ⟨ζ, h1, h2, w, h3, h4, h5⟩ := hd v η hη
  refine ⟨w, ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have m := test_memLp (Ω := {x | ρ x < 0}) h1 h2
  change rfl_I ρ x0 r R φ k (inc _ w) (fun l => gr _ w l) = 0
  rw [rfl_I_congr hρ h k (g0 := ζ) (g := fun l => ∂ₚ l ζ) (by rw [h3]; exact mk_ae m.1)
    (fun l => by rw [h4]; exact mk_ae (m.2 l)), rfl_I_eq hρ h hφ k m.1 m.2]
  exact rfl_smooth hρ h h1 h2 hφ k

end Limit

private lemma rfl_comm4 (F : Fin dm → Fin dm → Fin dm → Fin dm → ℝ) :
    ∑ i, ∑ k, ∑ m, ∑ l, F i k m l = ∑ m, ∑ l, ∑ i, ∑ k, F i k m l := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

private lemma rfl_alg (A G : Fin dm → Fin dm → ℝ) (d : ℝ) (f g : Fin dm → ℝ)
    (h : ∀ m l, ∑ i, ∑ k, A i k * G m i * G l k = if m = l then d else 0) :
    ∑ i, ∑ k, A i k * (∑ m, f m * G m i) * (∑ l, g l * G l k) = ∑ l, d * (f l * g l) := by
  have h1 : ∑ i, ∑ k, A i k * (∑ m, f m * G m i) * (∑ l, g l * G l k) =
      ∑ m, ∑ l, f m * g l * ∑ i, ∑ k, A i k * G m i * G l k := by
    refine Eq.trans ?_ ((rfl_comm4 fun i k m l => f m * g l * (A i k * G m i * G l k)).trans
      (by simp only [Finset.mul_sum]))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  simp only [h]
  simp [mul_comm]

section Equation

variable {ρ : Sp dm → ℝ} {x0 : Sp dm} {r K : ℝ} {R S : Sp dm → Sp dm}
  {A : Fin dm → Fin dm → Sp dm → ℝ}

/-- Transported test function. -/
private lemma rfl_phi (h : E2Geo ρ x0 r K R S A) {φ : Sp dm → ℝ}
    (hφ : IsTestFunctionOn (ball x0 r) φ) :
    ∃ Φ : Sp dm → ℝ, (ContDiff ℝ 1 Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ R '' ball x0 r) ∧
      (∀ x ∈ ball x0 r, Φ (R x) = φ x) ∧
      ∀ x ∈ ball x0 r, ∀ k, ∂ₚ k φ x =
        ∑ l, ∂ₚ l Φ (R x) * rfl_G R x l k := by
  set Φ := (R '' ball x0 r).indicator fun y => φ (S y) with hΦ
  have h1 : ∀ x ∈ ball x0 r, Φ (R x) = φ x := fun x hx => by
    rw [hΦ, indicator_of_mem (mem_image_of_mem R hx), h.inv x hx]
  have hc : IsCompact (R '' tsupport φ) :=
    hφ.2.1.isCompact.image_of_continuousOn ((rfl_contOn h).mono hφ.2.2)
  have h0 : ∀ y, y ∉ R '' tsupport φ → Φ y = 0 := by
    intro y hy
    by_cases hy' : y ∈ R '' ball x0 r
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [h1 x hx]
      exact image_eq_zero_of_notMem_tsupport fun h' => hy (mem_image_of_mem R h')
    · rw [hΦ, indicator_of_notMem hy']
  have hs : tsupport Φ ⊆ R '' tsupport φ := by
    refine closure_minimal (fun y hy => ?_) hc.isClosed
    by_contra h2
    exact hy (h0 y h2)
  have hsm : ContDiff ℝ 1 Φ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ R '' tsupport φ
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' := hφ.2.2 hx
      refine ((hφ.1.contDiffAt.of_le (by simp)).comp (R x)
        ((h.smS x hx').of_le (by norm_num))).congr_of_eventuallyEq ?_
      filter_upwards [h.op.mem_nhds (mem_image_of_mem R hx')] with y hy
      rw [hΦ, indicator_of_mem hy]
      rfl
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy] with y hy
      exact h0 y hy
  refine ⟨Φ, ⟨hsm, hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_mono hφ.2.2)⟩, h1, fun x hx k => ?_⟩
  rw [← rfl_chain (hsm.differentiable (by simp) (R x)) (rfl_deriv h hx).differentiableAt k]
  have h2 : (fun x => Φ (R x)) =ᶠ[𝓝 x] φ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h1 y hy
  rw [partialDeriv, partialDeriv, h2.fderiv_eq]

private lemma rfl_pair (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) (F b : Sp dm → ℝ)
    (hb : ∀ y, y ∉ R '' ball x0 r → b y = 0) :
    ∫ x in {x | ρ x < 0}, F x * b x =
      ∫ x in rfl_P ρ x0 r, |(fderiv ℝ R x).det| * (F (R x) * b (R x)) := by
  rw [← rfl_cov hρ h fun x => F x * b x, rfl_image h]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_lt hρ.continuous continuous_const).measurableSet inter_subset_right ?_
  rintro x ⟨hx, hx1⟩
  rw [hb x fun hx' => hx1 ⟨hx', hx⟩, mul_zero]

private lemma rfl_pairQ (hρ : ContDiff ℝ 3 ρ) (F b : Sp dm → ℝ)
    (hb : ∀ y, y ∉ ball x0 r → b y = 0) :
    ∫ x in {x | ρ x < 0}, F x * b x = ∫ x in rfl_Q ρ x0 r, F x * b x := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_lt hρ.continuous continuous_const).measurableSet inter_subset_right ?_
  rintro x ⟨hx, hx1⟩
  rw [hb x fun hx' => hx1 ⟨hx', hx⟩, mul_zero]

private lemma rfl_memLp (Ω : Set (Sp dm)) {φ : Sp dm → ℝ} (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) :
    MemLp φ 2 (𝓛 Ω) ∧ ∀ i, MemLp (∂ₚ i φ) 2 (𝓛 Ω) :=
  ⟨(h1.continuous.memLp_of_hasCompactSupport h2).restrict Ω, fun i =>
    ((rfl_pd_cont h1 i).memLp_of_hasCompactSupport ((h2.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Sp dm →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp))).restrict Ω⟩

/-- `C¹` functions with compact support are in `H¹`. -/
private lemma rfl_vv (Ω : Set (Sp dm)) {ζ : Sp dm → ℝ} (h1 : ContDiff ℝ 1 ζ)
    (h2 : HasCompactSupport ζ) :
    ∃ v : VV Ω, inc Ω v = mk Ω ζ ∧ ∀ i, gr Ω v i = mk Ω (∂ₚ i ζ) := by
  have m := rfl_memLp Ω h1 h2
  refine ⟨⟨WithLp.toLp 2 (mk Ω ζ, WithLp.toLp 2 fun i => mk Ω (∂ₚ i ζ)),
    (mem_gradSub _).2 fun i φ hφ => ?_⟩, rfl, fun i => rfl⟩
  have e1 : ∫ x in Ω, mk Ω ζ x * ∂ₚ i φ x = ∫ x, ζ x * ∂ₚ i φ x := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [rfl_pd_zero fun h' => hx (hφ.2.2 h'), mul_zero])
    exact integral_congr_ae ((mk_ae m.1).mono fun x hx => by simp only [hx])
  have e2 : ∫ x in Ω, mk Ω (∂ₚ i ζ) x * φ x = ∫ x, ∂ₚ i ζ x * φ x := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hφ.2.2 h'), mul_zero])
    exact integral_congr_ae ((mk_ae (m.2 i)).mono fun x hx => by simp only [hx])
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have e3 : ∫ x, ζ x * ∂ₚ i φ x = -∫ x, ∂ₚ i ζ x * φ x := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => h1.differentiable (by simp) x) fun x _ => hφ1.differentiable (by simp) x
    · exact ((rfl_pd_cont h1 i).mul hφ1.continuous).integrable_of_hasCompactSupport
        hφ.2.1.mul_left
    · exact (h1.continuous.mul (rfl_pd_cont hφ1 i)).integrable_of_hasCompactSupport h2.mul_right
    · exact (h1.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport h2.mul_right
  change ∫ x in Ω, mk Ω ζ x * ∂ₚ i φ x = -∫ x in Ω, mk Ω (∂ₚ i ζ) x * φ x
  rw [e1, e2, e3]

/-- The Neumann equation tested with a `C¹` function. -/
private lemma rfl_test {Ω : Set (Sp dm)} {j : VV Ω} {a : HH Ω}
    (hj : ∀ v, ⟪a, inc Ω v⟫ = ⟪gr Ω j, gr Ω v⟫) {ζ : Sp dm → ℝ} (h1 : ContDiff ℝ 1 ζ)
    (h2 : HasCompactSupport ζ) :
    ∫ x in Ω, a x * ζ x = ∑ i, ∫ x in Ω, gr Ω j i x * ∂ₚ i ζ x := by
  obtain ⟨v, hv, hv'⟩ := rfl_vv Ω h1 h2
  have m := rfl_memLp Ω h1 h2
  have h3 := hj v
  rw [PiLp.inner_apply, hh_inner, hv] at h3
  simp only [hh_inner, hv'] at h3
  have q : ∀ {F b : Sp dm → ℝ}, MemLp b 2 (𝓛 Ω) →
      ∫ x in Ω, F x * mk Ω b x = ∫ x in Ω, F x * b x := fun hb =>
    integral_congr_ae ((mk_ae hb).mono fun x hx => by simp only [hx])
  rw [q m.1] at h3
  rw [h3]
  exact Finset.sum_congr rfl fun i _ => q (m.2 i)

private lemma rfl_eqn (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {j : VV {x | ρ x < 0}}
    {a : HH {x | ρ x < 0}} (hj : ∀ v, ⟪a, inc _ v⟫ = ⟪gr _ j, gr _ v⟫)
    {φ : Sp dm → ℝ} (hφ : IsTestFunctionOn (ball x0 r) φ) :
    ((∫ x in rfl_Q ρ x0 r, ∑ i, gr _ j i x * ∂ₚ i φ x) =
      ∫ x in rfl_Q ρ x0 r, a x * φ x) ∧
    (∫ x in rfl_P ρ x0 r, ∑ i, ∑ k, A i k x * (∑ m, gr _ j m (R x) * rfl_G R x m i) *
      ∂ₚ k φ x) = ∫ x in rfl_P ρ x0 r, |(fderiv ℝ R x).det| * a (R x) * φ x := by
  have hoff : ∀ {ψ : Sp dm → ℝ} {B : Set (Sp dm)}, tsupport ψ ⊆ B → ∀ y, y ∉ B →
      ψ y = 0 ∧ ∀ i, ∂ₚ i ψ y = 0 := fun hψ y hy =>
    ⟨image_eq_zero_of_notMem_tsupport fun h' => hy (hψ h'),
      rfl_pd_zero fun h' => hy (hψ h')⟩
  constructor
  · have h1 := rfl_test hj (hφ.1.of_le (by simp)) hφ.2.1
    rw [rfl_pairQ hρ _ _ fun y hy => (hoff hφ.2.2 y hy).1] at h1
    rw [h1, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ =>
        (rfl_pairQ hρ _ _ fun y hy => (hoff hφ.2.2 y hy).2 i).symm
    · intro i _
      exact rfl_im ((Lp.memLp _).mono_measure rfl_Q_le) ((test_memLp hφ.1 hφ.2.1).2 i)
  · obtain ⟨Φ, h1, h2, h3⟩ := rfl_phi h hφ
    have h4 := rfl_test hj h1.1 h1.2.1
    rw [rfl_pair hρ h _ _ fun y hy => (hoff h1.2.2 y hy).1] at h4
    have h5 : ∫ x in rfl_P ρ x0 r, |(fderiv ℝ R x).det| * a (R x) * φ x =
        ∫ x in rfl_P ρ x0 r, |(fderiv ℝ R x).det| * (a (R x) * Φ (R x)) := by
      refine setIntegral_congr_fun (rfl_P_meas hρ) fun x hx => ?_
      simp only [h2 x hx.1]
      ring
    have h6 : ∫ x in rfl_P ρ x0 r, ∑ i, ∑ k, A i k x * (∑ m, gr _ j m (R x) * rfl_G R x m i) *
        ∂ₚ k φ x = ∫ x in rfl_P ρ x0 r, ∑ l, |(fderiv ℝ R x).det| *
          (gr _ j l (R x) * ∂ₚ l Φ (R x)) := by
      refine setIntegral_congr_fun (rfl_P_meas hρ) fun x hx => ?_
      simp only [h3 x hx.1]
      exact rfl_alg (fun i k => A i k x) (rfl_G R x) _ (fun l => gr _ j l (R x))
        (fun l => ∂ₚ l Φ (R x)) (h.A_out x hx.1 hx.2)
    rw [h5, h6, h4, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ =>
        (rfl_pair hρ h _ _ fun y hy => (hoff h1.2.2 y hy).2 i).symm
    · intro i _
      have m1 : IntegrableOn (fun x => gr _ j i x * ∂ₚ i Φ x) (R '' rfl_P ρ x0 r) := by
        refine IntegrableOn.mono_set (t := {x | ρ x < 0})
          (rfl_im (Lp.memLp _) ((rfl_memLp _ h1.1 h1.2.1).2 i)) ?_
        rw [rfl_image h]
        exact inter_subset_right
      exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (rfl_P_meas hρ)
        (fun _ hx => (rfl_deriv h hx.1).hasFDerivWithinAt)
        ((rfl_inj h).mono inter_subset_left) _).1 m1

end Equation

section Assemble

variable {ρ : Sp dm → ℝ} {x0 : Sp dm} {r K : ℝ} {R S : Sp dm → Sp dm}
  {A : Fin dm → Fin dm → Sp dm → ℝ}

/-- Piecewise function. -/
private noncomputable def rfl_E (ρ p q : Sp dm → ℝ) (x : Sp dm) : ℝ :=
  if ρ x < 0 then p x else if 0 < ρ x then q x else 0

private lemma rfl_E_Q {p q : Sp dm → ℝ} {x : Sp dm} (hx : x ∈ rfl_Q ρ x0 r) :
    rfl_E ρ p q x = p x := ite_eq_left hx.2

private lemma rfl_E_P {p q : Sp dm → ℝ} {x : Sp dm} (hx : x ∈ rfl_P ρ x0 r) :
    rfl_E ρ p q x = q x := by
  have h1 : 0 < ρ x := hx.2
  rw [rfl_E, ite_eq_right (not_lt.2 h1.le), ite_eq_left h1]

private lemma rfl_E_mem (hρ : ContDiff ℝ 3 ρ) {p q : Sp dm → ℝ}
    (hp : MemLp p 2 (𝓛 (rfl_Q ρ x0 r)))
    (hq : MemLp q 2 (𝓛 (rfl_P ρ x0 r))) :
    MemLp (rfl_E ρ p q) 2 (𝓛 (ball x0 r)) ∧
      eLpNorm (rfl_E ρ p q) 2 (𝓛 (ball x0 r)) ≤
        eLpNorm p 2 (𝓛 (rfl_Q ρ x0 r)) +
          eLpNorm q 2 (𝓛 (rfl_P ρ x0 r)) := by
  have m1 : MeasurableSet {x | ρ x < 0} := (isOpen_lt hρ.continuous continuous_const).measurableSet
  have m2 : MeasurableSet {x | 0 < ρ x} := (isOpen_lt continuous_const hρ.continuous).measurableSet
  have e : rfl_E ρ p q = {x | ρ x < 0}.indicator p + {x | 0 < ρ x}.indicator q := by
    ext x
    simp only [rfl_E, Pi.add_apply, indicator_apply]
    change _ = (if ρ x < 0 then p x else 0) + (if 0 < ρ x then q x else 0)
    by_cases h1 : ρ x < 0
    · simp [h1, h1.le.not_gt]
    · simp [h1]
  have r1 : (𝓛 (ball x0 r)).restrict {x | ρ x < 0} =
      𝓛 (rfl_Q ρ x0 r) := by rw [Measure.restrict_restrict m1, inter_comm]
  have r2 : (𝓛 (ball x0 r)).restrict {x | 0 < ρ x} =
      𝓛 (rfl_P ρ x0 r) := by rw [Measure.restrict_restrict m2, inter_comm]
  have b1 : MemLp ({x | ρ x < 0}.indicator p) 2 (𝓛 (ball x0 r)) := by
    rw [memLp_indicator_iff_restrict m1.nullMeasurableSet, r1]
    exact hp
  have b2 : MemLp ({x | 0 < ρ x}.indicator q) 2 (𝓛 (ball x0 r)) := by
    rw [memLp_indicator_iff_restrict m2.nullMeasurableSet, r2]
    exact hq
  rw [e]
  refine ⟨b1.add b2, (eLpNorm_add_le (by norm_num)).trans ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict m1.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict m2.nullMeasurableSet, r1, r2]

private lemma rfl_mulbd {s : Set (Sp dm)} (hs : MeasurableSet s) {c f : Sp dm → ℝ}
    (hc : ContinuousOn c s) (hb : ∀ x ∈ s, |c x| ≤ K) (hf : MemLp f 2 (𝓛 s)) :
    MemLp (fun x => c x * f x) 2 (𝓛 s) ∧
      eLpNorm (fun x => c x * f x) 2 (𝓛 s) ≤
        ofReal K * eLpNorm f 2 (𝓛 s) := by
  have h1 : eLpNorm (fun x => c x * f x) 2 (𝓛 s) ≤
      ofReal K * eLpNorm f 2 (𝓛 s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hc.aestronglyMeasurable hs).mul hf.aestronglyMeasurable) ?_ 2
    filter_upwards [ae_restrict_mem hs] with x hx
    change |c x * f x| ≤ K * |f x|
    rw [abs_mul]
    gcongr
    exact hb x hx
  exact ⟨h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf), h1⟩

private lemma rfl_det_cont (h : E2Geo ρ x0 r K R S A) :
    ContinuousOn (fun x => |(fderiv ℝ R x).det|) (ball x0 r) := fun x hx => by
  have := (rfl_det_smooth (F := rfl_G R) (rfl_G_smooth (h.smR x hx))).continuousAt.abs
  simp only [rfl_det] at this
  exact this.continuousWithinAt

private lemma rfl_E_int (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) {p q b : Sp dm → ℝ}
    (hp : MemLp p 2 (𝓛 (rfl_Q ρ x0 r)))
    (hq : MemLp q 2 (𝓛 (rfl_P ρ x0 r)))
    (hb : MemLp b 2 (𝓛 (ball x0 r))) :
    ∫ x in ball x0 r, rfl_E ρ p q x * b x =
      (∫ x in rfl_Q ρ x0 r, p x * b x) + ∫ x in rfl_P ρ x0 r, q x * b x := by
  rw [rfl_split hρ h (rfl_im (rfl_E_mem hρ hp hq).1 hb)]
  congr 1
  · exact setIntegral_congr_fun (rfl_Q_meas hρ) fun x hx => by simp only [rfl_E_Q hx]
  · exact setIntegral_congr_fun (rfl_P_meas hρ) fun x hx => by simp only [rfl_E_P hx]

private lemma rfl_lpn {Ω : Set (Sp dm)} (f : HH Ω) :
    eLpNorm f 2 (𝓛 Ω) = ofReal ‖f‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp f).ne]

private lemma rfl_nrm {Ω : Set (Sp dm)} (j : VV Ω) : ‖inc Ω j‖ ≤ ‖j‖ ∧ ∀ l, ‖gr Ω j l‖ ≤ ‖j‖ := by
  have h := vv_nsq j
  constructor
  · nlinarith [norm_nonneg j, norm_nonneg (inc Ω j), sq_nonneg ‖gr Ω j‖]
  · intro l
    have h1 := PiLp.norm_apply_le (gr Ω j) l
    nlinarith [norm_nonneg j, norm_nonneg (gr Ω j), sq_nonneg ‖inc Ω j‖]

/-- Reflected functions with bounds. -/
private lemma rfl_ext_bd (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) (f : HH {x | ρ x < 0})
    {c : Sp dm → ℝ} (hc : ContinuousOn c (ball x0 r))
    (hb : ∀ x ∈ ball x0 r, |c x| ≤ K) :
    MemLp (fun x => c x * f (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ∧
      eLpNorm (fun x => c x * f (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ≤
        ofReal (K * K * ‖f‖) := by
  have hK : 0 ≤ K := zero_le_one.trans h.K_pos
  have h1 := rfl_norm (x0 := x0) (r := r) hρ h (Lp.memLp f)
  have h2 := rfl_mulbd (rfl_P_meas hρ) (hc.mono inter_subset_left) (fun x hx => hb x hx.1) h1.1
  refine ⟨h2.1, h2.2.trans ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK, ← rfl_lpn]
  gcongr
  exact h1.2

private lemma rfl_Q_bd (f : HH {x | ρ x < 0}) :
    MemLp f 2 (𝓛 (rfl_Q ρ x0 r)) ∧
      eLpNorm f 2 (𝓛 (rfl_Q ρ x0 r)) ≤ ofReal ‖f‖ :=
  ⟨(Lp.memLp f).mono_measure rfl_Q_le, (eLpNorm_mono_measure f rfl_Q_le).trans (rfl_lpn f).le⟩

private lemma rfl_A_cont (h : E2Geo ρ x0 r K R S A) (i k : Fin dm) : Continuous (A i k) := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ (zero_le_one.trans h.K_pos), Real.dist_eq, dist_eq_norm]
  exact h.A_lip i k x y

private lemma rfl_D_bd (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A) (j : VV {x | ρ x < 0})
    (i : Fin dm) : MemLp (fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i) 2
      (𝓛 (rfl_P ρ x0 r)) ∧ eLpNorm (fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i) 2
        (𝓛 (rfl_P ρ x0 r)) ≤ ofReal (((dm : ℝ) + 2) * (K * K * ‖j‖)) := by
  have hKK : 0 ≤ K * K := mul_self_nonneg K
  have d2' := fun l => rfl_ext_bd hρ h (gr _ j l) (rfl_G_cont h l i) (fun x hx => h.dR x hx l i)
  have e : (fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i) =
      ∑ l, fun x => rfl_G R x l i * gr _ j l (R x) := by
    ext x
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [e]
  have hle : eLpNorm (∑ l, fun x => rfl_G R x l i * gr _ j l (R x)) 2
      (𝓛 (rfl_P ρ x0 r)) ≤ ofReal (((dm : ℝ) + 2) * (K * K * ‖j‖)) := by
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    have hs : ∀ l ∈ (Finset.univ : Finset (Fin dm)),
        eLpNorm (fun x => rfl_G R x l i * gr _ j l (R x)) 2 (𝓛 (rfl_P ρ x0 r)) ≤
          ofReal (K * K * ‖j‖) := fun l _ =>
      (d2' l).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ((rfl_nrm j).2 l) hKK))
    refine (Finset.sum_le_sum hs).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
      nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact mul_nonneg hKK (norm_nonneg j)
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

private lemma rfl_nE {p q : Sp dm → ℝ} (hρ : ContDiff ℝ 3 ρ) {s t C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : MemLp p 2 (𝓛 (rfl_Q ρ x0 r)) ∧
      eLpNorm p 2 (𝓛 (rfl_Q ρ x0 r)) ≤ ofReal s)
    (hq : MemLp q 2 (𝓛 (rfl_P ρ x0 r)) ∧
      eLpNorm q 2 (𝓛 (rfl_P ρ x0 r)) ≤ ofReal t) (hC : s + t ≤ C) :
    eLpNorm (rfl_E ρ p q) 2 (𝓛 (ball x0 r)) ≤ ofReal C := by
  refine ((rfl_E_mem hρ hp.1 hq.1).2.trans (add_le_add hp.2 hq.2)).trans ?_
  rw [← ENNReal.ofReal_add hs ht]
  exact ENNReal.ofReal_le_ofReal hC

private lemma rfl_main_weak (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A)
    (hd : ∀ v : VV {x | ρ x < 0}, ∀ η > 0, ∃ ζ : Sp dm → ℝ, ContDiff ℝ ∞ ζ ∧
      HasCompactSupport ζ ∧ ∃ w : VV {x | ρ x < 0}, inc _ w = mk {x | ρ x < 0} ζ ∧
        (∀ i, gr _ w i = mk {x | ρ x < 0} (∂ₚ i ζ)) ∧ ‖w - v‖ < η)
    (j : VV {x | ρ x < 0}) (i : Fin dm) :
    IsWeakPartialDerivOn (ball x0 r) i (rfl_E ρ (inc _ j) fun x => inc _ j (R x))
      (rfl_E ρ (gr _ j i) fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i) := by
  intro φ hφ
  obtain ⟨t1, t2, -⟩ := rfl_test_mem h hφ i (ball x0 r)
  obtain ⟨-, -, t3⟩ := rfl_test_mem h hφ i (rfl_P ρ x0 r)
  have hw := rfl_weak hρ h hd hφ i j
  rw [rfl_I] at hw
  rw [rfl_E_int hρ h (rfl_Q_bd _).1 (rfl_norm hρ h (Lp.memLp _)).1 t2,
    rfl_E_int hρ h (rfl_Q_bd _).1 (rfl_D_bd hρ h j i).1 t1]
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun l _ => rfl_im (rfl_norm hρ h (Lp.memLp _)).1 (t3 l)]
  linarith

private lemma rfl_main_eqn (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A)
    {j : VV {x | ρ x < 0}} {a : HH {x | ρ x < 0}}
    (hj : ∀ v, ⟪a, inc _ v⟫ = ⟪gr _ j, gr _ v⟫) {φ : Sp dm → ℝ}
    (hφ : IsTestFunctionOn (ball x0 r) φ)
    (hg : MemLp (fun x => |(fderiv ℝ R x).det| * a (R x)) 2 (𝓛 (rfl_P ρ x0 r))) :
    ∫ x in ball x0 r, ∑ i, ∑ k, A i k x *
      rfl_E ρ (gr _ j i) (fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i) x * ∂ₚ k φ x =
    ∫ x in ball x0 r, rfl_E ρ a (fun x => |(fderiv ℝ R x).det| * a (R x)) x * φ x := by
  have t1 := (test_memLp (Ω := ball x0 r) hφ.1 hφ.2.1).1
  have hq := rfl_eqn hρ h hj hφ
  rw [rfl_E_int hρ h (rfl_Q_bd _).1 hg t1, rfl_split hρ h, ← hq.1, ← hq.2]
  · congr 1
    · refine setIntegral_congr_fun (rfl_Q_meas hρ) fun x hx => ?_
      simp only [rfl_E_Q hx, h.A_in x hx.1 hx.2]
      simp
    · refine setIntegral_congr_fun (rfl_P_meas hρ) fun x hx => ?_
      simp only [rfl_E_P hx]
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
    have b1 : MemLp (fun x => A i k x * ∂ₚ k φ x) 2
        (𝓛 (ball x0 r)) :=
      (((rfl_A_cont h i k).mul (rfl_pd_cont (hφ.1.of_le (by simp)) k)).memLp_of_hasCompactSupport
        (rfl_pd_test hφ k).1.mul_left).restrict _
    refine (rfl_im (rfl_E_mem hρ (rfl_Q_bd (gr _ j i)).1 (rfl_D_bd hρ h j i).1).1 b1).congr
      (.of_forall fun x => ?_)
    ring

private lemma rfl_main (hρ : ContDiff ℝ 3 ρ) (h : E2Geo ρ x0 r K R S A)
    (hd : ∀ v : VV {x | ρ x < 0}, ∀ η > 0, ∃ ζ : Sp dm → ℝ, ContDiff ℝ ∞ ζ ∧
      HasCompactSupport ζ ∧ ∃ w : VV {x | ρ x < 0}, inc _ w = mk {x | ρ x < 0} ζ ∧
        (∀ i, gr _ w i = mk {x | ρ x < 0} (∂ₚ i ζ)) ∧ ‖w - v‖ < η)
    {j : VV {x | ρ x < 0}} {a : HH {x | ρ x < 0}}
    (hj : ∀ v, ⟪a, inc _ v⟫ = ⟪gr _ j, gr _ v⟫) :
    ∃ (u g : Sp dm → ℝ) (Du : Fin dm → Sp dm → ℝ),
      MemLp u 2 (𝓛 (ball x0 r)) ∧
      MemLp g 2 (𝓛 (ball x0 r)) ∧
      (∀ i, MemLp (Du i) 2 (𝓛 (ball x0 r)) ∧
        IsWeakPartialDerivOn (ball x0 r) i u (Du i)) ∧
      u =ᵐ[𝓛 ({x | ρ x < 0} ∩ ball x0 r)] inc _ j ∧
      (∀ i, Du i =ᵐ[𝓛 ({x | ρ x < 0} ∩ ball x0 r)] gr _ j i) ∧
      (∀ φ, IsTestFunctionOn (ball x0 r) φ →
        ∫ x in ball x0 r, ∑ i, ∑ k, A i k x * Du i x * ∂ₚ k φ x =
          ∫ x in ball x0 r, g x * φ x) ∧
      eLpNorm u 2 (𝓛 (ball x0 r)) ≤
        ofReal ((1 + ((dm : ℝ) + 2) * (K * K)) * (‖j‖ + ‖a‖)) ∧
      eLpNorm g 2 (𝓛 (ball x0 r)) ≤
        ofReal ((1 + ((dm : ℝ) + 2) * (K * K)) * (‖j‖ + ‖a‖)) ∧
      ∀ i, eLpNorm (Du i) 2 (𝓛 (ball x0 r)) ≤
        ofReal ((1 + ((dm : ℝ) + 2) * (K * K)) * (‖j‖ + ‖a‖)) := by
  have hK1 := h.K_pos
  have hK : 0 ≤ K := zero_le_one.trans hK1
  obtain ⟨n1, n2⟩ := rfl_nrm j
  have nj := norm_nonneg j
  have na := norm_nonneg a
  have hKK : 0 ≤ K * K := by positivity
  have k1 : 0 ≤ dm * (K * K * ‖j‖) := by positivity
  have k2 : 0 ≤ dm * (K * K * ‖a‖) := by positivity
  have u1 := rfl_Q_bd (x0 := x0) (r := r) (inc _ j)
  have u2 := rfl_ext_bd hρ h (inc _ j) (c := fun _ => 1) continuousOn_const
    (fun _ _ => by rwa [abs_one])
  simp only [one_mul] at u2
  have g1 := rfl_Q_bd (x0 := x0) (r := r) a
  have g2 := rfl_ext_bd hρ h a (rfl_det_cont h) (fun x hx => by rw [abs_abs]; exact h.det_ub x hx)
  have d1 := fun i => rfl_Q_bd (x0 := x0) (r := r) (gr _ j i)
  have d2 := rfl_D_bd hρ h j
  have U := rfl_E_mem hρ u1.1 u2.1
  have G := rfl_E_mem hρ g1.1 g2.1
  have DU := fun i => rfl_E_mem hρ (d1 i).1 (d2 i).1
  have hae : ∀ p q : Sp dm → ℝ,
      rfl_E ρ p q =ᵐ[𝓛 ({x | ρ x < 0} ∩ ball x0 r)] p := by
    intro p q
    rw [inter_comm]
    filter_upwards [ae_restrict_mem (rfl_Q_meas hρ)] with x hx
    exact rfl_E_Q hx
  refine ⟨rfl_E ρ (inc _ j) fun x => inc _ j (R x),
    rfl_E ρ a fun x => |(fderiv ℝ R x).det| * a (R x),
    fun i => rfl_E ρ (gr _ j i) fun x => ∑ l, gr _ j l (R x) * rfl_G R x l i,
    U.1, G.1, fun i => ⟨(DU i).1, rfl_main_weak hρ h hd j i⟩, hae _ _, fun i => hae _ _,
    fun φ hφ => rfl_main_eqn hρ h hj hφ g2.1, ?_, ?_, fun i => ?_⟩
  · refine rfl_nE hρ (norm_nonneg _) (by positivity) u1 u2 ?_
    nlinarith [mul_le_mul_of_nonneg_left n1 hKK, mul_nonneg hKK nj, mul_nonneg hKK na]
  · refine rfl_nE hρ (norm_nonneg _) (by positivity) g1 g2 ?_
    nlinarith [mul_nonneg hKK nj, mul_nonneg hKK na]
  · refine rfl_nE hρ (norm_nonneg _) (by positivity) (d1 i) (d2 i) ?_
    nlinarith [n2 i, mul_nonneg hKK nj, mul_nonneg hKK na]

end Assemble

/-- Local even extension across the boundary by the map `x ↦ x - 2 ρ ∇ρ / |∇ρ|²`. -/
private theorem refl_local {Ω : Set (Sp dm)} (hΩ : Dm Ω) {x0 : Sp dm}
    (hx0 : x0 ∈ frontier Ω) :
    ∃ r > 0, ∃ θ > 0, ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∃ A : Fin dm → Fin dm → Sp dm → ℝ,
      (∀ i j x, |A i j x| ≤ Λ) ∧ (∀ i j x y, |A i j x - A i j y| ≤ Λ * ‖x - y‖) ∧
      (∀ x (ξ : Fin dm → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j) ∧
      ∀ (j : VV Ω) (a : HH Ω), (∀ v, ⟪a, inc Ω v⟫ = ⟪gr Ω j, gr Ω v⟫) →
        ∃ (u g : Sp dm → ℝ) (Du : Fin dm → Sp dm → ℝ),
          MemLp u 2 (𝓛 (ball x0 r)) ∧
          MemLp g 2 (𝓛 (ball x0 r)) ∧
          (∀ i, MemLp (Du i) 2 (𝓛 (ball x0 r)) ∧
            IsWeakPartialDerivOn (ball x0 r) i u (Du i)) ∧
          u =ᵐ[𝓛 (Ω ∩ ball x0 r)] inc Ω j ∧
          (∀ i, Du i =ᵐ[𝓛 (Ω ∩ ball x0 r)] gr Ω j i) ∧
          (∀ φ, IsTestFunctionOn (ball x0 r) φ →
            ∫ x in ball x0 r, ∑ i, ∑ k, A i k x * Du i x * ∂ₚ k φ x =
              ∫ x in ball x0 r, g x * φ x) ∧
          eLpNorm u 2 (𝓛 (ball x0 r)) ≤ ofReal (C * (‖j‖ + ‖a‖)) ∧
          eLpNorm g 2 (𝓛 (ball x0 r)) ≤ ofReal (C * (‖j‖ + ‖a‖)) ∧
          ∀ i, eLpNorm (Du i) 2 (𝓛 (ball x0 r)) ≤
            ofReal (C * (‖j‖ + ‖a‖)) := by
  have hd := fun v η hη => density hΩ v (η := η) hη
  obtain ⟨ρ, hρ, rfl, hz⟩ := def_fun hΩ
  have h0 : ρ x0 = 0 := frontier_lt_subset_eq hρ.continuous continuous_const hx0
  obtain ⟨r, K, R, S, A, h⟩ := rfl_geo hρ h0 (hz x0 h0)
  have hK : 0 ≤ K := zero_le_one.trans h.K_pos
  refine ⟨r, h.r_pos, 1 / 2, by norm_num, K, 1 + ((dm : ℝ) + 2) * (K * K), hK, by positivity, A,
    h.A_bd, h.A_lip, h.A_ell, fun j a hj => rfl_main hρ h (fun v η hη => ?_) hj⟩
  obtain ⟨ζ, w, ⟨h1, h2, h3, h4⟩, h5⟩ := hd v η hη
  exact ⟨ζ, h1, h2, w, h3, h4, h5⟩

end

/-! ### Second derivatives up to the boundary -/

section

variable {dm : ℕ} {Ω : Set (Sp dm)}

open scoped Convolution
open MathlibExt.Analysis.PDE.WeakMollification

local notation:67 u " ⊛ " K:68 => u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K

/-- Coordinate vectors. -/
private noncomputable abbrev h2a_e (k : Fin dm) : Sp dm := 𝐞 k

/-- The `L²(ℝᵈ)` norm. -/
private noncomputable abbrev h2a_N (f : Sp dm → ℝ) : ℝ := lpNorm f 2 volume

private lemma h2a_in {μ : Measure (Sp dm)} {f g : Sp dm → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

private lemma h2a_cs {f g : Sp dm → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ h2a_N f * h2a_N g := by
  rw [← h2a_in hf hg]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Lp.norm_toLp, Lp.norm_toLp]; rfl)

private lemma h2a_ca {f g : Sp dm → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, |f x| * |g x| ≤ h2a_N f * h2a_N g := by
  refine ((le_abs_self _).trans (h2a_cs hf.abs hg.abs)).trans_eq ?_
  rw [h2a_N, h2a_N, lpNorm_abs hf.aestronglyMeasurable, lpNorm_abs hg.aestronglyMeasurable]

/-- The norm by duality with test functions. -/
private lemma h2a_dual {f : Sp dm → ℝ} (hf : MemLp f 2 volume) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ φ, IsTestFunctionOn univ φ → |∫ x, f x * φ x| ≤ c * h2a_N φ) : h2a_N f ≤ c := by
  have key : ⟪hf.toLp f, hf.toLp f⟫ ≤ c * ‖hf.toLp f‖ := by
    refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (Sp dm)))
      (F := ℝ) (p := 2) (by simp)).induction (P := fun g => ⟪hf.toLp f, g⟫ ≤ c * ‖g‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) _
    rintro g ⟨φ, h1, h2, h3⟩
    have hφ : MemLp φ 2 volume := h3.continuous.memLp_of_hasCompactSupport h2
    have e : g = hφ.toLp φ := Lp.ext (h1.trans hφ.coeFn_toLp.symm)
    rw [e, h2a_in hf hφ, Lp.norm_toLp]
    exact (le_abs_self _).trans (h φ ⟨h3, h2, subset_univ _⟩)
  rw [real_inner_self_eq_norm_sq, Lp.norm_toLp] at key
  change h2a_N f ^ 2 ≤ c * h2a_N f at key
  by_contra! h1
  nlinarith

private lemma h2a_pt {φ : Sp dm → ℝ} (h : IsTestFunctionOn Ω φ) (i : Fin dm) :
    IsTestFunctionOn Ω (∂ₚ i φ) := by
  refine ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const, h.2.1.fderiv_apply ℝ _,
    (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans h.2.2⟩
  by_contra h1
  exact hx (by simp [partialDeriv, fderiv_of_notMem_tsupport (𝕜 := ℝ) h1])

private lemma h2a_tm {φ : Sp dm → ℝ} (h : IsTestFunctionOn Ω φ) : MemLp φ 2 volume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

/-- The increment `f(· + y) - f`. -/
private def h2a_d (y : Sp dm) (f : Sp dm → ℝ) (x : Sp dm) : ℝ := f (x + y) - f x

private lemma h2a_sh {f : Sp dm → ℝ} (hf : MemLp f 2 volume) (y : Sp dm) :
    MemLp (fun x => f (x + y)) 2 volume ∧ h2a_N (fun x => f (x + y)) = h2a_N f :=
  ⟨hf.comp_measurePreserving (measurePreserving_add_right volume y),
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (measurePreserving_add_right volume y))⟩

private lemma h2a_dm {f : Sp dm → ℝ} (hf : MemLp f 2 volume) (y : Sp dm) :
    MemLp (h2a_d y f) 2 volume := (h2a_sh hf y).1.sub hf

private lemma h2a_adj {f g : Sp dm → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (y : Sp dm) : ∫ x, f x * h2a_d (-y) g x = ∫ x, h2a_d y f x * g x := by
  have h := integral_add_right_eq_self (μ := volume) (fun x => f x * g (x + -y)) y
  simp only [add_neg_cancel_right] at h
  simp only [h2a_d, mul_sub, sub_mul]
  rw [integral_sub (rfl_im hf (h2a_sh hg _).1) (rfl_im hf hg),
    integral_sub (rfl_im (h2a_sh hf y).1 hg) (rfl_im hf hg), h]

/-- `p` is the weak derivative of `u`, both in `L²(ℝᵈ)`. -/
private def h2a_W (j : Fin dm) (u p : Sp dm → ℝ) : Prop := MemLp u 2 volume ∧
  MemLp p 2 volume ∧ ∀ φ, IsTestFunctionOn univ φ → ∫ x, u x * ∂ₚ j φ x = -∫ x, p x * φ x

private lemma h2a_Wd {j : Fin dm} {u p : Sp dm → ℝ} (h : h2a_W j u p) (y : Sp dm) :
    h2a_W j (h2a_d y u) (h2a_d y p) := by
  refine ⟨h2a_dm h.1 y, h2a_dm h.2.1 y, fun φ hφ => ?_⟩
  have h1 : IsTestFunctionOn univ (h2a_d (-y) φ) :=
    ⟨(hφ.1.comp (contDiff_id.add contDiff_const)).sub hφ.1,
      (hφ.2.1.comp_homeomorph (Homeomorph.addRight (-y))).sub hφ.2.1, subset_univ _⟩
  have h2 : ∂ₚ j (h2a_d (-y) φ) = h2a_d (-y) (∂ₚ j φ) := by
    funext x
    have h3 : Differentiable ℝ fun x => φ (x + -y) :=
      (hφ.1.comp (contDiff_id.add contDiff_const)).differentiable (by simp)
    change fderiv ℝ (fun x => φ (x + -y) - φ x) x _ = _
    rw [fderiv_fun_sub (h3 x) (hφ.1.differentiable (by simp) x), fderiv_comp_add_right]
    rfl
  rw [← h2a_adj h.1 (h2a_tm (h2a_pt hφ j)), ← h2a_adj h.2.1 (h2a_tm hφ), ← h2, h.2.2 _ h1]

private lemma h2a_refl {K : Sp dm → ℝ} (h1 : ContDiff ℝ ∞ K) (j : Fin dm) (x y : Sp dm) :
    ∂ₚ j (fun z => K (x - z)) y = -∂ₚ j K (x - y) := by
  have h : HasFDerivAt (fun z => K (x - z)) _ y :=
    ((h1.differentiable (by simp) (x - y)).hasFDerivAt).comp y ((hasFDerivAt_id y).const_sub x)
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv]

/-- Derivative of the convolution with a test function. -/
private lemma h2a_conv {u K : Sp dm → ℝ} (hu : MemLp u 2 volume) (h1 : ContDiff ℝ ∞ K)
    (h2 : HasCompactSupport K) (j : Fin dm) (x : Sp dm) :
    ContDiff ℝ ∞ (u ⊛ K) ∧
    ∂ₚ j (u ⊛ K) x =
      ∫ y, u y * ∂ₚ j K (x - y) := by
  have hl : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  refine ⟨h2.contDiff_convolution_right _ hl h1, ?_⟩
  rw [partialDeriv, (h2.hasFDerivAt_convolution_right _ hl (h1.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hl (h2.fderiv ℝ) (h1.continuous_fderiv (by simp))]
  rfl

/-- Derivative of a translation tested with a smooth function. -/
private lemma h2a_tr {u φ : Sp dm → ℝ} (hu : MemLp u 2 volume) (hφ : IsTestFunctionOn univ φ)
    (k : Fin dm) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, u (y + s • h2a_e k) * φ y)
      (-∫ y, u (y + s • h2a_e k) * ∂ₚ k φ y) s := by
  set e : (Sp dm) := h2a_e k
  have h1 : ContDiff ℝ ∞ fun z => φ (0 - z) := hφ.1.comp (contDiff_const.sub contDiff_id)
  have h4 : ∀ (t : ℝ) (ψ : Sp dm → ℝ), ∫ y, u (y + t • e) * ψ y =
      ∫ y, u y * ψ (0 - (t • e - y)) := fun t ψ => by
    rw [← integral_add_right_eq_self (fun y => u y * ψ (0 - (t • e - y))) (t • e)]
    simp
  obtain ⟨c1, c2⟩ := h2a_conv hu h1 (hφ.2.1.comp_homeomorph (Homeomorph.subLeft 0)) k (s • e)
  have h3 := ((c1.differentiable (by simp) (s • e)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).smul_const e)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => h4 t φ)
  rw [one_smul, h4, ← integral_neg]
  refine c2.trans (integral_congr_ae (.of_forall fun y => ?_))
  simp only [h2a_refl hφ.1, mul_neg]

/-- Translations of a function with a weak derivative in `L²`. -/
private lemma h2a_F1 {k : Fin dm} {u p : Sp dm → ℝ} (h : h2a_W k u p) (a : ℝ) :
    h2a_N (h2a_d (a • h2a_e k) u) ≤ |a| * h2a_N p := by
  refine h2a_dual (h2a_dm h.1 _) (mul_nonneg (abs_nonneg _) lpNorm_nonneg) fun φ hφ => ?_
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := (0 : ℝ))
    (y := a) (C := h2a_N p * h2a_N φ) (fun s _ => (h2a_tr h.1 hφ k s).hasDerivWithinAt)
    (fun s _ => ?_) convex_univ (mem_univ _) (mem_univ _)
  · simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at h3
    rw [← integral_sub (rfl_im (h2a_sh h.1 _).1 (h2a_tm hφ)) (rfl_im h.1 (h2a_tm hφ))] at h3
    simp only [h2a_d, sub_mul]
    exact h3.trans_eq (by ring)
  · have h4 := (h2a_Wd h (s • h2a_e k)).2.2 φ hφ
    simp only [h2a_d, sub_mul] at h4
    rw [integral_sub (rfl_im (h2a_sh h.1 _).1 (h2a_tm (h2a_pt hφ k)))
      (rfl_im h.1 (h2a_tm (h2a_pt hφ k))), integral_sub (rfl_im (h2a_sh h.2.1 _).1 (h2a_tm hφ))
      (rfl_im h.2.1 (h2a_tm hφ)), h.2.2 φ hφ] at h4
    refine (congrArg norm (by linarith : _ = ∫ y, p (y + s • h2a_e k) * φ y)
      ).trans_le ((h2a_cs (h2a_sh h.2.1 _).1 (h2a_tm hφ)).trans_eq (by rw [(h2a_sh h.2.1 _).2]))

/-- A function with Lipschitz translations has a weak derivative. -/
private lemma h2a_F2 {k : Fin dm} {u : Sp dm → ℝ} (hu : MemLp u 2 volume) {C : ℝ}
    (h : ∀ a : ℝ, h2a_N (h2a_d (a • h2a_e k) u) ≤ C * |a|) :
    ∃ p : Sp dm → ℝ, h2a_W k u p ∧ h2a_N p ≤ C := by
  have hC : 0 ≤ C := by simpa using lpNorm_nonneg.trans (h 1)
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have hU := fun n => h2a_dm hu (t n • h2a_e k)
  have hC1 : 0 < C + 1 := by positivity
  obtain ⟨s, hs, z, -, hz⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
    (fun n => (C + 1)⁻¹ • (t n)⁻¹ • (hU n).toLp _) (fun n => by
      rw [norm_smul, norm_smul, Lp.norm_toLp, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (inv_nonneg.2 (ht n).le), inv_mul_le_iff₀ hC1, inv_mul_le_iff₀ (ht n)]
      refine (h (t n)).trans ?_
      rw [abs_of_pos (ht n)]
      nlinarith [ht n])
  have hD := Lp.memLp ((C + 1) • z)
  have key : ∀ φ, IsTestFunctionOn univ φ → Tendsto (fun n => (t (s n))⁻¹ *
      ∫ x, h2a_d (t (s n) • h2a_e k) u x * φ x) atTop
        (𝓝 (∫ x, ((C + 1) • z : Lp ℝ 2 volume) x * φ x)) := fun φ hφ => by
    have h3 := (hz ((h2a_tm hφ).toLp φ)).const_mul (C + 1)
    rw [← real_inner_smul_left, ← Lp.toLp_coeFn ((C + 1) • z) hD, h2a_in hD (h2a_tm hφ)] at h3
    refine h3.congr fun n => ?_
    rw [← real_inner_smul_left, smul_inv_smul₀ hC1.ne', real_inner_smul_left, h2a_in]
  refine ⟨_, ⟨hu, hD, fun φ hφ => ?_⟩, h2a_dual hD hC fun φ hφ => ?_⟩
  · have h4 := ((h2a_tr hu hφ k 0).tendsto_slope_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => (ht n).ne'⟩)).comp hs.tendsto_atTop
    rw [tendsto_nhds_unique (key φ hφ) (h4.congr fun n => ?_)]
    · simp
    · simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, h2a_d, sub_mul]
      rw [integral_sub (rfl_im (h2a_sh hu _).1 (h2a_tm hφ)) (rfl_im hu (h2a_tm hφ))]
  · refine le_of_tendsto (key φ hφ).abs (.of_forall fun n => ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 (ht _)), inv_mul_le_iff₀ (ht _)]
    refine (h2a_cs (hU _) (h2a_tm hφ)).trans ((mul_le_mul_of_nonneg_right (h _)
      lpNorm_nonneg).trans_eq ?_)
    rw [abs_of_pos (ht _)]
    ring

private lemma h2a_lim {b G : ℕ → Sp dm → ℝ} {f g : Sp dm → ℝ} {B l : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hb : ∀ n, Continuous (b n))
    (hB : ∀ n x, |b n x| ≤ B) (hl : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 l))
    (hG : Tendsto (fun n => eLpNorm (G n - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * (b n x * G n x)) atTop (𝓝 (l * ∫ x, f x * g x)) := by
  have hi := rfl_im hf hg
  have bd : ∀ n {q : Sp dm → ℝ} x, ‖f x * (b n x * q x)‖ ≤ B * (|f x| * |q x|) := fun n q x => by
    rw [mul_left_comm, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB n x) (by positivity)
  have me : ∀ n {q : Sp dm → ℝ}, MemLp q 2 volume →
      AEStronglyMeasurable (fun x => f x * (b n x * q x)) volume := fun n q hq =>
    hf.aestronglyMeasurable.mul ((hb n).aestronglyMeasurable.mul hq.aestronglyMeasurable)
  have h1 : Tendsto (fun n => ∫ x, f x * (b n x * g x)) atTop (𝓝 (∫ x, l * (f x * g x))) :=
    tendsto_integral_of_dominated_convergence (fun x => B * (|f x| * |g x|)) (fun n => me n hg)
      ((rfl_im hf.abs hg.abs).const_mul B) (fun n => .of_forall (bd n))
      (.of_forall fun x => by simpa only [mul_left_comm (f x)] using (hl x).mul_const _)
  have h2 : Tendsto (fun n => B * (h2a_N f * h2a_N (G n - g))) atTop (𝓝 0) := by
    simpa [lpNorm] using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hG).const_mul
      (h2a_N f)).const_mul B
  rw [integral_const_mul] at h1
  refine (add_zero (l * _) ▸ h1.add (squeeze_zero_norm'
    (f := fun n => ∫ x, f x * (b n x * (G n - g) x)) ?_ h2)).congr' ?_
  · filter_upwards [hG.eventually_lt_const ENNReal.zero_lt_top] with n hn
    refine (norm_integral_le_of_norm_le ((rfl_im hf.abs (MemLp.abs hn)).const_mul B)
      (.of_forall (bd n))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h2a_ca hf hn) ((abs_nonneg _).trans (hB 0 0))
  · filter_upwards [hG.eventually_lt_const ENNReal.zero_lt_top] with n hn
    rw [← integral_add (((rfl_im hf.abs hg.abs).const_mul B).mono' (me n hg) (.of_forall (bd n)))
      (((rfl_im hf.abs (MemLp.abs hn)).const_mul B).mono' (me n hn) (.of_forall (bd n)))]
    exact integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply]; ring)

/-- A weak equation may be tested with functions with weak derivatives in `L²`. -/
private lemma h2a_ext {f w : Sp dm → ℝ} {F w' : Fin dm → Sp dm → ℝ} (hf : MemLp f 2 volume)
    (hF : ∀ j, MemLp (F j) 2 volume) (h : ∀ φ, IsTestFunctionOn univ φ →
      ∫ x, f x * φ x = ∑ j, ∫ x, F j x * ∂ₚ j φ x) (hw : MemLp w 2 volume)
    (hw' : ∀ j, h2a_W j w (w' j)) : ∫ x, f x * w x = ∑ j, ∫ x, F j x * w' j x := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := unit_mass_in_ball (0 : Sp dm) one_pos
  let K : ℕ → Sp dm → ℝ := fun n => inward_kernel ψ ((n : ℝ) + 2)⁻¹
  have hK := fun n => inward_kernel_properties h1 h2 h3 h4 (scale_sequence.1 n).1
  have lim := fun (g : Sp dm → ℝ) (hg : MemLp g 2 volume) =>
    (smooth_tendsto (by norm_num) (by norm_num) hg h1 h2 h3 h4 h5).comp scale_sequence.2
  let χ : ContDiffBump (0 : Sp dm) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : IsTestFunctionOn univ (χ : Sp dm → ℝ) :=
    ⟨χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : ∀ {q : Sp dm → ℝ}, Continuous q → ∀ x,
      Tendsto (fun n => q (c n • x)) atTop (𝓝 (q 0)) := fun hq x =>
    (hq.tendsto 0).comp (by simpa using hcl.smul_const x)
  let X : ℕ → Sp dm → ℝ := fun n x => χ (c n • x)
  have hX : ∀ n, ContDiff ℝ ∞ (X n) := fun n => hχ.1.comp (contDiff_const_smul _)
  have hXd : ∀ n j x, ∂ₚ j (X n) x = c n * ∂ₚ j χ (c n • x) := by
    intro n j x
    have h6 := ((hχ.1.differentiable (by simp) (c n • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul (c n))
    have h7 : HasFDerivAt (X n) _ x := h6
    rw [partialDeriv, h7.fderiv]
    exact (map_smul (fderiv ℝ χ (c n • x)) (c n) _).trans (smul_eq_mul _ _)
  have hC := fun n j x => h2a_conv hw (hK n).1 (hK n).2.1 j x
  have hCd : ∀ n j x, ∂ₚ j (w ⊛ K n) x =
      (w' j ⊛ K n) x := fun n j x => by
    have h6 := (hw' j).2.2 (fun y => K n (x - y)) ⟨(hK n).1.comp (contDiff_const.sub contDiff_id),
      (hK n).2.1.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
    simp only [h2a_refl (K := K n) (hK n).1, mul_neg, integral_neg, neg_inj] at h6
    exact (hC n j x).2.trans h6
  have hφ : ∀ n, IsTestFunctionOn univ fun x => X n x * (w ⊛ K n) x :=
    fun n => ⟨(hX n).mul ((hK n).2.1.contDiff_convolution_right _
      (hw.locallyIntegrable (by norm_num)) (hK n).1),
      (hχ.2.1.comp_smul (hc0 n).ne').mul_right, subset_univ _⟩
  have hX1 : ∀ x, Tendsto (fun n => X n x) atTop (𝓝 1) := fun x => by
    have := hs hχ.1.continuous x
    rwa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at this
  have hXb : ∀ n x, |X n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have l1 := h2a_lim hf hw (fun n => (hX n).continuous) hXb hX1 (lim w hw)
  have l2 : ∀ j, Tendsto (fun n => ∫ x, F j x * ∂ₚ j
      (fun x => X n x * (w ⊛ K n) x) x) atTop
      (𝓝 (∫ x, F j x * w' j x)) := fun j => by
    have h7 := h2a_pt hχ j
    obtain ⟨B, hB⟩ := h7.2.1.exists_bound_of_continuous h7.1.continuous
    have h8 := h2a_lim (hF j) (hw' j).2.1 (fun n => (hX n).continuous) hXb hX1 (lim _ (hw' j).2.1)
    have h9 := h2a_lim (B := B) (l := 0) (hF j) hw
      (b := fun n x => c n * ∂ₚ j χ (c n • x)) (fun n => continuous_const.mul
        (h7.1.continuous.comp (continuous_const_smul _))) (fun n x => ?_) (fun x => ?_) (lim w hw)
    · have h10 := h8.add h9
      rw [one_mul, zero_mul, add_zero] at h10
      refine h10.congr fun n => ?_
      have m : ∀ {b q : Sp dm → ℝ}, Continuous b → HasCompactSupport b → MemLp q 2 volume →
          Integrable fun x => F j x * (b (c n • x) * (q ⊛ K n) x) :=
        fun hb hb' hq => rfl_im (hF j) (((hb.comp (continuous_const_smul _)).mul
          ((hK n).2.1.contDiff_convolution_right _ (hq.locallyIntegrable (by norm_num))
            (hK n).1).continuous).memLp_of_hasCompactSupport
              (hb'.comp_smul (hc0 n).ne').mul_right)
      refine (integral_add (m hχ.1.continuous hχ.2.1 (hw' j).2.1) (m (b := fun y => c n *
        ∂ₚ j χ y) (h7.1.continuous.const_mul _) h7.2.1.mul_left hw)).symm.trans ?_
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [cal_pd ((hX n).of_le (by simp)) ((hC n j x).1.of_le (by simp)), hCd, hXd]
      ring
    · rw [abs_mul, abs_of_pos (hc0 n)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 n)).trans (hB _)
    · simpa using hcl.mul (hs h7.1.continuous x)
  rw [one_mul] at l1
  exact tendsto_nhds_unique l1 ((tendsto_finsetSum _ fun j _ => l2 j).congr fun n =>
    (h _ (hφ n)).symm)

private lemma h2a_alg {θ n M S Z : ℝ} (hθ : 0 < θ) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (h1 : S ^ 2 ≤ n * Z) (h2 : θ * Z ≤ M * S) : S ≤ n * M / θ := by
  rw [le_div_iff₀ hθ]
  by_contra! h
  have h3 : 0 < S := pos_of_mul_pos_left ((mul_nonneg hn hM).trans_lt h) hθ.le
  nlinarith [mul_le_mul_of_nonneg_left h2 hn, mul_lt_mul_of_pos_right h h3]

private lemma h2a_pw {Λ s a b P R q q' : ℝ} (ha : |a| ≤ Λ) (hb : |a - b| ≤ Λ * s) :
    a * P * R ≤ (a * q' - b * q) * R + Λ * ((s * |q| + |P - (q' - q)|) * |R|) := by
  have h1 := (le_abs_self _).trans_eq (abs_mul (a * (P - (q' - q)) - (a - b) * q) R)
  have h2 : |a * (P - (q' - q)) - (a - b) * q| ≤ Λ * |P - (q' - q)| + Λ * s * |q| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg R)]

/-- Increments of the gradient `p` of a solution, `q` being the part of `p` in the equation. -/
private lemma h2a_dir {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 ≤ Λ) {A : Fin dm → Fin dm → Sp dm → ℝ}
    (hA1 : ∀ i j x, |A i j x| ≤ Λ) (hA2 : ∀ i j x y, |A i j x - A i j y| ≤ Λ * ‖x - y‖)
    (hA3 : ∀ x (ξ : Fin dm → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    {v g : Sp dm → ℝ} {p q : Fin dm → Sp dm → ℝ} (hg : MemLp g 2 volume)
    (hp : ∀ i, h2a_W i v (p i)) (hq : ∀ i, MemLp (q i) 2 volume)
    (h : ∀ φ, IsTestFunctionOn univ φ →
      ∫ x, ∑ i, ∑ j, A i j x * q i x * ∂ₚ j φ x = ∫ x, g x * φ x)
    {W : ℝ} (hW : 0 ≤ W) (k : Fin dm) (hw : ∀ i a, h2a_N (fun x =>
      h2a_d (a • h2a_e k) (p i) x -
        h2a_d (a • h2a_e k) (q i) x) ≤ |a| * W) (a : ℝ) (i : Fin dm) :
    h2a_N (h2a_d (a • h2a_e k) (p i)) ≤
      ((dm : ℝ) + 1) * (1 + Λ) / θ * (h2a_N g + ∑ i, (h2a_N (q i) + W)) * |a| := by
  replace hw := fun i => hw i a
  set y : (Sp dm) := a • h2a_e k with hy
  have hy' : ‖y‖ = |a| := by simp [hy, norm_smul]
  let F : Fin dm → Sp dm → ℝ := fun j x => ∑ i, A i j x * q i x
  let Q : Fin dm → ℝ := fun i => h2a_N (h2a_d y (p i))
  have hQ : ∀ i, 0 ≤ Q i := fun i => lpNorm_nonneg
  have hF : ∀ j, MemLp (F j) 2 volume := fun j => memLp_finsetSum _ fun i _ =>
    (hq i).of_le_mul (c := Λ) (((LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x z => by
      rw [Real.dist_eq, dist_eq_norm]; exact hA2 i j x z).continuous).aestronglyMeasurable.mul
        (hq i).aestronglyMeasurable) (.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA1 i j x) (norm_nonneg _))
  have m1 := fun i => h2a_dm (hp i).2.1 y
  have m2 := fun i => (m1 i).sub (h2a_dm (hq i) y)
  have hz := fun j => h2a_Wd (h2a_Wd (hp j) y) (-y)
  have h1 := h2a_ext hg hF (fun φ hφ => by
    rw [← h φ hφ, ← integral_finsetSum _ fun j _ => rfl_im (hF j) (h2a_tm (h2a_pt hφ j))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, Finset.sum_mul]
    exact Finset.sum_comm) (hz k).1 hz
  simp only [h2a_adj (hF _) (m1 _)] at h1
  have h2 : ∫ x, g x * h2a_d (-y) (h2a_d y v) x ≤ h2a_N g * (|a| * Q k) := by
    have h3 := h2a_F1 (h2a_Wd (hp k) y) (-a)
    rw [neg_smul, abs_neg] at h3
    exact ((le_abs_self _).trans (h2a_cs hg (hz k).1)).trans
      (mul_le_mul_of_nonneg_left h3 lpNorm_nonneg)
  have i1 : ∀ j ∈ Finset.univ, Integrable fun x => h2a_d y (F j) x * h2a_d y (p j) x :=
    fun j _ => rfl_im (h2a_dm (hF j) y) (m1 j)
  have i4 : ∀ i ∈ Finset.univ, Integrable fun x => h2a_d y (p i) x * h2a_d y (p i) x :=
    fun i _ => rfl_im (m1 i) (m1 i)
  have i2 : ∀ i j, Integrable fun x => (|a| * |q i x| +
      |h2a_d y (p i) x - h2a_d y (q i) x|) * |h2a_d y (p j) x| := fun i j =>
    rfl_im (((hq i).abs.const_mul _).add (m2 i).abs) (m1 j).abs
  have i3 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => i2 i j
  have h4 := integral_mono (((integrable_finsetSum _ i4).const_mul θ))
    ((integrable_finsetSum _ i1).add (i3.const_mul Λ)) (fun x => ?_)
  · have hs : ∀ i, ∫ x, h2a_d y (p i) x * h2a_d y (p i) x = Q i ^ 2 := fun i => by
      rw [← h2a_in (m1 i) (m1 i), real_inner_self_eq_norm_sq, Lp.norm_toLp]
      rfl
    rw [integral_const_mul, integral_finsetSum _ i4, integral_add' (integrable_finsetSum _ i1)
      (i3.const_mul _), integral_finsetSum _ i1, ← h1, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j] at h4
    simp only [hs, integral_finsetSum _ fun j _ => i2 _ j] at h4
    have h5 : ∑ i, ∑ j, ∫ x, (|a| * |q i x| + |h2a_d y (p i) x - h2a_d y (q i) x|) *
        |h2a_d y (p j) x| ≤ |a| * (∑ i, (h2a_N (q i) + W)) * ∑ j, Q j := by
      rw [mul_assoc, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [add_mul, mul_assoc]
      refine ((integral_add ((rfl_im (hq i).abs (m1 j).abs).const_mul _) (rfl_im (m2 i).abs
        (m1 j).abs)).trans (congrArg (· + _) (integral_const_mul _ _))).trans_le ((add_le_add
          (mul_le_mul_of_nonneg_left (h2a_ca (hq i) (m1 j)) (abs_nonneg a)) ((h2a_ca (m2 i)
            (m1 j)).trans (mul_le_mul_of_nonneg_right (hw i) (hQ j)))).trans_eq (by ring))
    have hS : ∀ i, Q i ≤ ∑ j, Q j := fun i =>
      Finset.single_le_sum (fun j _ => hQ j) (Finset.mem_univ i)
    have hR : 0 ≤ ∑ i, (h2a_N (q i) + W) :=
      Finset.sum_nonneg fun i _ => add_nonneg lpNorm_nonneg hW
    have hG : 0 ≤ h2a_N g := lpNorm_nonneg
    have hZ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Q i)
    have h6 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Q)
    rw [Finset.card_univ, Fintype.card_fin] at h6
    have hS0 := (hQ i).trans (hS i)
    refine (hS i).trans ((h2a_alg hθ (n := dm + 1) (Z := ∑ i, Q i ^ 2) (M := (1 + Λ) * (h2a_N g +
      ∑ i, (h2a_N (q i) + W)) * |a|) (by positivity) (by positivity) (by linarith) ?_
      ).trans_eq (by ring))
    refine h4.trans ((add_le_add (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hS k) (abs_nonneg a)) hG)) (mul_le_mul_of_nonneg_left h5 hΛ)).trans ?_)
    have h7 : 0 ≤ Λ * h2a_N g * |a| * ∑ j, Q j := by positivity
    have h8 : 0 ≤ (∑ i, (h2a_N (q i) + W)) * |a| * ∑ j, Q j := by positivity
    linarith
  · have e : ∑ j, h2a_d y (F j) x * h2a_d y (p j) x = ∑ i, ∑ j,
        (A i j (x + y) * q i (x + y) - A i j x * q i x) * h2a_d y (p j) x := by
      rw [Finset.sum_comm]
      simp only [F, h2a_d, ← Finset.sum_sub_distrib, Finset.sum_mul]
    have h3 := hA3 (x + y) fun i => h2a_d y (p i) x
    simp only [sq] at h3
    refine h3.trans ?_
    simp only [Pi.add_apply, e, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      h2a_pw (hA1 i j _) (by simpa [hy'] using hA2 i j (x + y) x)

private lemma h2a_bm {μ : Measure (Sp dm)} {b f : Sp dm → ℝ} (hb : Continuous b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) (hf : MemLp f 2 μ) : MemLp (fun x => b x * f x) 2 μ := by
  refine hf.of_le_mul (c := M) (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private lemma h2a_bt {μ : Measure (Sp dm)} {ζ f : Sp dm → ℝ} (h : IsTestFunctionOn Ω ζ)
    (hf : MemLp f 2 μ) : MemLp (fun x => ζ x * f x) 2 μ := by
  obtain ⟨M, hM⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
  exact h2a_bm h.1.continuous hM hf

private lemma h2a_tt {ζ φ : Sp dm → ℝ} (h : IsTestFunctionOn Ω ζ) (hφ : IsTestFunctionOn univ φ) :
    IsTestFunctionOn Ω fun x => ζ x * φ x :=
  ⟨h.1.mul hφ.1, h.2.1.mul_right, tsupport_mul_subset_left.trans h.2.2⟩

/-- Cutoff of a function with a weak derivative on `Ω`. -/
private lemma h2a_cw {U P ζ : Sp dm → ℝ} {i : Fin dm} (hU : MemLp U 2 volume)
    (hP : MemLp P 2 volume) (h : ∀ φ, IsTestFunctionOn Ω φ →
      ∫ x, U x * ∂ₚ i φ x = -∫ x, P x * φ x) (hζ : IsTestFunctionOn Ω ζ) :
    h2a_W i (fun x => ζ x * U x) fun x => ζ x * P x + ∂ₚ i ζ x * U x := by
  have h1 : MemLp (fun x => ζ x * P x + ∂ₚ i ζ x * U x) 2 volume :=
    (h2a_bt hζ hP).add (h2a_bt (h2a_pt hζ i) hU)
  refine ⟨h2a_bt hζ hU, h1, fun φ hφ => ?_⟩
  have h2 := h2a_tt hζ hφ
  have h3 := h _ h2
  rw [eq_neg_iff_add_eq_zero, ← integral_add (rfl_im hU (h2a_tm (h2a_pt h2 i)))
    (rfl_im hP (h2a_tm h2))] at h3
  rw [eq_neg_iff_add_eq_zero, ← integral_add (rfl_im (h2a_bt hζ hU) (h2a_tm (h2a_pt hφ i)))
    (rfl_im h1 (h2a_tm hφ)), ← h3]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [cal_pd (hζ.1.of_le (by simp)) (hφ.1.of_le (by simp))]
  ring

/-- Second derivatives of a cutoff of a solution. -/
private lemma h2a_cut {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 ≤ Λ) {A : Fin dm → Fin dm → Sp dm → ℝ}
    (hA1 : ∀ i j x, |A i j x| ≤ Λ) (hA2 : ∀ i j x y, |A i j x - A i j y| ≤ Λ * ‖x - y‖)
    (hA3 : ∀ x (ξ : Fin dm → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hΩ : MeasurableSet Ω) {u g : Sp dm → ℝ} {Du : Fin dm → Sp dm → ℝ}
    (hu : MemLp u 2 (𝓛 Ω)) (hg : MemLp g 2 (𝓛 Ω))
    (hDu : ∀ i, MemLp (Du i) 2 (𝓛 Ω) ∧ IsWeakPartialDerivOn Ω i u (Du i))
    (he : ∀ φ, IsTestFunctionOn Ω φ → ∫ x in Ω, ∑ i, ∑ j, A i j x * Du i x * ∂ₚ j φ x =
      ∫ x in Ω, g x * φ x) {ζ : Sp dm → ℝ} (hζ : IsTestFunctionOn Ω ζ) (i k : Fin dm) :
    ∃ D, h2a_W k (fun x => ζ x * Ω.indicator (Du i) x + ∂ₚ i ζ x * Ω.indicator u x)
      D := by
  have hi : ∀ {f : Sp dm → ℝ}, MemLp f 2 (𝓛 Ω) → MemLp (Ω.indicator f) 2 volume :=
    fun hf => (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf
  have ei : ∀ f φ : Sp dm → ℝ, ∫ x in Ω, f x * φ x = ∫ x, Ω.indicator f x * φ x := fun f φ => by
    simp only [← integral_indicator hΩ, indicator_mul_left]
  have hw : ∀ i φ, IsTestFunctionOn Ω φ → ∫ x, Ω.indicator u x * ∂ₚ i φ x =
      -∫ x, Ω.indicator (Du i) x * φ x := fun i φ hφ => by
    rw [← ei, ← ei, (hDu i).2 φ hφ]
  have hA : ∀ i j, Continuous (A i j) := fun i j =>
    (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x z => by
      rw [Real.dist_eq, dist_eq_norm]; exact hA2 i j x z).continuous
  have hp := fun i => h2a_cw (hi hu) (hi (hDu i).1) (hw i) hζ
  have hq := fun i => h2a_cw (hi hu) (hi (hDu k).1) (hw k) (h2a_pt hζ i)
  set U := Ω.indicator u
  set P := fun i => Ω.indicator (Du i)
  have hG : MemLp (fun x => ζ x * Ω.indicator g x -
      ∑ i, ∑ j, A i j x * (∂ₚ j ζ x * P i x)) 2 volume :=
    (h2a_bt hζ (hi hg)).sub (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      h2a_bm (hA i j) (hA1 i j) (h2a_bt (h2a_pt hζ j) (hi (hDu i).1)))
  have key := h2a_dir (v := fun x => ζ x * U x) (q := fun i x => ζ x * P i x) hθ hΛ hA1 hA2 hA3
    hG hp (fun i => h2a_bt hζ (hi (hDu i).1)) (fun φ hφ => ?_)
    (W := ∑ i, h2a_N fun x =>
      ∂ₚ i ζ x * P k x + ∂ₚ k (∂ₚ i ζ) x * U x)
    (Finset.sum_nonneg fun i _ => lpNorm_nonneg) k (fun i a => ?_)
  · obtain ⟨D, hD, -⟩ := h2a_F2 (hp i).2.1 fun a => key a i
    exact ⟨D, hD⟩
  · have hψ := h2a_tt hζ hφ
    have m1 : ∀ {q : Fin dm → Sp dm → ℝ} {b : Sp dm → ℝ}, (∀ i, MemLp (q i) 2 volume) →
        (∀ j, MemLp (∂ₚ j b) 2 volume) →
        Integrable fun x => ∑ i, ∑ j, A i j x * q i x * ∂ₚ j b x := fun h2 hb =>
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        rfl_im (h2a_bm (hA i j) (hA1 i j) (h2 i)) (hb j)
    have h1 : ∫ x, ∑ i, ∑ j, A i j x * P i x * ∂ₚ j (fun x => ζ x * φ x) x =
        ∫ x, Ω.indicator g x * (ζ x * φ x) := by
      rw [← ei, ← he _ hψ, ← integral_indicator hΩ]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω <;> simp [P, hx]
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1, ← integral_sub (m1 (q := fun i x => ζ x * P i x)
      (fun i => h2a_bt hζ (hi (hDu i).1)) fun j => h2a_tm (h2a_pt hφ j))
      (rfl_im hG (h2a_tm hφ)), ← integral_sub (m1 (q := P) (fun i => hi (hDu i).1)
        fun j => h2a_tm (h2a_pt hψ j)) (rfl_im (hi hg) (h2a_tm hψ))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : ∑ i, ∑ j, A i j x * P i x * (ζ x * ∂ₚ j φ x + φ x * ∂ₚ j ζ x) =
        ∑ i, ∑ j, A i j x * (ζ x * P i x) * ∂ₚ j φ x +
          (∑ i, ∑ j, A i j x * (∂ₚ j ζ x * P i x)) * φ x := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [cal_pd (hζ.1.of_le (by simp)) (hφ.1.of_le (by simp)), e]
    ring
  · refine le_trans (le_of_eq (congrArg h2a_N (funext fun x => ?_))) ((h2a_F1 (hq i) a).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => h2a_N fun x =>
        ∂ₚ i ζ x * P k x + ∂ₚ k (∂ₚ i ζ) x * U x)
          (fun i _ => lpNorm_nonneg) (Finset.mem_univ i)) (abs_nonneg a)))
    simp only [h2a_d, P]
    ring

private lemma h2a_gl {f φ : Sp dm → ℝ} (h : tsupport φ ⊆ Ω) :
    ∫ x in Ω, f x * φ x = ∫ x, f x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (h hx'), mul_zero]

/-- Second derivatives of a cutoff of a solution of the Neumann problem. -/
private lemma h2a_loc (hΩ : Dm Ω) {u : VV Ω} {a : HH Ω} (h : NL Ω u a)
    {x0 : Sp dm} (hx0 : x0 ∈ closure Ω) : ∃ r > 0, ∀ ζ, IsTestFunctionOn (ball x0 r) ζ →
      ∀ i k, ∃ D : Sp dm → ℝ, MemLp D 2 volume ∧ IsWeakPartialDerivOn Ω k
        (fun x => ζ x * gr Ω u i x + ∂ₚ i ζ x * inc Ω u x) D := by
  have key : ∃ r > 0, ∃ θ > 0, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ A : Fin dm → Fin dm → Sp dm → ℝ,
      (∀ i j x, |A i j x| ≤ Λ) ∧ (∀ i j x y, |A i j x - A i j y| ≤ Λ * ‖x - y‖) ∧
      (∀ x (ξ : Fin dm → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j) ∧
      ∃ (v g : Sp dm → ℝ) (Dv : Fin dm → Sp dm → ℝ),
        MemLp v 2 (𝓛 (ball x0 r)) ∧
        MemLp g 2 (𝓛 (ball x0 r)) ∧
        (∀ i, MemLp (Dv i) 2 (𝓛 (ball x0 r)) ∧
          IsWeakPartialDerivOn (ball x0 r) i v (Dv i)) ∧
        v =ᵐ[𝓛 (Ω ∩ ball x0 r)] inc Ω u ∧
        (∀ i, Dv i =ᵐ[𝓛 (Ω ∩ ball x0 r)] gr Ω u i) ∧
        ∀ φ, IsTestFunctionOn (ball x0 r) φ →
          ∫ x in ball x0 r, ∑ i, ∑ k, A i k x * Dv i x * ∂ₚ k φ x =
            ∫ x in ball x0 r, g x * φ x := by
    by_cases hx : x0 ∈ Ω
    · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hΩ.1 x0 hx
      have hm : 𝓛 (ball x0 r) ≤ 𝓛 Ω :=
        Measure.restrict_mono_set _ hB
      have hg : ∀ {f φ : Sp dm → ℝ}, tsupport φ ⊆ ball x0 r →
          ∫ x in ball x0 r, f x * φ x = ∫ x in Ω, f x * φ x := fun hφ =>
        (h2a_gl hφ).trans (h2a_gl (hφ.trans hB)).symm
      refine ⟨r, hr, 1, one_pos, 1, zero_le_one, fun i k _ => if i = k then 1 else 0,
        fun i k x => by dsimp only; split_ifs <;> simp, fun i k x y => by simp,
        fun x ξ => by simp [sq], inc Ω u, a, fun i => gr Ω u i, (Lp.memLp _).mono_measure hm,
        (Lp.memLp _).mono_measure hm,
        fun i => ⟨(Lp.memLp _).mono_measure hm, fun φ hφ => ?_⟩, .rfl, fun i => .rfl,
        fun φ hφ => ?_⟩
      · rw [hg (h2a_pt hφ i).2.2, hg hφ.2.2]
        exact vv_weak u i φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hB⟩
      · rw [hg hφ.2.2, rfl_test h (hφ.1.of_le (by simp)) hφ.2.1]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [integral_finsetSum _ fun i _ => rfl_im ((Lp.memLp _).mono_measure hm)
          ((h2a_tm (h2a_pt hφ i)).restrict _)]
        exact Finset.sum_congr rfl fun i _ => hg (h2a_pt hφ i).2.2
    · obtain ⟨r, hr, θ, hθ, Λ, _, hΛ, _, A, h1, h2, h3, H⟩ := refl_local hΩ
        (⟨hx0, by rwa [hΩ.1.interior_eq]⟩ : x0 ∈ frontier Ω)
      obtain ⟨v, g, Dv, h4, h5, h6, h7, h8, h9, -⟩ := H u a h
      exact ⟨r, hr, θ, hθ, Λ, hΛ, A, h1, h2, h3, v, g, Dv, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨r, hr, θ, hθ, Λ, hΛ, A, h1, h2, h3, v, g, Dv, h4, h5, h6, h7, h8, h9⟩ := key
  refine ⟨r, hr, fun ζ hζ i k => ?_⟩
  obtain ⟨D, -, hD, hw⟩ := h2a_cut hθ hΛ h1 h2 h3 measurableSet_ball h4 h5 h6 h9 hζ i k
  refine ⟨D, hD, fun φ hφ => ?_⟩
  rw [h2a_gl hφ.2.2, ← hw φ ⟨hφ.1, hφ.2.1, subset_univ _⟩, ← h2a_gl (h2a_pt hφ k).2.2]
  have hm := hΩ.1.measurableSet.inter (measurableSet_ball (x := x0) (ε := r))
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' hm).1 h7),
    ae_restrict_of_ae ((ae_restrict_iff' hm).1 (h8 i))] with x hx e1 e2
  by_cases hB : x ∈ ball x0 r
  · rw [indicator_of_mem hB, indicator_of_mem hB, e1 ⟨hx, hB⟩, e2 ⟨hx, hB⟩]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hB (hζ.2.2 h),
      image_eq_zero_of_notMem_tsupport fun h => hB ((h2a_pt hζ i).2.2 h)]
    simp only [zero_mul, add_zero]

/-- A finite smooth partition of unity on `Ω`. -/
private lemma h2a_part (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω) {r : closure Ω → ℝ}
    (hr : ∀ b, 0 < r b) : ∃ (I : Finset (closure Ω)) (χ : I → Sp dm → ℝ),
      (∀ i : I, IsTestFunctionOn (ball (i : closure Ω) (r i)) (χ i)) ∧
      ∀ x ∈ Ω, ∑ i, χ i x = 1 ∧ ∀ j, ∑ i, ∂ₚ j (χ i) x = 0 := by
  obtain ⟨I, hI⟩ := hB.isCompact_closure.elim_finite_subcover
    (fun b : closure Ω => ball (b : Sp dm) (r b)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Sp dm))
    (isClosed_closure (s := Ω)) (fun i : I => ball ((i : closure Ω) : Sp dm) (r i))
    (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hI hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => (χ i).contMDiff.contDiff
  have h1 : ∀ x ∈ Ω, ∑ i, χ i x = 1 := fun x hx =>
    (finsum_eq_sum_of_fintype _).symm.trans (χ.sum_eq_one (subset_closure hx))
  refine ⟨I, fun i => χ i, fun i : I => ⟨hs i, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ (r i)) ((subset_tsupport _).trans ((hχ i).trans
      Metric.ball_subset_closedBall)), hχ i⟩, fun x hx => ⟨h1 x hx, fun j => ?_⟩⟩
  have h2 : fderiv ℝ (fun y => ∑ i, χ i y) x = 0 := by
    have h2 : (fun y => ∑ i, χ i y) =ᶠ[𝓝 x] fun _ => 1 := (hO.eventually_mem hx).mono h1
    rw [h2.fderiv_eq, fderiv_const_apply]
  rw [fderiv_fun_sum fun i _ => (hs i).differentiable (by simp) x] at h2
  simpa [partialDeriv] using congrArg (fun L : Sp dm →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h2

/-- Qualitative `H²` regularity. -/
private lemma h2a_reg (hΩ : Dm Ω) {u : VV Ω} {a : HH Ω} (h : NL Ω u a) :
    ∃ w : Fin dm → VV Ω, D1 Ω u w := by
  choose r hr H using fun b : closure Ω => h2a_loc hΩ h b.2
  obtain ⟨I, χ, hχ, h1⟩ := h2a_part hΩ.1 hΩ.2.1 hr
  choose D hD hw using fun b : I => H b (χ b) (hχ b)
  have key : ∀ i, ∃ w : VV Ω, inc Ω w = mk Ω (gr Ω u i) ∧
      ∀ k, gr Ω w k = mk Ω (∑ b, D b i k) := fun i => by
    refine cal_mkVV (Lp.memLp _) (fun k => (memLp_finsetSum' _ fun b _ => hD b i k).restrict Ω)
      fun k φ hφ => ?_
    have t := test_memLp (Ω := Ω) hφ.1 hφ.2.1
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun b _ => rfl_im ((hD b i k).restrict Ω) t.1,
      ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun b _ => (hw b i k φ hφ).symm,
      ← integral_finsetSum]
    · refine setIntegral_congr_fun hΩ.1.measurableSet fun x hx => ?_
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, (h1 x hx).1, (h1 x hx).2]
      ring
    · refine fun b _ => rfl_im ?_ (t.2 k)
      exact (h2a_bt (hχ b) (Lp.memLp _)).add (h2a_bt (h2a_pt (hχ b) i) (Lp.memLp _))
  choose w hw _ using key
  exact ⟨w, fun i => (hw i).trans (mk_coe _)⟩

/-- Solvability implies solvability with a bound, by the open mapping theorem. -/
private lemma h2a_open {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (ι : V →L[ℝ] H) (g : V →L[ℝ] K)
    (π : Fin dm → K →L[ℝ] H) (h : ∀ u a, (∀ ζ, ⟪a, ι ζ⟫ = ⟪g u, g ζ⟫) →
      ∃ w : Fin dm → V, ∀ i, ι (w i) = π i (g u)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u a, (∀ ζ, ⟪a, ι ζ⟫ = ⟪g u, g ζ⟫) →
        ∃ w : Fin dm → V, (∀ i, ι (w i) = π i (g u)) ∧ ∀ i, ‖w i‖ ≤ C * (‖u‖ + ‖a‖) := by
  let G : Submodule ℝ (V × H) := ⨅ ζ, (innerSL ℝ (ι ζ) ∘L .snd ℝ V H -
    innerSL ℝ (g ζ) ∘L g ∘L .fst ℝ V H).ker
  have hG : ∀ p, p ∈ G ↔ ∀ ζ, ⟪p.2, ι ζ⟫ = ⟪g p.1, g ζ⟫ := fun p => by
    simp [G, Submodule.mem_iInf, sub_eq_zero, real_inner_comm]
  let S : Submodule ℝ (G × (Fin dm → V)) := ⨅ i,
    (ι ∘L ContinuousLinearMap.proj (φ := fun _ => V) i ∘L .snd ℝ G _ -
      π i ∘L g ∘L .fst ℝ V H ∘L G.subtypeL ∘L .fst ℝ G (Fin dm → V)).ker
  have hS : ∀ p, p ∈ S ↔ ∀ i, ι (p.2 i) = π i (g p.1.1.1) := fun p => by
    simp [S, Submodule.mem_iInf, sub_eq_zero]
  have c1 : IsClosed (G : Set (V × H)) := by
    simp only [G, Submodule.coe_iInf]
    exact isClosed_iInter fun ζ => ContinuousLinearMap.isClosed_ker _
  have c2 : IsClosed (S : Set (G × (Fin dm → V))) := by
    simp only [S, Submodule.coe_iInf]
    exact isClosed_iInter fun ζ => ContinuousLinearMap.isClosed_ker _
  have := c1.completeSpace_coe
  have := c2.completeSpace_coe
  let f : S →L[ℝ] G := ContinuousLinearMap.fst ℝ G (Fin dm → V) ∘L S.subtypeL
  have hs : Function.Surjective f := fun x => by
    obtain ⟨w, hw⟩ := h _ _ ((hG x.1).1 x.2)
    exact ⟨⟨(x, w), (hS _).2 hw⟩, rfl⟩
  obtain ⟨C, hC, H⟩ :=
    ContinuousLinearMap.exists_preimage_norm_le (σ := .id ℝ) (E := S) (F := G) f hs
  refine ⟨C, hC.le, fun u a hu => ?_⟩
  obtain ⟨⟨⟨x, w⟩, hw⟩, h1, h2⟩ := H ⟨(u, a), (hG _).2 hu⟩
  obtain rfl : x = ⟨(u, a), (hG _).2 hu⟩ := h1
  exact ⟨w, (hS _).1 hw, fun i => (norm_le_pi_norm w i).trans (((le_max_right _ _).trans h2).trans
    (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg u) (norm_nonneg a)) hC.le))⟩

private theorem h2_reg (hΩ : Dm Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VV Ω) (a : HH Ω),
    NL Ω u a → ∃ w : Fin dm → VV Ω, D1 Ω u w ∧ ∀ i, ‖w i‖ ≤ C * (‖u‖ + ‖a‖) := by
  have key := @h2a_open dm (VV Ω) (HH Ω) (KK Ω) _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
    fun i => PiLp.proj 2 (fun _ : Fin dm => HH Ω) i
  exact key fun u a h => h2a_reg hΩ h

end

/-! ### The model in Hilbert space notation -/

section

/-- Parameters and nonlinearities of the model. -/
private structure Par where
  P : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  sB : ℝ
  lam : ℝ
  q : ℝ
  F : ℝ → ℝ
  b : ℝ → ℝ
  h : ℝ → ℝ

/-- Assumptions on the parameters and nonlinearities. -/
private structure Asm (p : Par) : Prop where
  hP : 0 < p.P
  hA : 0 < p.A
  hB : 0 < p.B
  hC : 0 < p.C
  sB0 : 0 < p.sB ∧ p.sB < 1
  lam0 : 0 ≤ p.lam
  q2 : 2 ≤ p.q
  Fpos : ∀ r, 0 < p.F r
  Fd : ∀ r, HasDerivAt p.F (p.b r - p.lam * r) r
  bm : Monotone p.b
  b0 : p.b 0 = 0
  bgr : ∃ c > 0, ∀ r, |p.b r| ≤ c * (1 + p.F r) ∧ |r| ≤ c * (1 + p.F r)
  hc : Continuous p.h
  hb : ∃ H, 0 ≤ H ∧ ∀ r, |p.h r| ≤ H

/-- Shifted potential with the convex part `Bh`. -/
private noncomputable def Wp (p : Par) (c : ℝ) (Bh : ℝ → ℝ) (r : ℝ) :
    ℝ := Bh r - p.lam / 2 * r ^ 2 + c

/-- Regularised nonlinearity `b` with primitive `Bh`. -/
private structure Rg (p : Par) (c : ℝ) (b Bh : ℝ → ℝ) : Prop where
  lip : ∃ L, LipschitzWith L b
  c1 : ContDiff ℝ 1 b
  mono : Monotone b
  z : b 0 = 0
  zB : Bh 0 = 0
  dB : ∀ r, HasDerivAt Bh (b r) r
  pos : ∀ r, 0 ≤ Wp p c Bh r
  gb : ∀ r, |b r| ≤ c * (1 + Wp p c Bh r)
  gr : ∀ r, |r| ≤ c * (1 + Wp p c Bh r)
  up : ∀ r, Wp p c Bh r ≤ p.F r + c * (1 + r ^ 2)

variable {Ω : Set (Sp 3)}

/-- Smoothing operators, symmetric contractions on `L²(Ω)` that preserve `H¹(Ω)`. -/
private structure Sm (Ω : Set (Sp 3)) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M : ℝ) :
    Prop where
  M0 : 0 ≤ M
  sym : ∀ u v : HH Ω, ⟪R u, v⟫ = ⟪u, R v⟫
  nrm : ∀ u, ‖R u‖ ≤ ‖u‖
  lift : ∀ u, inc Ω (Rv u) = R (inc Ω u)
  grd : ∀ u, ‖gr Ω (Rv u)‖ ≤ ‖gr Ω u‖
  sup : ∀ u : HH Ω, ∀ᵐ x ∂𝓛 Ω, |R u x| ≤ M * ‖u‖
  ker : ∀ u : VV Ω, gr Ω u = 0 → R (inc Ω u) = inc Ω u

/-- Source of the nutrient equation. -/
private noncomputable def Ss (p : Par) (Ω : Set (Sp 3)) (s f : HH Ω) : HH Ω :=
  mk Ω fun x => -p.C * s x * p.h (f x) + p.B * (p.sB - s x)

/-- Source of the phase equation. -/
private noncomputable def Sf (p : Par) (Ω : Set (Sp 3)) (s f : HH Ω) : HH Ω :=
  mk Ω fun x => (p.P * s x - p.A) * p.h (f x)

/-- Energy of the phase field. -/
private noncomputable def Eph (p : Par) (Ω : Set (Sp 3)) (c : ℝ) (Bh : ℝ → ℝ) (φ : VV Ω) : ℝ :=
  ‖gr Ω φ‖ ^ 2 / 2 + ∫ x in Ω, Wp p c Bh (inc Ω φ x)

/-- Entropy flux tested with the field `g`; here `l = log θ` and `z = θ ^ (q / 2)`. -/
private noncomputable def JJ (Ω : Set (Sp 3)) (q : ℝ) (l z : VV Ω) (g : Fin 3 → Sp 3 → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, (gr Ω l i x + 2 / q * inc Ω z x * gr Ω z i x) * g i x

/-- Entropy production of the heat conduction tested with `f`. -/
private noncomputable def PP (Ω : Set (Sp 3)) (q : ℝ) (l z : VV Ω) (f : Sp 3 → ℝ) : ℝ :=
  ∫ x in Ω, (∑ i, gr Ω l i x ^ 2 + 4 / q ^ 2 * ∑ i, gr Ω z i x ^ 2) * f x

/-- Truncated heat source `|∇μ|² / (1 + ε |∇μ|²)`. -/
private noncomputable def fe (Ω : Set (Sp 3)) (ε : ℝ) (μ : VV Ω) : HH Ω :=
  mk Ω fun x => (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2)

/-- Temperature after the change of the phase field from `φm` to `φ` at constant entropy. -/
private noncomputable def tsn (Ω : Set (Sp 3)) (R : HH Ω →L[ℝ] HH Ω) (θ φm φ : VV Ω) : HH Ω :=
  mk Ω fun x => inc Ω θ x * Real.exp (-(R (inc Ω φ - inc Ω φm) x))

/-- `u` takes values between two positive constants. -/
private def Pb (Ω : Set (Sp 3)) (u : HH Ω) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ᵐ x ∂𝓛 Ω, m ≤ u x ∧ u x ≤ M

/-- The heat conduction step `θ - τ div (κ(θ) ∇θ) = g`, `l = log θ`, `z = θ ^ (q / 2)`. -/
private structure ThS (p : Par) (Ω : Set (Sp 3)) (τ : ℝ) (g : HH Ω) (θ l z : VV Ω) : Prop where
  rng : Pb Ω (inc Ω θ)
  lg : ∀ᵐ x ∂𝓛 Ω, inc Ω l x = Real.log (inc Ω θ x)
  lgr : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω l i x = gr Ω θ i x / inc Ω θ x
  zz : ∀ᵐ x ∂𝓛 Ω, inc Ω z x = (inc Ω θ x) ^ (p.q / 2)
  zgr : ∀ i, ∀ᵐ x ∂𝓛 Ω,
    gr Ω z i x = p.q / 2 * (inc Ω θ x) ^ (p.q / 2 - 1) * gr Ω θ i x
  mass : ∫ x in Ω, inc Ω θ x = ∫ x in Ω, g x
  ent : ∀ ξ : VV Ω, Bd Ω ξ → (∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω ξ x) →
    (∫ x in Ω, Real.log (g x) * inc Ω ξ x) + τ * PP Ω p.q l z (inc Ω ξ) ≤
      (∫ x in Ω, inc Ω l x * inc Ω ξ x) + τ * JJ Ω p.q l z fun i => gr Ω ξ i

/-- The equation of the chemical potential in one step. -/
private def Mu (p : Par) (Ω : Set (Sp 3)) (b : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (φm θ φ μ : VV Ω) :
    Prop :=
  ∀ v : VV Ω, ⟪inc Ω μ, inc Ω v⟫ = ⟪gr Ω φ, gr Ω v⟫ +
    ⟪(mk Ω fun x => b (inc Ω φ x)) - p.lam • inc Ω φm - R (tsn Ω R θ φm φ), inc Ω v⟫

/-- Discrete solution: `N` steps of length `τ`. -/
private structure Sch (p : Par) (Ω : Set (Sp 3)) (b : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (ε τ : ℝ)
    (N : ℕ) (Sx : ℝ) (φ0 : VV Ω) (Θ0 σ0 : HH Ω) (φ μ θ l z σ : ℕ → VV Ω) (s Θ : ℕ → HH Ω) :
    Prop where
  φi : φ 0 = φ0
  Θi : Θ 0 = Θ0
  si : s 0 = σ0
  sσ : ∀ k, s (k + 1) = inc Ω (σ (k + 1))
  srng : ∀ k ≤ N, ∀ᵐ x ∂𝓛 Ω, 0 ≤ s k x ∧ s k x ≤ Sx
  seq : ∀ k < N, ∀ v : VV Ω, ⟪s (k + 1) - s k, inc Ω v⟫ + τ * ⟪gr Ω (σ (k + 1)), gr Ω v⟫ =
    τ * ⟪Ss p Ω (s (k + 1)) (inc Ω (φ k)), inc Ω v⟫
  Θb : ∀ k ≤ N, Pb Ω (Θ k)
  th : ∀ k < N, ThS p Ω τ (Θ k) (θ (k + 1)) (l (k + 1)) (z (k + 1))
  e1 : ∀ k < N, ∀ v : VV Ω, ⟪inc Ω (φ (k + 1)) - inc Ω (φ k), inc Ω v⟫ +
    τ * ⟪gr Ω (μ (k + 1)), gr Ω v⟫ = τ * ⟪Sf p Ω (s k) (inc Ω (φ k)), inc Ω v⟫
  e2 : ∀ k < N, Mu p Ω b R (φ k) (θ (k + 1)) (φ (k + 1)) (μ (k + 1))
  Θeq : ∀ k < N, Θ (k + 1) = tsn Ω R (θ (k + 1)) (φ k) (φ (k + 1)) + τ • fe Ω ε (μ (k + 1))

/-- Uniform bounds for a discrete solution. -/
private structure Bds (p : Par) (Ω : Set (Sp 3)) (c : ℝ) (Bh : ℝ → ℝ) (ε τ : ℝ) (N : ℕ) (K : ℝ)
    (φ μ θ l z σ : ℕ → VV Ω) (s Θ : ℕ → HH Ω) : Prop where
  φb : ∀ k ≤ N, ‖φ k‖ ≤ K
  Wb : ∀ k ≤ N, ∫ x in Ω, Wp p c Bh (inc Ω (φ k) x) ≤ K
  Θ1 : ∀ k ≤ N, ∫ x in Ω, Θ k x ≤ K
  θ1 : ∀ k < N, ∫ x in Ω, inc Ω (θ (k + 1)) x ≤ K
  l1 : ∀ k < N, ∫ x in Ω, |inc Ω (l (k + 1)) x| ≤ K
  μ2 : τ * ∑ k ∈ Finset.range N, ‖μ (k + 1)‖ ^ 2 ≤ K
  θ2 : τ * ∑ k ∈ Finset.range N, ‖θ (k + 1)‖ ^ 2 ≤ K
  l2 : τ * ∑ k ∈ Finset.range N, ‖l (k + 1)‖ ^ 2 ≤ K
  z2 : τ * ∑ k ∈ Finset.range N, ‖z (k + 1)‖ ^ 2 ≤ K
  σ2 : τ * ∑ k ∈ Finset.range N, ‖σ (k + 1)‖ ^ 2 ≤ K
  ds : ∑ k ∈ Finset.range N, ‖s (k + 1) - s k‖ ^ 2 ≤ K
  dφ : ∀ k < N, ‖inc Ω (φ (k + 1)) - inc Ω (φ k)‖ ^ 2 ≤ K * √τ
  pr : τ * ∑ k ∈ Finset.range N, ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x ≤ K

/-- Time derivative of a function of time and space. -/
private noncomputable def dT (ξ : ℝ × Sp 3 → ℝ) (t : ℝ) (x : Sp 3) : ℝ := fderiv ℝ ξ (t, x) (1, 0)

/-- Space derivatives of a function of time and space. -/
private noncomputable def dX (ξ : ℝ × Sp 3 → ℝ) (t : ℝ) (i : Fin 3) (x : Sp 3) : ℝ :=
  fderiv ℝ ξ (t, x) (0, EuclideanSpace.single i 1)

/-- Smooth test functions that vanish at the final time. -/
private def Tt (Ω : Set (Sp 3)) (T : ℝ) (ξ : ℝ × Sp 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ ξ ∧ ∀ x ∈ closure Ω, ξ (T, x) = 0

/-- Nonnegative smooth test functions that vanish at the final time. -/
private def Tn (Ω : Set (Sp 3)) (T : ℝ) (ξ : ℝ × Sp 3 → ℝ) : Prop :=
  Tt Ω T ξ ∧ ∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ ξ z

/-- Approximate solution as a family of trajectories, with error `η`. The functions `ρm ≤ ρ` round
the time to the grid. -/
private structure Ap (p : Par) (Ω : Set (Sp 3)) (T K c η ε : ℝ) (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω)
    (φ0 : VV Ω) (Θ0 σ0 : HH Ω) (ρm ρ : ℝ → ℝ) (φ φm μ θ l z σ : ℝ → VV Ω)
    (s sm Θ ϑ : ℝ → HH Ω) : Prop where
  ρm1 : ∀ t ∈ Icc 0 T, ρm t ∈ Icc 0 T ∧ |ρm t - t| ≤ η
  ρ1 : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T ∧ |ρ t - t| ≤ η
  ρmon : Monotone ρ ∧ Monotone ρm
  mφ : MemLp φ 2 (tm T) ∧ MemLp φm 2 (tm T)
  mμ : MemLp μ 2 (tm T)
  mθ : MemLp θ 2 (tm T)
  ml : MemLp l 2 (tm T)
  mz : MemLp z 2 (tm T)
  mσ : MemLp σ 2 (tm T)
  ms : MemLp s 2 (tm T) ∧ MemLp sm 2 (tm T)
  mΘ : MemLp Θ 2 (tm T) ∧ MemLp ϑ 2 (tm T)
  φb : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ K ∧ ‖φm t‖ ≤ K ∧ ‖inc Ω (φ t) - inc Ω (φm t)‖ ≤ η
  Wb : ∀ t ∈ Icc 0 T, ∫ x in Ω, Wp p c Bh (inc Ω (φ t) x) ≤ K
  μb : ∫ t, ‖μ t‖ ^ 2 ∂tm T ≤ K ^ 2
  θb : ∫ t, ‖θ t‖ ^ 2 ∂tm T ≤ K ^ 2
  lb : ∫ t, ‖l t‖ ^ 2 ∂tm T ≤ K ^ 2
  zb : ∫ t, ‖z t‖ ^ 2 ∂tm T ≤ K ^ 2
  σb : ∫ t, ‖σ t‖ ^ 2 ∂tm T ≤ K ^ 2
  bb : MemLp (fun t => mk Ω fun x => b (inc Ω (φ t) x)) 2 (tm T) ∧
    ∫ t, ‖mk Ω fun x => b (inc Ω (φ t) x)‖ ^ 2 ∂tm T ≤ K ^ 2
  sb : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂𝓛 Ω, (0 ≤ s t x ∧ s t x ≤ K) ∧ 0 ≤ sm t x ∧ sm t x ≤ K
  si : s 0 = σ0
  sσ : ∀ t ∈ Ioo 0 T, s t = inc Ω (σ t)
  sd : ∫ t, ‖s t - sm t‖ ^ 2 ∂tm T ≤ η
  φi : φ 0 = φ0
  φe : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪inc Ω (φ t) - inc Ω φ0, inc Ω v⟫ =
    ∫ r in (0 : ℝ)..ρ t, (-⟪gr Ω (μ r), gr Ω v⟫ + ⟪Sf p Ω (sm r) (inc Ω (φm r)), inc Ω v⟫)
  σe : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪s t - σ0, inc Ω v⟫ =
    ∫ r in (0 : ℝ)..ρ t, (-⟪gr Ω (σ r), gr Ω v⟫ + ⟪Ss p Ω (s r) (inc Ω (φm r)), inc Ω v⟫)
  μe : ∀ t ∈ Ioo 0 T, ∀ v : VV Ω, ⟪inc Ω (μ t), inc Ω v⟫ = ⟪gr Ω (φ t), gr Ω v⟫ +
    ⟪(mk Ω fun x => b (inc Ω (φ t) x)) - p.lam • inc Ω (φm t) - R (ϑ t), inc Ω v⟫
  ϑθ : ∀ t ∈ Ioo 0 T, ‖ϑ t - inc Ω (θ t)‖ ≤ η * ‖inc Ω (θ t)‖
  θl : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂𝓛 Ω, inc Ω (θ t) x = Real.exp (inc Ω (l t) x) ∧
    inc Ω (z t) x = Real.exp (p.q / 2 * inc Ω (l t) x)
  θ1 : ∀ t ∈ Ioo 0 T, ∫ x in Ω, inc Ω (θ t) x ≤ K
  l1 : ∀ t ∈ Ioo 0 T, ∫ x in Ω, |inc Ω (l t) x| ≤ K
  Θθ : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂𝓛 Ω, 0 < Θ t x ∧
    |Θ t x - inc Ω (θ t) x| ≤ η * (1 + inc Ω (θ t) x)
  pr : Integrable (fun t => ∫ x in Ω, fe Ω ε (μ t) x / Θ t x) (tm T) ∧
    (∀ t ∈ Ioo 0 T, Integrable (fun x => fe Ω ε (μ t) x / Θ t x) (𝓛 Ω)) ∧
    ∫ t, (∫ x in Ω, fe Ω ε (μ t) x / Θ t x) ∂tm T ≤ K
  mon : ∀ ξ : VV Ω, Bd Ω ξ → (∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω ξ x) →
    MonotoneOn (fun t => ⟪inc Ω (l t) + R (inc Ω (φm t)), inc Ω ξ⟫ +
      ∫ r in (0 : ℝ)..ρ t, JJ Ω p.q (l r) (z r) fun i => gr Ω ξ i) (Ioo 0 T)
  ent : ∀ ξ, Tn Ω T ξ → ∫ x in Ω, (Real.log (Θ0 x) + R (inc Ω φ0) x) * ξ (0, x) ≤
    ∫ t, (-(∫ x in Ω, (inc Ω (l t) x + R (inc Ω (φm t)) x) * dT ξ t x) +
      JJ Ω p.q (l t) (z t) (dX ξ (ρm t)) - PP Ω p.q (l t) (z t) (fun x => ξ (ρm t, x)) -
      ∫ x in Ω, fe Ω ε (μ t) x / Θ t x * ξ (ρ t, x)) ∂tm T

/-- Convergence of a sequence of approximate solutions. -/
private structure Cv (Ω : Set (Sp 3)) (T K : ℝ) (φn φmn μn θn ln zn σn : ℕ → ℝ → VV Ω)
    (sn : ℕ → ℝ → HH Ω) (φ μ θ l z σ : ℝ → VV Ω) (s : ℝ → HH Ω) : Prop where
  φb : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ K
  φc : ∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (φn n t)) atTop (𝓝 (inc Ω (φ t)))
  φmc : ∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (φmn n t)) atTop (𝓝 (inc Ω (φ t)))
  mφ : MemLp φ 2 (tm T)
  sc : ∀ t ∈ Icc 0 T, ∀ w : HH Ω, Tendsto (fun n => ⟪sn n t, w⟫) atTop (𝓝 ⟪s t, w⟫)
  ms : MemLp s 2 (tm T)
  sσ : ∀ᵐ t ∂tm T, s t = inc Ω (σ t)
  mμ : MemLp μ 2 (tm T)
  mθ : MemLp θ 2 (tm T)
  ml : MemLp l 2 (tm T)
  mz : MemLp z 2 (tm T)
  mσ : MemLp σ 2 (tm T)
  wμ : WL T μn μ
  wθ : WL T θn θ
  wl : WL T ln l
  wz : WL T zn z
  wσ : WL T σn σ
  lc : Tendsto (fun n => ∫ t, ‖inc Ω (ln n t) - inc Ω (l t)‖ ^ 2 ∂tm T) atTop (𝓝 0)
  lt : ∀ᵐ t ∂tm T, Tendsto (fun n => inc Ω (ln n t)) atTop (𝓝 (inc Ω (l t)))

/-- Trajectories that solve the system: `l = log θ`, `z = θ ^ (q / 2)`, `s` is the nutrient. -/
private structure Lim (p : Par) (Ω : Set (Sp 3)) (T : ℝ) (φ0 : VV Ω) (θ0 : Sp 3 → ℝ) (σ0 : HH Ω)
    (φ μ θ l z σ : ℝ → VV Ω) (s : ℝ → HH Ω) : Prop where
  mφ : MemLp φ 2 (tm T)
  mμ : MemLp μ 2 (tm T)
  mθ : MemLp θ 2 (tm T)
  ml : MemLp l 2 (tm T)
  mz : MemLp z 2 (tm T)
  mσ : MemLp σ 2 (tm T)
  ms : MemLp s 2 (tm T)
  φb : ∃ K, ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ K ∧
    Integrable (fun x => p.F (inc Ω (φ t) x)) (𝓛 Ω) ∧
    ∫ x in Ω, p.F (inc Ω (φ t) x) ≤ K
  φi : φ 0 = φ0
  φe : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪inc Ω (φ t) - inc Ω φ0, inc Ω v⟫ =
    ∫ r in (0 : ℝ)..t, (-⟪gr Ω (μ r), gr Ω v⟫ + ⟪Sf p Ω (s r) (inc Ω (φ r)), inc Ω v⟫)
  bL : MemLp (fun t => mk Ω fun x => p.b (inc Ω (φ t) x)) 2 (tm T) ∧
    ∀ᵐ t ∂tm T, MemLp (fun x => p.b (inc Ω (φ t) x)) 2 (𝓛 Ω)
  μe : ∀ᵐ t ∂tm T, ∀ v : VV Ω, ⟪inc Ω (μ t), inc Ω v⟫ = ⟪gr Ω (φ t), gr Ω v⟫ +
    ⟪(mk Ω fun x => p.b (inc Ω (φ t) x)) - p.lam • inc Ω (φ t) - inc Ω (θ t), inc Ω v⟫
  θl : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, inc Ω (θ t) x = Real.exp (inc Ω (l t) x) ∧
    inc Ω (z t) x = Real.exp (p.q / 2 * inc Ω (l t) x)
  θ1 : ∃ K, ∀ᵐ t ∂tm T, ∫ x in Ω, inc Ω (θ t) x ≤ K
  sσ : ∀ᵐ t ∂tm T, s t = inc Ω (σ t)
  si : s 0 = σ0
  sb : ∃ K, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂𝓛 Ω, |s t x| ≤ K
  σe : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪s t - σ0, inc Ω v⟫ =
    ∫ r in (0 : ℝ)..t, (-⟪gr Ω (σ r), gr Ω v⟫ + ⟪Ss p Ω (s r) (inc Ω (φ r)), inc Ω v⟫)
  pr : (∀ᵐ t ∂tm T, Integrable (fun x => Real.exp (-inc Ω (l t) x) * ∑ i, gr Ω (μ t) i x ^ 2)
      (𝓛 Ω)) ∧
    Integrable (fun t => ∫ x in Ω, Real.exp (-inc Ω (l t) x) * ∑ i, gr Ω (μ t) i x ^ 2) (tm T)
  ent : ∀ ξ, Tn Ω T ξ → ∫ x in Ω, (Real.log (θ0 x) + inc Ω φ0 x) * ξ (0, x) ≤
    ∫ t, (-(∫ x in Ω, (inc Ω (l t) x + inc Ω (φ t) x) * dT ξ t x) +
      JJ Ω p.q (l t) (z t) (dX ξ t) - PP Ω p.q (l t) (z t) (fun x => ξ (t, x)) -
      ∫ x in Ω, Real.exp (-inc Ω (l t) x) * (∑ i, gr Ω (μ t) i x ^ 2) * ξ (t, x)) ∂tm T

end

/-! ### Chain rules in `H¹(Ω)` -/

section

variable {Ω : Set (Sp 3)}

/-- Dominated convergence in `L²(Ω)`. -/
private theorem chn_dct {a : ℕ → HH Ω} {A : Sp 3 → ℝ} {F : HH Ω} {c : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂𝓛 Ω, |a n x| ≤ c * |F x|)
    (hl : ∀ᵐ x ∂𝓛 Ω, Tendsto (fun n => a n x) atTop (𝓝 (A x))) :
    mk Ω A =ᵐ[𝓛 Ω] A ∧ Tendsto a atTop (𝓝 (mk Ω A)) := by
  have hA : MemLp A 2 (𝓛 Ω) := by
    refine MemLp.of_le_mul (c := c) (Lp.memLp F)
      (aestronglyMeasurable_of_tendsto_ae _ (fun n => (Lp.memLp (a n)).aestronglyMeasurable) hl) ?_
    filter_upwards [ae_all_iff.2 hb, hl] with x h1 h2
    exact le_of_tendsto h2.norm (.of_forall h1)
  have hm := mk_ae hA
  refine ⟨hm, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_⟩
  have hs := fun n => (Lp.memLp (a n)).sub (Lp.memLp (mk Ω A))
  refine (conv_tendsto_iff hs).1 ?_
  have hF : Integrable (fun x => (2 * c * ‖F x‖) ^ 2) (𝓛 Ω) := by
    have h := ((memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).1
      (Lp.memLp F)).const_mul ((2 * c) ^ 2)
    exact h.congr (.of_forall fun x => (mul_pow _ _ _).symm)
  have h := tendsto_integral_of_dominated_convergence (μ := 𝓛 Ω)
    (F := fun n x => ‖(⇑(a n) - ⇑(mk Ω A)) x‖ ^ 2) (f := fun _ => 0) _
    (fun n => (hs n).aestronglyMeasurable.norm.pow 2) hF (fun n => ?_) ?_
  · simpa using h
  · filter_upwards [ae_all_iff.2 hb, hl, hm] with x h1 h2 h3
    have h4 : |A x| ≤ c * |F x| := le_of_tendsto h2.abs (.of_forall h1)
    rw [Pi.sub_apply, h3, norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have h5 := h1 n
    simp only [Real.norm_eq_abs]
    linarith
  · filter_upwards [hl, hm] with x h2 h3
    have h4 := ((h2.sub_const (A x)).norm.pow 2)
    simpa [h3] using h4

/-- `H¹(Ω)` is closed. -/
private theorem chn_clo {y : ℕ → VV Ω} {A : HH Ω} {B : Fin 3 → HH Ω}
    (h1 : Tendsto (fun n => inc Ω (y n)) atTop (𝓝 A))
    (h2 : ∀ i, Tendsto (fun n => gr Ω (y n) i) atTop (𝓝 (B i))) :
    ∃ w : VV Ω, inc Ω w = A ∧ ∀ i, gr Ω w i = B i := by
  let W : WithLp 2 (HH Ω × KK Ω) := WithLp.toLp 2 (A, WithLp.toLp 2 B)
  have h3 : Tendsto (fun n => gr Ω (y n)) atTop (𝓝 (WithLp.toLp 2 B)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => HH Ω)).tendsto B).comp (tendsto_pi_nhds.2 h2)
  have h4 : Tendsto (fun n => (y n : WithLp 2 (HH Ω × KK Ω))) atTop (𝓝 W) :=
    ((WithLp.prod_continuous_toLp 2 (HH Ω) (KK Ω)).tendsto (A, WithLp.toLp 2 B)).comp
      (h1.prodMk_nhds h3)
  exact ⟨⟨W, (isClosed_gradSub Ω).mem_of_tendsto h4 (.of_forall fun n => (y n).2)⟩, rfl,
    fun i => rfl⟩

private theorem chn_bd (hΩ : Dm Ω) {g : Sp 3 → ℝ} (hg : Continuous g) :
    ∃ B, ∀ᵐ x ∂𝓛 Ω, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, ?_⟩
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
  exact hB x (subset_closure hx)

private theorem chn_mem (hΩ : Dm Ω) {g : Sp 3 → ℝ} (hg : Continuous g) :
    MemLp g 2 (𝓛 Ω) := by
  have := conv_finite hΩ.2.1
  obtain ⟨B, hB⟩ := chn_bd hΩ hg
  exact .of_bound hg.aestronglyMeasurable B hB

/-- The constant functions. -/
private theorem cst_ex (hΩ : Dm Ω) (a : ℝ) : ∃ o : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω o x = a) ∧ gr Ω o = 0 := by
  obtain ⟨r, hr, hs⟩ := hΩ.2.1.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Sp 3) := ⟨r, r + 1, hr, by linarith⟩
  have h1 : ContDiff ℝ ∞ fun x => a * b x := contDiff_const.mul b.contDiff
  have h2 : HasCompactSupport fun x => a * b x := b.hasCompactSupport.mul_left
  obtain ⟨o, -, -, h3, h4⟩ := res_ex hΩ.1 h1 h2
  have ht := test_memLp (Ω := Ω) h1 h2
  have h5 : ∀ x ∈ Ω, (fun x => a * b x) =ᶠ[𝓝 x] fun _ => a := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (hs hx)] with y hy
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
  refine ⟨o, ?_, ?_⟩
  · rw [h3]
    filter_upwards [mk_ae ht.1, ae_restrict_mem hΩ.1.measurableSet] with x hx hx'
    rw [hx]
    exact (h5 x hx').eq_of_nhds
  · ext1 i
    rw [h4]
    refine Lp.ext ?_
    filter_upwards [mk_ae (ht.2 i), ae_restrict_mem hΩ.1.measurableSet,
      Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x hx hx' h0
    rw [hx, partialDeriv, (h5 x hx').fderiv_eq]
    simpa using h0.symm

/-- Restrictions of `C¹` functions. -/
private theorem chn_fn (hΩ : Dm Ω) {g : Sp 3 → ℝ} (hg : ContDiff ℝ 1 g) : ∃ w : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω w x = g x) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = ∂ₚ i g x := by
  obtain ⟨o, h1, h2⟩ := cst_ex hΩ 1
  obtain ⟨L, hL⟩ := c1_mul hΩ hg
  obtain ⟨h3, h4⟩ := hL o
  have h0 : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω o i x = 0 := fun i => by
    rw [h2]
    exact Lp.coeFn_zero ℝ 2 (𝓛 Ω)
  have hd : ∀ i, Continuous (∂ₚ i g) := fun i =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨L o, ?_, fun i => ?_⟩
  · rw [h3, mk_congr (g := g) (by filter_upwards [h1] with x hx; rw [hx, mul_one])]
    exact mk_ae (chn_mem hΩ hg.continuous)
  · rw [h4, mk_congr (g := ∂ₚ i g) (by
      filter_upwards [h1, h0 i] with x hx hy
      rw [hx, hy, mul_one, mul_zero, zero_add])]
    exact mk_ae (chn_mem hΩ (hd i))

/-- Restrictions of smooth functions of time and space at a fixed time. -/
private theorem tst_vv (hΩ : Dm Ω) {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) :
    ∃ w : VV Ω, Bd Ω w ∧
    (∀ᵐ x ∂𝓛 Ω, inc Ω w x = ξ (t, x)) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = dX ξ t i x := by
  have hg : ContDiff ℝ 1 fun x => ξ (t, x) :=
    (hξ.of_le (by simp)).comp (contDiff_prodMk_right t)
  obtain ⟨w, h1, h2⟩ := chn_fn hΩ hg
  have hd : ∀ i x, ∂ₚ i (fun x => ξ (t, x)) x = dX ξ t i x := fun i x => by
    have h3 := ((hξ.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) h3.fderiv
  have hc : ∀ i, Continuous fun x => dX ξ t i x := fun i =>
    ((hξ.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun x : Sp 3 =>
      (t, x))).clm_apply continuous_const
  have h2' : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = dX ξ t i x := fun i => by
    filter_upwards [h2 i] with x hx
    rw [hx, hd]
  obtain ⟨A, hA⟩ := chn_bd hΩ hg.continuous
  choose C hC using fun i => chn_bd hΩ (hc i)
  refine ⟨w, ⟨|A| + ∑ i, |C i|, ?_, fun i => ?_⟩, h1, h2'⟩
  · filter_upwards [h1, hA] with x hx hy
    rw [hx]
    exact (hy.trans (le_abs_self _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · filter_upwards [h2' i, hC i] with x hx hy
    rw [hx]
    refine (hy.trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun i => |C i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_)
    exact le_add_of_nonneg_left (abs_nonneg _)

private theorem chn_lip {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ r, |deriv f r| ≤ L)
    (a b : ℝ) : |f a - f b| ≤ L * |a - b| := by
  simpa using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => hL x) convex_univ
    (mem_univ b) (mem_univ a)

/-- Comparison of convergent sequences in `L²(Ω)`. -/
private theorem chn_cmp {a b c : ℕ → HH Ω} {A : HH Ω} {L : ℝ} (h : Tendsto a atTop (𝓝 A))
    (hb : ∀ n, ∀ᵐ x ∂𝓛 Ω, |b n x - c n x| ≤ L * |a n x - A x|) :
    Tendsto (fun n => b n - c n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => L * ‖a n - A‖) (fun n => ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul L)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (b n) (c n), Lp.coeFn_sub (a n) A, hb n] with x h1 h2 h3
  rw [h1, h2]
  exact h3

private theorem chn_res (hΩ : Dm Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ζ : Sp 3 → ℝ} {v : VV Ω}
    (h : IsRes Ω ζ v) : ∃ y : VV Ω, (∀ᵐ x ∂𝓛 Ω, inc Ω y x = f (inc Ω v x)) ∧
      ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω y i x = deriv f (inc Ω v x) * gr Ω v i x := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have ht := test_memLp (Ω := Ω) g1 g2
  obtain ⟨y, y1, y2⟩ := chn_fn hΩ (hf.comp (g1.of_le (by simp)))
  refine ⟨y, ?_, fun i => ?_⟩
  · filter_upwards [y1, mk_ae ht.1] with x k1 k2
    rw [k1, g3, k2, Function.comp_apply]
  · filter_upwards [y2 i, mk_ae ht.1, mk_ae (ht.2 i)] with x k1 k2 k3
    have k4 := ((hf.differentiable (by simp)) (ζ x)).hasDerivAt.comp_hasFDerivAt x
      ((g1.differentiable (by simp)) x).hasFDerivAt
    rw [k1, g3, g4, k2, k3, partialDeriv, k4.fderiv]
    rfl

/-- Smooth functions that converge in `H¹(Ω)` and almost everywhere. -/
private theorem chn_seq (hΩ : Dm Ω) (u : VV Ω) : ∃ (ζ : ℕ → Sp 3 → ℝ) (v : ℕ → VV Ω),
    (∀ n, IsRes Ω (ζ n) (v n)) ∧ Tendsto (fun n => inc Ω (v n)) atTop (𝓝 (inc Ω u)) ∧
    (∀ i, Tendsto (fun n => gr Ω (v n) i) atTop (𝓝 (gr Ω u i))) ∧
    ∀ᵐ x ∂𝓛 Ω, Tendsto (fun n => inc Ω (v n) x) atTop (𝓝 (inc Ω u x)) := by
  choose ζ v h1 h2 using fun n : ℕ => density hΩ u (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hv : Tendsto v atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hi := ((inc Ω).continuous.tendsto u).comp hv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hi).exists_seq_tendsto_ae
  have hv' := hv.comp hns.tendsto_atTop
  exact ⟨fun n => ζ (ns n), fun n => v (ns n), fun n => h1 _,
    ((inc Ω).continuous.tendsto u).comp hv', fun i =>
    (((PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i : KK Ω →L[ℝ] HH Ω).comp
      (gr Ω)).continuous.tendsto u).comp hv', hae⟩

private theorem chn_fm (hΩ : Dm Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ r, |deriv f r| ≤ L) (u : HH Ω) :
    MemLp (fun x => f (u x)) 2 (𝓛 Ω) := by
  have := conv_finite hΩ.2.1
  refine ((memLp_const |f 0|).add ((Lp.memLp u).norm.const_mul L)).mono'
    (hf.continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have h := chn_lip hf hL (u x) 0
  rw [sub_zero] at h
  have h' := abs_sub_abs_le_abs_sub (f (u x)) (f 0)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

/-- Convergence of the gradients of compositions. -/
private theorem chn_grd {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    (hL : ∀ r, |g r| ≤ L) {v y G : ℕ → HH Ω} {u U : HH Ω} (hG : Tendsto G atTop (𝓝 U))
    (hv : ∀ᵐ x ∂𝓛 Ω, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (hy : ∀ n, ∀ᵐ x ∂𝓛 Ω, y n x = g (v n x) * G n x) :
    (mk Ω fun x => g (u x) * U x) =ᵐ[𝓛 Ω] (fun x => g (u x) * U x) ∧
      Tendsto y atTop (𝓝 (mk Ω fun x => g (u x) * U x)) := by
  have hm : ∀ n, MemLp (fun x => g (v n x) * U x) 2 (𝓛 Ω) := fun n =>
    MemLp.of_le_mul (c := L) (Lp.memLp U)
      ((hg.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable).mul
        (Lp.memLp _).aestronglyMeasurable) (.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))
  obtain ⟨m1, m2⟩ := chn_dct (Ω := Ω) (c := L) (F := U)
    (a := fun n => mk Ω fun x => g (v n x) * U x) (A := fun x => g (u x) * U x) (fun n => by
      filter_upwards [mk_ae (hm n)] with x hx
      rw [hx, abs_mul]
      exact mul_le_mul_of_nonneg_right (hL _) (abs_nonneg _)) (by
      filter_upwards [ae_all_iff.2 fun n => mk_ae (hm n), hv] with x hx hx'
      simp only [hx]
      exact ((hg.tendsto _).comp hx').mul_const _)
  refine ⟨m1, ?_⟩
  have m3 := chn_cmp (b := y) (c := fun n => mk Ω fun x => g (v n x) * U x) (L := L) hG
    fun n => by
      filter_upwards [hy n, mk_ae (hm n)] with x a3 a4
      rw [a3, a4, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hL _) (abs_nonneg _)
  simpa using m3.add m2

/-- Composition with a `C¹` function with bounded derivative. -/
private theorem chn_c1 (hΩ : Dm Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ r, |deriv f r| ≤ L)
    (u : VV Ω) : ∃ w : VV Ω, (∀ᵐ x ∂𝓛 Ω, inc Ω w x = f (inc Ω u x)) ∧
      ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = deriv f (inc Ω u x) * gr Ω u i x := by
  obtain ⟨ζ, v, h1, hi, hg, hae⟩ := chn_seq hΩ u
  choose y hy1 hy2 using fun n => chn_res hΩ hf (h1 n)
  have hfm := chn_fm hΩ hf hL (inc Ω u)
  have k1 : Tendsto (fun n => inc Ω (y n)) atTop (𝓝 (mk Ω fun x => f (inc Ω u x))) := by
    have h := chn_cmp (b := fun n => inc Ω (y n)) (c := fun _ => mk Ω fun x => f (inc Ω u x))
      (L := L) hi fun n => by
        filter_upwards [hy1 n, mk_ae hfm] with x a1 a2
        rw [a1, a2]
        exact chn_lip hf hL _ _
    simpa using h.add_const (mk Ω fun x => f (inc Ω u x))
  have k2 := fun i => chn_grd (hf.continuous_deriv le_rfl) hL (hg i) hae (hy2 · i)
  obtain ⟨w, w1, w2⟩ := chn_clo k1 fun i => (k2 i).2
  refine ⟨w, ?_, fun i => ?_⟩
  · rw [w1]
    exact mk_ae hfm
  · rw [w2]
    exact (k2 i).1

/-- Pointwise limits of compositions with `C¹` functions. -/
private theorem chn_lim (hΩ : Dm Ω) {f : ℕ → ℝ → ℝ} {f0 f1 : ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hL : ∀ n r, |deriv (f n) r| ≤ 1)
    (hb : ∀ n, f n 0 = 0) (h0 : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (f0 r)))
    (h1 : ∀ r, Tendsto (fun n => deriv (f n) r) atTop (𝓝 (f1 r))) (u : VV Ω) :
    ∃ w : VV Ω, (∀ᵐ x ∂𝓛 Ω, inc Ω w x = f0 (inc Ω u x)) ∧
      ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = f1 (inc Ω u x) * gr Ω u i x := by
  choose y hy1 hy2 using fun n => chn_c1 hΩ (hf n) (hL n) u
  obtain ⟨a1, a2⟩ := chn_dct (Ω := Ω) (a := fun n => inc Ω (y n)) (F := inc Ω u) (c := 1)
    (A := fun x => f0 (inc Ω u x)) (fun n => by
      filter_upwards [hy1 n] with x hx
      have h := chn_lip (hf n) (hL n) (inc Ω u x) 0
      rwa [hb, sub_zero, sub_zero, ← hx] at h) (by
      filter_upwards [ae_all_iff.2 hy1] with x hx
      simp only [hx]
      exact h0 _)
  have hg := fun i => chn_dct (Ω := Ω) (a := fun n => gr Ω (y n) i) (F := gr Ω u i) (c := 1)
    (A := fun x => f1 (inc Ω u x) * gr Ω u i x) (fun n => by
      filter_upwards [hy2 n i] with x hx
      rw [hx, abs_mul]
      exact mul_le_mul_of_nonneg_right (hL n _) (abs_nonneg _)) (by
      filter_upwards [ae_all_iff.2 fun n => hy2 n i] with x hx
      simp only [hx]
      exact (h1 _).mul_const _)
  obtain ⟨w, w1, w2⟩ := chn_clo a2 fun i => (hg i).2
  refine ⟨w, ?_, fun i => ?_⟩
  · rw [w1]
    exact a1
  · rw [w2]
    exact (hg i).1

private theorem chn_at (n : ℕ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.arctan ((n + 1) * r) / (n + 1))
      (1 / (1 + ((n + 1) * r) ^ 2)) r := by
  have h := (((hasDerivAt_mul_const ((n : ℝ) + 1)).arctan).div_const ((n : ℝ) + 1) :
    HasDerivAt _ _ r)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [mul_comm r, mul_comm _ ((n : ℝ) + 1)] at h
  rwa [mul_one_div, div_div, mul_comm (1 + _), ← div_div, div_self hn] at h

private theorem chn_top : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The gradient vanishes almost everywhere on the zero set. -/
private theorem chn_zero (hΩ : Dm Ω) (u : VV Ω) (i : Fin 3) :
    ∀ᵐ x ∂𝓛 Ω, inc Ω u x = 0 → gr Ω u i x = 0 := by
  have hd : ∀ (n : ℕ) (r : ℝ), deriv (fun r : ℝ => Real.arctan ((n + 1) * r) / (n + 1)) r =
      1 / (1 + ((n + 1) * r) ^ 2) := fun n r => (chn_at n r).deriv
  obtain ⟨w, w1, w2⟩ := chn_lim hΩ
    (f := fun n r => Real.arctan ((n + 1) * r) / (n + 1)) (f0 := fun _ => 0)
    (f1 := fun r => if r = 0 then 1 else 0)
    (fun n => (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _)
    (fun n r => by
      rw [hd, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (((n : ℝ) + 1) * r)]) (by positivity))
    (fun n => by simp)
    (fun r => by
      refine squeeze_zero_norm (a := fun n : ℕ => Real.pi / 2 / ((n : ℝ) + 1)) (fun n => ?_)
        (chn_top.const_div_atTop _)
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
        (Real.arctan_lt_pi_div_two _).le⟩) hn.le)
    (fun r => by
      simp only [hd]
      split_ifs with h
      · simp [h]
      · refine Tendsto.const_div_atTop (tendsto_atTop_add_const_left _ _ ?_) _
        have h2 : (fun n : ℕ => (((n : ℝ) + 1) * r) ^ 2) = fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ 2 :=
          funext fun n => mul_pow _ _ _
        rw [h2]
        exact ((tendsto_pow_atTop two_ne_zero).comp chn_top).atTop_mul_const (by positivity)) u
  have hw : w = 0 := inc_inj hΩ.1 (by
    rw [map_zero]
    refine Lp.ext ?_
    filter_upwards [w1, Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x a b
    rw [a, b]
    rfl)
  have h0 : ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = 0 := by
    rw [hw, map_zero]
    exact Lp.coeFn_zero ℝ 2 (𝓛 Ω)
  filter_upwards [w2 i, h0] with x a b c
  rw [b, ite_eq_left c, one_mul] at a
  exact a.symm

/-- `C¹` functions with bounded derivative that agree with `f` on an interval. -/
private theorem chn_ext {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {c r R : ℝ} (hr : 0 < r) (hR : r < R) (hs : closedBall c R ⊆ U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∃ L, ∀ s, |deriv g s| ≤ L) ∧
      ∀ s ∈ ball c r, g s = f s ∧ deriv g s = deriv f s := by
  let b : ContDiffBump c := ⟨r, R, hr, hR⟩
  have ht : tsupport b ⊆ U := b.tsupport_eq.trans_subset hs
  have hg : ContDiff ℝ 1 fun s => b s * f s := by
    refine contDiff_of_contDiffOn_union_of_isOpen (s := U) (t := (tsupport b)ᶜ)
      (b.contDiff.contDiffOn.mul hf) ?_ ?_ hU (isClosed_tsupport b).isOpen_compl
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · exact eq_univ_of_forall fun y => (em (y ∈ tsupport b)).imp (fun h => ht h) id
  have hc : HasCompactSupport fun s => b s * f s := b.hasCompactSupport.mul_right
  refine ⟨_, hg, (hg.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv,
    fun s hs => ?_⟩
  have h : (fun s => b s * f s) =ᶠ[𝓝 s] f := by
    filter_upwards [isOpen_ball.mem_nhds hs] with y hy
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  exact ⟨h.eq_of_nhds, h.deriv_eq⟩

/-- Chain rule for a `C¹` function when the composition is known to be in `H¹(Ω)`. -/
private theorem chn_loc (hΩ : Dm Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u w : VV Ω}
    (h : ∀ᵐ x ∂𝓛 Ω, inc Ω w x = f (inc Ω u x)) (i : Fin 3) :
    ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = deriv f (inc Ω u x) * gr Ω u i x := by
  choose g hg hL he using fun n : ℕ => chn_ext isOpen_univ hf.contDiffOn (c := 0)
    (Nat.cast_add_one_pos (α := ℝ) n) (lt_add_one ((n : ℝ) + 1)) (subset_univ _)
  choose L hL using hL
  choose y hy1 hy2 using fun n => chn_c1 hΩ (hg n) (hL n) u
  filter_upwards [h, ae_all_iff.2 hy1, ae_all_iff.2 fun n => hy2 n i,
    ae_all_iff.2 fun n => chn_zero hΩ (w - y n) i,
    ae_all_iff.2 fun n => Lp.coeFn_sub (inc Ω w) (inc Ω (y n)),
    ae_all_iff.2 fun n => Lp.coeFn_sub (gr Ω w i) (gr Ω (y n) i)] with x h1 h2 h3 h4 h5 h6
  obtain ⟨n, hn⟩ := exists_nat_gt |inc Ω u x|
  obtain ⟨e1, e2⟩ := he n (inc Ω u x) (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith)
  have h7 := h4 n (by rw [map_sub, h5 n, Pi.sub_apply, h1, h2 n, e1, sub_self])
  rw [map_sub, PiLp.sub_apply, h6 n, Pi.sub_apply, h3 n, e2, sub_eq_zero] at h7
  exact h7

/-- Composition of a function with values in `[m, M]`, `0 < m`, with a function that is `C¹`
on the positive half line. -/
private theorem chn_pos (hΩ : Dm Ω) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0)) {u : VV Ω}
    (hu : Pb Ω (inc Ω u)) : ∃ w : VV Ω,
      (∀ᵐ x ∂𝓛 Ω, inc Ω w x = f (inc Ω u x)) ∧
      ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = deriv f (inc Ω u x) * gr Ω u i x := by
  obtain ⟨m, M, hm, hM⟩ := hu
  obtain ⟨g, hg, ⟨L, hL⟩, he⟩ := chn_ext isOpen_Ioi hf (c := (m + max m M) / 2)
    (r := (max m M - m) / 2 + m / 4) (R := (max m M - m) / 2 + m / 2)
    (by linarith [le_max_left m M]) (by linarith) (fun s hs => by
      rw [Real.closedBall_eq_Icc] at hs
      rw [mem_Ioi]
      linarith [hs.1])
  obtain ⟨w, w1, w2⟩ := chn_c1 hΩ hg hL u
  have hu' : ∀ᵐ x ∂𝓛 Ω, g (inc Ω u x) = f (inc Ω u x) ∧
      deriv g (inc Ω u x) = deriv f (inc Ω u x) := by
    filter_upwards [hM] with x hx
    refine he _ ?_
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hx.1], by linarith [hx.2, le_max_right m M]⟩
  refine ⟨w, ?_, fun i => ?_⟩
  · filter_upwards [w1, hu'] with x h1 h2
    rw [h1, h2.1]
  · filter_upwards [w2 i, hu'] with x h1 h2
    rw [h1, h2.2]

/-- The absolute value of an `H¹` function. -/
private theorem chn_abs (hΩ : Dm Ω) (u : VV Ω) : ∃ w : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω w x = |inc Ω u x|) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = inc Ω u x / |inc Ω u x| * gr Ω u i x := by
  have hp : ∀ (n : ℕ) (r : ℝ), 0 < r ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 := fun n r => by positivity
  have hd : ∀ (n : ℕ) (r : ℝ),
      deriv (fun r : ℝ => √(r ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1)) r =
        r / √(r ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := fun n r => by
    have h := ((((hasDerivAt_pow 2 r).add_const ((1 / ((n : ℝ) + 1)) ^ 2)).sqrt
      (hp n r).ne').sub_const (1 / ((n : ℝ) + 1))).deriv
    rw [h]
    field_simp
    simp
  have hl : ∀ r : ℝ, Tendsto (fun n : ℕ => √(r ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
      (𝓝 |r|) := fun r => by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_add (r ^ 2)
    simpa [Real.sqrt_sq_eq_abs] using h.sqrt
  refine chn_lim hΩ
    (f := fun n r => √(r ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1)) (f0 := fun r => |r|)
    (f1 := fun r => r / |r|)
    (fun n => (((contDiff_id.pow 2).add contDiff_const).sqrt fun r => (hp n r).ne').sub
      contDiff_const) (fun n r => ?_) (fun n => ?_) (fun r => ?_) (fun r => ?_) u
  · rw [hd, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (1 / ((n : ℝ) + 1))]))
      (Real.sqrt_nonneg _)
  · rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity), sub_self]
  · simpa using (hl r).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simp only [hd]
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · exact tendsto_const_nhds.div (hl r) (abs_ne_zero.2 h)

private theorem chn_max {a b r Z O V W : ℝ} (hab : a ≤ b) (h : Z = O + 1 / 2 * (V - W))
    (hO : O = (a + b) / 2) (hV : V = |r - a|) (hW : W = |r - b|) : Z = max a (min b r) := by
  rw [h, hO, hV, hW]
  rcases le_total r a with h1 | h1 <;> rcases le_total r b with h2 | h2
  · rw [min_eq_right h2, max_eq_left h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_left h2, max_eq_right hab, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h2, max_eq_right h1, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_left h2, max_eq_right hab, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

private theorem chn_sg {a b r G Z O V W : ℝ} (hab : a ≤ b) (h : Z = O + 1 / 2 * (V - W))
    (hO : O = 0) (hV : (r - a = 0 → G = 0) ∧ V = (r - a) / |r - a| * G)
    (hW : (r - b = 0 → G = 0) ∧ W = (r - b) / |r - b| * G) :
    Z = if a < r ∧ r < b then G else 0 := by
  obtain ⟨⟨ha, hV⟩, hb, hW⟩ := And.intro hV hW
  rw [h, hO, hV, hW, zero_add]
  rcases lt_trichotomy r a with h1 | h1 | h1
  · rw [ite_eq_right (fun h => h1.not_gt h.1), abs_of_neg (by linarith), abs_of_neg (by linarith),
      div_neg, div_neg, div_self (by linarith), div_self (by linarith)]
    ring
  · simp [ha (by linarith)]
  rcases lt_trichotomy r b with h2 | h2 | h2
  · rw [ite_eq_left ⟨h1, h2⟩, abs_of_pos (by linarith), abs_of_neg (by linarith), div_neg,
      div_self (by linarith), div_self (by linarith)]
    ring
  · simp [hb (by linarith)]
  · rw [ite_eq_right (fun h => h2.not_gt h.2), abs_of_pos (by linarith), abs_of_pos (by linarith),
      div_self (by linarith), div_self (by linarith)]
    ring

private theorem chn_lin {A B C W : HH Ω} (h : W = A + (1 / 2 : ℝ) • (B - C)) :
    ∀ᵐ x ∂𝓛 Ω, W x = A x + 1 / 2 * (B x - C x) := by
  rw [h]
  filter_upwards [Lp.coeFn_add A ((1 / 2 : ℝ) • (B - C)), Lp.coeFn_smul (1 / 2 : ℝ) (B - C),
    Lp.coeFn_sub B C] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, smul_eq_mul]

private theorem chn_lab {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : V →L[ℝ] H) (o v w : V) :
    T (o + (1 / 2 : ℝ) • (v - w)) = T o + (1 / 2 : ℝ) • (T v - T w) := by
  rw [map_add, map_smul, map_sub]

private theorem chn_lc (o v w : VV Ω) : ∃ z : VV Ω,
    inc Ω z = inc Ω o + (1 / 2 : ℝ) • (inc Ω v - inc Ω w) ∧
    ∀ i, gr Ω z i = gr Ω o i + (1 / 2 : ℝ) • (gr Ω v i - gr Ω w i) :=
  ⟨o + (1 / 2 : ℝ) • (v - w), chn_lab (inc Ω) o v w, fun i =>
    congrArg (fun K : KK Ω => K i) (chn_lab (gr Ω) o v w)⟩

private theorem chn_sc (hΩ : Dm Ω) (u : VV Ω) (c : ℝ) : ∃ v : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω v x = inc Ω u x - c) ∧ gr Ω v = gr Ω u := by
  obtain ⟨o, o1, o2⟩ := cst_ex hΩ c
  refine ⟨u - o, ?_, by rw [map_sub, o2, sub_zero]⟩
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (inc Ω u) (inc Ω o), o1] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

private theorem chn_abs_sub (hΩ : Dm Ω) (u : VV Ω) (c : ℝ) : ∃ w : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω w x = |inc Ω u x - c|) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, (inc Ω u x - c = 0 → gr Ω u i x = 0) ∧
      gr Ω w i x = (inc Ω u x - c) / |inc Ω u x - c| * gr Ω u i x := by
  obtain ⟨v, hi, hg⟩ := chn_sc hΩ u c
  obtain ⟨w, w1, w2⟩ := chn_abs hΩ v
  have h0 := chn_zero hΩ v
  rw [hg] at w2 h0
  refine ⟨w, ?_, fun i => ?_⟩
  · filter_upwards [w1, hi] with x h1 h2
    rw [h1, h2]
  · filter_upwards [w2 i, hi, h0 i] with x h1 h2 h3
    exact ⟨fun h => h3 (h2.trans h),
      h1.trans (congrArg (fun s => s / |s| * gr Ω u i x) h2)⟩

/-- Truncation of `H¹` functions. -/
private theorem chn_clamp (hΩ : Dm Ω) {a b : ℝ} (hab : a ≤ b) (u : VV Ω) : ∃ w : VV Ω,
    (∀ᵐ x ∂𝓛 Ω, inc Ω w x = max a (min b (inc Ω u x))) ∧
    ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x =
      if a < inc Ω u x ∧ inc Ω u x < b then gr Ω u i x else 0 := by
  obtain ⟨o, o1, o2⟩ := cst_ex hΩ ((a + b) / 2)
  choose y y1 y2 using chn_abs_sub hΩ u
  obtain ⟨z, z1, z2⟩ := chn_lc o (y a) (y b)
  refine ⟨z, ?_, fun i => ?_⟩
  · filter_upwards [chn_lin z1, o1, y1 a, y1 b] with x h1 h4 h5 h6
    exact chn_max hab h1 h4 h5 h6
  · have h0 : ∀ᵐ x ∂𝓛 Ω, gr Ω o i x = 0 := by
      rw [o2]
      exact Lp.coeFn_zero ℝ 2 (𝓛 Ω)
    filter_upwards [chn_lin (z2 i), h0, y2 a i, y2 b i] with x h1 h4 h5 h6
    exact chn_sg hab h1 h4 h5 h6

end

/-! ### Poincaré inequality and smoothing operators -/

section

variable {Ω : Set (Sp 3)} {p : Par}

section Abs

variable {H V K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {ι : V →L[ℝ] H} {G : V →L[ℝ] K}

/-- Lax–Milgram for `u - ε Δ u = f`. -/
private theorem pkr_lm (h : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : H →L[ℝ] V, ∀ f v, ⟪ι (L f), ι v⟫ + ε * ⟪G (L f), G v⟫ = ⟪f, ι v⟫ := by
  set B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).bilinearComp ι ι + ε • (innerSL ℝ).bilinearComp G G
  have hB : ∀ u v, B u v = ⟪ι u, ι v⟫ + ε * ⟪G u, G v⟫ := fun u v => rfl
  have hc : IsCoercive B := by
    refine ⟨min 1 ε, lt_min one_pos hε, fun u => ?_⟩
    rw [hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq, h, mul_add]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  refine ⟨(hc.continuousLinearEquivOfBilin.symm : V →L[ℝ] V).comp ι.adjoint, fun f v => ?_⟩
  rw [← hB, ← hc.continuousLinearEquivOfBilin_apply]
  simp [ContinuousLinearMap.adjoint_inner_left]

private theorem pkr_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! h1
  nlinarith

omit [CompleteSpace H] [CompleteSpace V] in
/-- Properties of the resolvent. -/
private theorem pkr_res {ε : ℝ} (hε : 0 < ε) {L : H →L[ℝ] V}
    (hL : ∀ f v, ⟪ι (L f), ι v⟫ + ε * ⟪G (L f), G v⟫ = ⟪f, ι v⟫) :
    (∀ f g, ⟪ι (L f), g⟫ = ⟪f, ι (L g)⟫) ∧ (∀ f, ‖ι (L f)‖ ≤ ‖f‖) ∧
    (∀ v, ‖G (L (ι v))‖ ≤ ‖G v‖) ∧ (∀ v, ‖ι (L (ι v)) - ι v‖ ^ 2 ≤ ε * ‖G v‖ ^ 2) ∧
    ∀ f ζ, ⟪ε⁻¹ • (f - ι (L f)), ι ζ⟫ = ⟪G (L f), G ζ⟫ := by
  have h1 : ∀ v, ‖ι (L (ι v)) - ι v‖ ^ 2 + ε * ‖G (L (ι v))‖ ^ 2 =
      ε * ⟪G (L (ι v)), G v⟫ := fun v => by
    have := hL (ι v) (L (ι v) - v)
    rw [map_sub, map_sub, inner_sub_right (G _), real_inner_self_eq_norm_sq] at this
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    linarith
  have h2 : ∀ v, ‖G (L (ι v))‖ ≤ ‖G v‖ := fun v => by
    refine pkr_sq (norm_nonneg _) (le_of_mul_le_mul_left ?_ hε)
    have h3 := mul_le_mul_of_nonneg_left (real_inner_le_norm (G (L (ι v))) (G v)) hε.le
    linarith [h1 v, sq_nonneg ‖ι (L (ι v)) - ι v‖, mul_comm ‖G v‖ ‖G (L (ι v))‖]
  refine ⟨fun f g => ?_, fun f => ?_, h2, fun v => ?_, fun f ζ => ?_⟩
  · rw [← hL f (L g), real_inner_comm, ← hL g (L f), real_inner_comm, real_inner_comm (G (L f))]
  · refine pkr_sq (norm_nonneg _) ?_
    have h3 := hL f (L f)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
    linarith [real_inner_le_norm f (ι (L f)), mul_nonneg hε.le (sq_nonneg ‖G (L f)‖)]
  · have h3 := mul_le_mul_of_nonneg_left ((real_inner_le_norm (G (L (ι v))) (G v)).trans
      (mul_le_mul_of_nonneg_right (h2 v) (norm_nonneg _))) hε.le
    rw [← sq] at h3
    linarith [h1 v, mul_nonneg hε.le (sq_nonneg ‖G (L (ι v))‖)]
  · rw [real_inner_smul_left, inner_sub_left, ← hL f ζ, add_sub_cancel_left,
      inv_mul_cancel_left₀ hε.ne']

omit [CompleteSpace H] [CompleteSpace V] in
/-- Strong convergence of contractions from convergence on a dense range. -/
private theorem pkr_lim (hd : DenseRange ι) {R : ℕ → H →L[ℝ] H} (h1 : ∀ n f, ‖R n f‖ ≤ ‖f‖)
    (h2 : ∀ n v, ‖R n (ι v) - ι v‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * ‖G v‖ ^ 2) (f : H) :
    Tendsto (fun n => R n f) atTop (𝓝 f) := by
  have h3 : ∀ v, Tendsto (fun n => R n (ι v)) atTop (𝓝 (ι v)) := fun v => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1) * ‖G v‖ ^ 2)) atTop (𝓝 0) := by
      have h5 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖G v‖ ^ 2)).sqrt
      rwa [zero_mul, Real.sqrt_zero] at h5
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (h2 n v)) h4
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨v, hv⟩ := hd.exists_dist_lt f (ε := δ / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h3 v) (δ / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h5 : dist (R n f) (R n (ι v)) ≤ dist f (ι v) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h1 n _
  linarith [dist_triangle4 (R n f) (R n (ι v)) (ι v) f, hN n hn, dist_comm f (ι v)]

omit [CompleteSpace H] [CompleteSpace V] in
private theorem pkr_bd (L : H →L[ℝ] V) {ε : ℝ} (hε : 0 < ε) (h : ∀ f, ‖ι (L f)‖ ≤ ‖f‖) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f, ‖L f‖ ≤ A * ‖f‖ ∧ ‖ε⁻¹ • (f - ι (L f))‖ ≤ ε⁻¹ * 2 * ‖f‖ := by
  refine ⟨‖L‖, norm_nonneg _, fun f => ⟨L.le_opNorm f, ?_⟩⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [h f])) (by positivity)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [InnerProductSpace ℝ K] in
private theorem pkr_eq {u v : H} {ε : ℝ} {x : K} (h : ‖u - v‖ ^ 2 ≤ ε * ‖x‖ ^ 2) (hx : x = 0) :
    u = v := by
  rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

omit [CompleteSpace H] [CompleteSpace V] in
/-- Poincaré inequality from compactness. -/
private theorem pkr_abs (hn : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2)
    (hs : ∀ v : ℕ → V, (∀ n, ‖v n‖ ≤ 1) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : V,
      Tendsto (fun n => ι (v (φ n))) atTop (𝓝 (ι z)) ∧
      ∀ w, Tendsto (fun n => ⟪G (v (φ n)), w⟫) atTop (𝓝 ⟪G z, w⟫)) (E : Set V)
    (hk : ∀ z, G z = 0 → (∀ e ∈ E, ⟪ι z, ι e⟫ = 0) → ι z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V) (m : ℝ), 0 ≤ m → (∀ e ∈ E, |⟪ι u, ι e⟫| ≤ m) →
      ‖ι u‖ ≤ C * (‖G u‖ + m) := by
  by_contra! H
  choose u m hm he hu using fun n : ℕ => H (n + 1) (by positivity)
  have hle : ∀ n, ‖ι (u n)‖ ≤ ‖u n‖ := fun n => pow_le_pow_iff_left₀ (norm_nonneg _)
    (norm_nonneg _) two_ne_zero |>.1 (by linarith [hn (u n), sq_nonneg ‖G (u n)‖])
  have h0 : ∀ n, 0 < ‖u n‖ := fun n => (hle n).trans_lt' ((hu n).trans_le' (by
    have := hm n
    positivity))
  set v : ℕ → V := fun n => ‖u n‖⁻¹ • u n with hv
  have hv1 : ∀ n, ‖v n‖ = 1 := fun n => by
    simp only [hv, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (h0 n).ne'
  have hv2 : ∀ n : ℕ, ‖G (v n)‖ + ‖u n‖⁻¹ * m n ≤ 1 / (n + 1) := fun n => by
    have e : ‖G (v n)‖ = ‖u n‖⁻¹ * ‖G (u n)‖ := by
      simp only [hv, map_smul, norm_smul, norm_inv, norm_norm]
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [e, ← mul_add, le_div_iff₀ hn, mul_assoc, inv_mul_le_iff₀ (h0 n), mul_one, mul_comm]
    exact (hu n).le.trans (hle n)
  obtain ⟨φ, hφ, z, h2, h⟩ := hs v fun n => (hv1 n).le
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have h3 : Tendsto (fun n => G (v (φ n))) atTop (𝓝 0) := squeeze_zero_norm (fun n =>
    (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hm _))).trans
      (hv2 (φ n))) hl
  have h5 : G z = 0 := ext_inner_right ℝ fun w =>
    tendsto_nhds_unique (h w) (h3.inner tendsto_const_nhds)
  have h6 : ι z = 0 := hk z h5 fun e e1 => by
    refine tendsto_nhds_unique (h2.inner tendsto_const_nhds) (squeeze_zero_norm (fun n => ?_) hl)
    refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg _)).trans (hv2 (φ n)))
    simp only [hv, map_smul]
    rw [real_inner_smul_left, norm_mul, norm_inv, norm_norm]
    exact mul_le_mul_of_nonneg_left (he _ e e1) (inv_nonneg.2 (norm_nonneg _))
  have h8 := (h2.norm.pow 2).add (h3.norm.pow 2)
  simp only [← hn, hv1, h6] at h8
  simpa using tendsto_nhds_unique h8 tendsto_const_nhds

end Abs

section Gen

variable {d : ℕ} {Ω : Set (Sp d)}

private theorem pkr_gL {ε : ℝ} (hε : 0 < ε) : ∃ L : HH Ω →L[ℝ] VV Ω,
    (∀ f g, ⟪inc Ω (L f), g⟫ = ⟪f, inc Ω (L g)⟫) ∧ (∀ f, ‖inc Ω (L f)‖ ≤ ‖f‖) ∧
    (∀ v, ‖gr Ω (L (inc Ω v))‖ ≤ ‖gr Ω v‖) ∧
    (∀ v, ‖inc Ω (L (inc Ω v)) - inc Ω v‖ ^ 2 ≤ ε * ‖gr Ω v‖ ^ 2) ∧
    ∀ f ζ, ⟪ε⁻¹ • (f - inc Ω (L f)), inc Ω ζ⟫ = ⟪gr Ω (L f), gr Ω ζ⟫ := by
  have k1 := @pkr_lm (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
  obtain ⟨L, hL⟩ := k1 vv_nsq hε
  have k2 := @pkr_res (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ (inc Ω) (gr Ω) ε hε L
  exact ⟨L, k2 hL⟩

private theorem pkr_glim (hΩ : IsOpen Ω) {R : ℕ → HH Ω →L[ℝ] HH Ω} (h1 : ∀ n f, ‖R n f‖ ≤ ‖f‖)
    (h2 : ∀ (n : ℕ) v, ‖R n (inc Ω v) - inc Ω v‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * ‖gr Ω v‖ ^ 2)
    (f : HH Ω) : Tendsto (fun n => R n f) atTop (𝓝 f) := by
  have key := @pkr_lim (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ (inc Ω) (gr Ω)
  exact key (gel hΩ).dense h1 h2 f

private theorem pkr_geq {ε : ℝ} {R : HH Ω →L[ℝ] HH Ω}
    (h : ∀ v, ‖R (inc Ω v) - inc Ω v‖ ^ 2 ≤ ε * ‖gr Ω v‖ ^ 2) (u : VV Ω) (hu : gr Ω u = 0) :
    R (inc Ω u) = inc Ω u := by
  have key := @pkr_eq (HH Ω) (KK Ω) _ _ (R (inc Ω u)) (inc Ω u) ε (gr Ω u)
  exact key (h u) hu

private theorem pkr_gabs (hΩ : Dm Ω) (E : Set (VV Ω))
    (hk : ∀ z, gr Ω z = 0 → (∀ e ∈ E, ⟪inc Ω z, inc Ω e⟫ = 0) → inc Ω z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VV Ω) (m : ℝ), 0 ≤ m → (∀ e ∈ E, |⟪inc Ω u, inc Ω e⟫| ≤ m) →
      ‖inc Ω u‖ ≤ C * (‖gr Ω u‖ + m) := by
  have key := @pkr_abs (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ (inc Ω) (gr Ω)
  exact key vv_nsq
    (fun _ hv => (cpr_sub hΩ hv).imp fun _ h => ⟨h.1, h.2.imp fun _ h => h.2⟩) E hk

private theorem pkr_gbd (L : HH Ω →L[ℝ] VV Ω) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ f, ‖inc Ω (L f)‖ ≤ ‖f‖) : ∃ A : ℝ, 0 ≤ A ∧ ∀ f, ‖L f‖ ≤ A * ‖f‖ ∧
      ‖ε⁻¹ • (f - inc Ω (L f))‖ ≤ ε⁻¹ * 2 * ‖f‖ := by
  have key := @pkr_bd (HH Ω) (VV Ω) _ _ _ _ (inc Ω) L ε hε
  exact key h

private theorem pkr_gn (u : VV Ω) : ‖u‖ ≤ ‖inc Ω u‖ + ‖gr Ω u‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 (by
    rw [vv_nsq, add_sq]
    have := mul_nonneg (norm_nonneg (inc Ω u)) (norm_nonneg (gr Ω u))
    linarith)

end Gen

private theorem pkr_num {C D A B y f w : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (hw : 0 ≤ w) (hyf : y ≤ A * f) (hwf : w ≤ B * f)
    (hD : A * (A + B) ≤ D ^ 2) (hD0 : 0 ≤ D) : C * √(y * (y + w)) ≤ C * D * f := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hC
  calc y * (y + w) ≤ (A * f) * (A * f + B * f) := by gcongr
    _ = A * (A + B) * f ^ 2 := by ring
    _ ≤ D ^ 2 * f ^ 2 := by gcongr
    _ = (D * f) ^ 2 := by ring

private theorem pkr_sup (hΩ : Dm Ω) {ε : ℝ} (hε : 0 < ε) (L : HH Ω →L[ℝ] VV Ω)
    (h1 : ∀ f, ‖inc Ω (L f)‖ ≤ ‖f‖) (h2 : ∀ f, NL Ω (L f) (ε⁻¹ • (f - inc Ω (L f)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f, ∀ᵐ x ∂𝓛 Ω, |inc Ω (L f) x| ≤ M * ‖f‖ := by
  obtain ⟨C, hC, hs⟩ := sup_ag (.inr rfl) hΩ
  obtain ⟨D, hD, hr⟩ := h2_reg hΩ
  obtain ⟨A, hA, h4⟩ := pkr_gbd L hε h1
  set B := 3 * (D * (A + ε⁻¹ * 2))
  have hB : 0 ≤ B := by positivity
  refine ⟨C * √(A * (A + B)), by positivity, fun f => ?_⟩
  obtain ⟨w, hw, hw'⟩ := hr _ _ (h2 f)
  have h5 : ∑ i, ‖w i‖ ≤ B * ‖f‖ := by
    calc ∑ i, ‖w i‖ ≤ ∑ _i : Fin 3, D * ((A + ε⁻¹ * 2) * ‖f‖) := Finset.sum_le_sum fun i _ =>
          (hw' i).trans (mul_le_mul_of_nonneg_left (by linarith [h4 f]) hD)
      _ = B * ‖f‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, B]; ring
  filter_upwards [hs (L f) w hw] with x hx
  exact hx.trans (pkr_num hC hA (norm_nonneg _) (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => norm_nonneg _) (h4 f).1 h5
    (Real.sq_sqrt (by positivity)).ge (Real.sqrt_nonneg _))

private theorem pkr_clamp (t : ℝ) : 0 ≤ t * max (-1) (min 1 t) ∧
    (t * max (-1) (min 1 t) = 0 → t = 0) ∧ |max (-1) (min 1 t)| ≤ 1 := by
  refine ⟨?_, fun h => ?_, abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  · rcases le_total 0 t with h | h
    · exact mul_nonneg h (le_max_of_le_right (le_min zero_le_one h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (max_le (by norm_num) ((min_le_right _ _).trans h))
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · have h1 : min 1 t = 0 := by
        rcases max_choice (-1 : ℝ) (min 1 t) with h1 | h1 <;> rw [h1] at h
        · norm_num at h
        · exact h
      rcases min_choice 1 t with h2 | h2 <;> rw [h2] at h1
      · norm_num at h1
      · exact h1

/-- An element of the kernel of the gradient orthogonal to the bounded part of the kernel. -/
private theorem pkr_ker (hΩ : Dm Ω) {z : VV Ω} (hz : gr Ω z = 0)
    (h : ∀ e : VV Ω, gr Ω e = 0 → (∀ᵐ x ∂𝓛 Ω, |inc Ω e x| ≤ 1) →
      ⟪inc Ω z, inc Ω e⟫ = 0) : inc Ω z = 0 := by
  obtain ⟨e, he, he'⟩ := chn_clamp hΩ (a := -1) (b := 1) (by norm_num) z
  have h1 : gr Ω e = 0 := by
    ext i : 1
    refine Lp.ext ?_
    filter_upwards [he' i, Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x h1 h2
    have h3 : gr Ω z i x = 0 := by
      rw [hz]
      exact h2
    rw [h1, h3, ite_self]
    exact h2.symm
  have h2 := h e h1 (by
    filter_upwards [he] with x hx
    rw [hx]
    exact (pkr_clamp _).2.2)
  rw [hh_inner, integral_eq_zero_iff_of_nonneg_ae] at h2
  · refine Lp.ext ?_
    filter_upwards [he, h2, Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x h3 h4 h5
    rw [h5]
    refine (pkr_clamp _).2.1 ?_
    rw [← h3]
    exact h4
  · filter_upwards [he] with x hx
    rw [hx]
    exact (pkr_clamp _).1
  · exact cal_ii _ _

/-- Poincaré inequality modulo the kernel of the gradient; `Ω` need not be connected. -/
private theorem pkr (hΩ : Dm Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VV Ω) (m : ℝ), 0 ≤ m →
    (∀ e : VV Ω, gr Ω e = 0 → (∀ᵐ x ∂𝓛 Ω, |inc Ω e x| ≤ 1) →
      |⟪inc Ω u, inc Ω e⟫| ≤ m) → ‖inc Ω u‖ ≤ C * (‖gr Ω u‖ + m) := by
  obtain ⟨C, hC, h⟩ := pkr_gabs hΩ
    {e | gr Ω e = 0 ∧ ∀ᵐ x ∂𝓛 Ω, |inc Ω e x| ≤ 1}
    fun z hz h => pkr_ker hΩ hz fun e e1 e2 => h e ⟨e1, e2⟩
  exact ⟨C, hC, fun u m hm he => h u m hm fun e e1 => he e e1.1 e1.2⟩

/-- The norm is controlled by the gradient and the integral of the absolute value. -/
private theorem pkr1 (hΩ : Dm Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VV Ω,
    ‖u‖ ≤ C * (‖gr Ω u‖ + ∫ x in Ω, |inc Ω u x|) := by
  obtain ⟨C, hC, h⟩ := pkr hΩ
  have hf := conv_finite hΩ.2.1
  refine ⟨C + 1, by positivity, fun u => ?_⟩
  have hi : Integrable (fun x => |inc Ω u x|) (𝓛 Ω) :=
    ((Lp.memLp (inc Ω u)).integrable one_le_two).abs
  have h0 : 0 ≤ ∫ x in Ω, |inc Ω u x| := integral_nonneg fun _ => abs_nonneg _
  have h1 := h u _ h0 fun e _ he => by
    rw [hh_inner]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (cal_ii _ _).abs hi ?_)
    filter_upwards [he] with x hx
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h2 := pkr_gn u
  linarith

private theorem pkr_one (hΩ : Dm Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M : ℝ), Sm Ω R Rv M ∧
      ∀ v, ‖R (inc Ω v) - inc Ω v‖ ^ 2 ≤ ε * ‖gr Ω v‖ ^ 2 := by
  obtain ⟨L, a1, a2, a3, a4, a5⟩ := pkr_gL (Ω := Ω) hε
  obtain ⟨M, hM, hs⟩ := pkr_sup hΩ hε L a2 a5
  exact ⟨(inc Ω).comp L, L.comp (inc Ω), M, ⟨hM, a1, a2, fun _ => rfl, a3, hs, pkr_geq a4⟩, a4⟩

/-- Smoothing operators `(1 - ε Δ)⁻¹` with the Neumann condition. -/
private theorem sm_ex (hΩ : Dm Ω) : ∃ (R : ℕ → HH Ω →L[ℝ] HH Ω) (Rv : ℕ → VV Ω →L[ℝ] VV Ω)
    (M : ℕ → ℝ), (∀ n, Sm Ω (R n) (Rv n) (M n)) ∧
      ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u) := by
  choose R Rv M h1 h2 using fun n : ℕ => pkr_one hΩ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨R, Rv, M, h1, pkr_glim hΩ.1 (fun n => (h1 n).nrm) h2⟩

end

/-! ### Regularisation of the nonlinearity -/

section

variable {Ω : Set (Sp 3)} {p : Par}

private lemma bet_conv {b B : ℝ → ℝ} (hb : Monotone b) (hB : ∀ r, HasDerivAt B (b r) r)
    (a r : ℝ) : B a + b a * (r - a) ≤ B r := by
  have hc : Continuous B := continuous_iff_continuousAt.2 fun x => (hB x).continuousAt
  rcases lt_trichotomy a r with h | h | h
  · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope B b h hc.continuousOn fun x _ => hB x
    have h1 := hb hx.1.le
    rw [he, le_div_iff₀ (by linarith)] at h1
    linarith
  · subst h; simp
  · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope B b h hc.continuousOn fun x _ => hB x
    have h1 := hb hx.2.le
    rw [he, div_le_iff₀ (by linarith)] at h1
    linarith

private lemma bet_cont {b B : ℝ → ℝ} (hb : Monotone b) (hB : ∀ r, HasDerivAt B (b r) r) :
    Continuous b := by
  refine continuous_iff_continuousAt.2 fun r => Metric.continuousAt_iff.2 fun ε hε => ?_
  have h1 := (hasDerivAt_iff_isLittleO.1 (hB r)).def (show 0 < ε / 4 by linarith)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by linarith, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  rcases eq_or_ne s r with rfl | hne
  · simpa using hε
  have ht : 0 < |s - r| := abs_pos.2 (sub_ne_zero.2 hne)
  have h3 := @h2 s (by rw [Real.dist_eq]; linarith)
  have h4 := @h2 (s + (s - r)) (by
    rw [Real.dist_eq, show s + (s - r) - r = 2 * (s - r) by ring, abs_mul, abs_two]; linarith)
  rw [show s + (s - r) - r = 2 * (s - r) by ring] at h4
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_two] at h3 h4
  have h5 := bet_conv hb hB s (s + (s - r))
  have h6 : |b s - b r| * |s - r| = (b s - b r) * (s - r) := by
    rw [← abs_mul, abs_of_nonneg]
    rcases le_total r s with h | h
    · exact mul_nonneg (sub_nonneg.2 (hb h)) (sub_nonneg.2 h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hb h)) (sub_nonpos.2 h)
  have h7 : |b s - b r| * |s - r| ≤ 3 / 4 * ε * |s - r| := by
    rw [h6]
    linarith [(abs_le.1 h3).1, (abs_le.1 h4).2]
  exact (le_of_mul_le_mul_right h7 ht).trans_lt (by linarith)

private lemma bet_prim (hp : Asm p) (r : ℝ) :
    HasDerivAt (fun r => p.F r - p.F 0 + p.lam / 2 * r ^ 2) (p.b r) r := by
  have h := ((hp.Fd r).sub_const (p.F 0)).add (((hasDerivAt_id r).pow 2).const_mul (p.lam / 2))
  refine h.congr_deriv ?_
  simp; ring

private theorem b_cont (hp : Asm p) : Continuous p.b := bet_cont hp.bm (bet_prim hp)

/-- Steklov averages. -/
private lemma bet_smooth {g : ℝ → ℝ} (hg : UniformContinuous g) (hm : Monotone g) (h0 : g 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ b Bh : ℝ → ℝ, (∃ L, LipschitzWith L b) ∧ ContDiff ℝ 1 b ∧
      Monotone b ∧ b 0 = 0 ∧ Bh 0 = 0 ∧ (∀ r, HasDerivAt Bh (b r) r) ∧
      ∀ r, |b r - g r| ≤ δ := by
  obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1 hg (δ / 2) (by linarith)
  have hc := hg.continuous
  set e := η / 2 with he
  have he0 : 0 < e := by positivity
  have h2 : ∀ r, |g (r + e) - g r| ≤ δ / 2 := fun r => by
    have := @h1 (r + e) r (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he0]; linarith)
    exact (Real.dist_eq _ _ ▸ this).le
  set G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s with hG
  have hG' : ∀ x, HasDerivAt G (g x) x := fun x => hc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hs : ∀ r, g r ≤ (G (r + e) - G r) / e ∧ (G (r + e) - G r) / e ≤ g (r + e) := fun r => by
    have a1 := bet_conv hm hG' r (r + e)
    have a2 := bet_conv hm hG' (r + e) r
    rw [le_div_iff₀ he0, div_le_iff₀ he0]
    constructor <;> linarith
  set b : ℝ → ℝ := fun r => (G (r + e) - G r) / e - G e / e with hb
  have hb' : ∀ r, HasDerivAt b ((g (r + e) - g r) / e) r := fun r =>
    ((((hG' (r + e)).comp_add_const r e).sub (hG' r)).div_const e).sub_const _
  have hbd : deriv b = fun r => (g (r + e) - g r) / e := funext fun r => (hb' r).deriv
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb' x).continuousAt
  have hG0 : G 0 = 0 := by simp [hG]
  refine ⟨b, fun x => ∫ s in (0 : ℝ)..x, b s, ⟨(δ / 2 / e).toNNReal, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lipschitzWith_of_nnNorm_deriv_le (fun r => (hb' r).differentiableAt) fun r => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, hbd, Real.coe_toNNReal _ (by positivity),
      Real.norm_eq_abs, abs_div, abs_of_pos he0]
    exact div_le_div_of_nonneg_right (h2 r) he0.le
  · refine contDiff_one_iff_deriv.2 ⟨fun r => (hb' r).differentiableAt, ?_⟩
    rw [hbd]; fun_prop
  · refine monotone_of_deriv_nonneg (fun r => (hb' r).differentiableAt) fun r => ?_
    rw [hbd]
    exact div_nonneg (sub_nonneg.2 (hm (by linarith))) he0.le
  · simp [hb, hG0]
  · simp
  · exact fun x => hbc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  · intro r
    have a1 := hs r
    have a2 := hs 0
    have a3 := (abs_le.1 (h2 r)).2
    have a4 := (abs_le.1 (h2 0)).2
    simp only [zero_add, hG0, sub_zero, h0] at a2 a4
    rw [hb, abs_le]
    constructor <;> dsimp only <;> linarith

/-- Projection to `[u, v]`. -/
private noncomputable def bet_cl (u v r : ℝ) : ℝ := max u (min v r)

/-- The extension of `b` with slope `k` outside `[u, v]`. -/
private noncomputable def bet_g (b : ℝ → ℝ) (k u v r : ℝ) : ℝ :=
  b (bet_cl u v r) + k * (r - bet_cl u v r)

private lemma bet_cl_mem {u v : ℝ} (h : u ≤ v) (r : ℝ) : bet_cl u v r ∈ Icc u v :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma bet_cl_eq {u v r : ℝ} (h : r ∈ Icc u v) : bet_cl u v r = r := by
  rw [bet_cl, min_eq_right h.2, max_eq_right h.1]

private lemma bet_cl_lip (u v : ℝ) : LipschitzWith 1 (bet_cl u v) :=
  (LipschitzWith.id.const_min v).const_max u

private lemma bet_g_uc {b : ℝ → ℝ} (hb : Continuous b) (k : ℝ) {u v : ℝ} (h : u ≤ v) :
    UniformContinuous (bet_g b k u v) := by
  have h1 := (bet_cl_lip u v).uniformContinuous
  have h2 := (isCompact_Icc (a := u) (b := v)).uniformContinuousOn_of_continuous hb.continuousOn
  have h3 : UniformContinuous fun r => b (bet_cl u v r) := by
    rw [← uniformContinuousOn_univ] at h1 ⊢
    exact h2.comp h1 fun r _ => bet_cl_mem h r
  exact h3.add ((uniformContinuous_id.sub h1).const_smul k)

private lemma bet_g_mono {b : ℝ → ℝ} (hb : Monotone b) {k : ℝ} (hk : 0 ≤ k) (u v : ℝ) :
    Monotone (bet_g b k u v) := fun r s hrs => by
  have h1 : bet_cl u v r ≤ bet_cl u v s := max_le_max le_rfl (min_le_min le_rfl hrs)
  have h2 := (bet_cl_lip u v).dist_le_mul s r
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    NNReal.coe_one, one_mul] at h2
  exact add_le_add (hb h1) (mul_le_mul_of_nonneg_left (by linarith) hk)

/-- The primitive of a function that is affine between `a` and `r`. -/
private lemma bet_int {b B g : ℝ → ℝ} (hb : Continuous b) (hB : ∀ r, HasDerivAt B (b r) r)
    (hB0 : B 0 = 0) (hg : Continuous g) {k a r : ℝ} (h1 : ∀ x ∈ uIcc 0 a, g x = b x)
    (h2 : ∀ x ∈ uIcc a r, g x = b a + k * (x - a)) :
    ∫ s in (0 : ℝ)..r, g s = B a + b a * (r - a) + k * (r - a) ^ 2 / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 a)
    (hg.intervalIntegrable a r), intervalIntegral.integral_congr h1,
    intervalIntegral.integral_congr h2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB x) (hb.intervalIntegrable 0 a),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => b a * (x - a) + k * (x - a) ^ 2 / 2)]
  · rw [hB0]; ring
  · intro x _
    have h := (((hasDerivAt_id x).sub_const a).const_mul (b a)).add
      (((((hasDerivAt_id x).sub_const a).pow 2).const_mul k).div_const 2)
    refine h.congr_deriv ?_
    simp; ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Normal form of the extension and of its primitive. -/
private lemma bet_nf {b B : ℝ → ℝ} (hb : Continuous b) (hB : ∀ r, HasDerivAt B (b r) r)
    (hB0 : B 0 = 0) (k : ℝ) {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) (r : ℝ) :
    ∃ a ∈ Icc u v, (r ∈ Icc u v → a = r) ∧ bet_g b k u v r = b a + k * (r - a) ∧
      ∫ s in (0 : ℝ)..r, bet_g b k u v s = B a + b a * (r - a) + k * (r - a) ^ 2 / 2 ∧
      0 ≤ a * (r - a) ∧ (0 < r - a → a = v) ∧ (r - a < 0 → a = u) := by
  have huv := hu.trans hv
  have hc := (bet_g_uc hb k huv).continuous
  have h1 : ∀ x ∈ Icc u v, bet_g b k u v x = b x := fun x hx => by
    rw [bet_g, bet_cl_eq hx]; ring
  refine ⟨bet_cl u v r, bet_cl_mem huv r, bet_cl_eq, rfl, ?_⟩
  have h0 : (0 : ℝ) ∈ Icc u v := ⟨hu, hv⟩
  have key : ∀ a, a ∈ Icc u v → (∀ x ∈ uIcc a r, bet_g b k u v x = b a + k * (x - a)) →
      ∫ s in (0 : ℝ)..r, bet_g b k u v s = B a + b a * (r - a) + k * (r - a) ^ 2 / 2 :=
    fun a ha h => bet_int hb hB hB0 hc (fun x hx => h1 x (uIcc_subset_Icc h0 ha hx)) h
  rcases le_total r u with h | h
  · have e : ∀ x ≤ u, bet_cl u v x = u := fun x hx => max_eq_left ((min_le_right _ _).trans hx)
    rw [e r h]
    refine ⟨key u ⟨le_rfl, huv⟩ fun x hx => ?_, mul_nonneg_of_nonpos_of_nonpos hu (by linarith),
      fun h' => by linarith, fun _ => rfl⟩
    rw [uIcc_of_ge h] at hx
    rw [bet_g, e x hx.2]
  rcases le_total r v with h' | h'
  · rw [bet_cl_eq ⟨h, h'⟩]
    refine ⟨key r ⟨h, h'⟩ fun x hx => ?_, by simp, fun h => by linarith, fun h => by linarith⟩
    rw [uIcc_self, mem_singleton_iff] at hx
    rw [hx, h1 r ⟨h, h'⟩]; ring
  · have e : ∀ x, v ≤ x → bet_cl u v x = v := fun x hx => by
      rw [bet_cl, min_eq_left hx, max_eq_right huv]
    rw [e r h']
    refine ⟨key v ⟨huv, le_rfl⟩ fun x hx => ?_, mul_nonneg hv (by linarith),
      fun _ => rfl, fun h => by linarith⟩
    rw [uIcc_of_le h'] at hx
    rw [bet_g, e x hx.1]

/-- Points far away where the potential has a controlled slope. -/
private lemma bet_far (hp : Asm p) (n : ℝ) :
    (∃ v, n ≤ v ∧ -1 ≤ p.b v - p.lam * v) ∧ ∃ u, u ≤ -n ∧ p.b u - p.lam * u ≤ 1 := by
  have hc : Continuous p.F := continuous_iff_continuousAt.2 fun x => (hp.Fd x).continuousAt
  constructor
  · have h0 := hp.Fpos n
    have h1 := hp.Fpos (n + (p.F n + 1))
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope p.F _
      (show n < n + (p.F n + 1) by linarith) hc.continuousOn fun x _ => hp.Fd x
    refine ⟨x, hx.1.le, ?_⟩
    rw [he, le_div_iff₀ (by linarith)]
    linarith
  · have h0 := hp.Fpos (-n)
    have h1 := hp.Fpos (-n - (p.F (-n) + 1))
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope p.F _
      (show -n - (p.F (-n) + 1) < -n by linarith) hc.continuousOn fun x _ => hp.Fd x
    refine ⟨x, hx.2.le, ?_⟩
    rw [he, div_le_iff₀ (by linarith)]
    linarith

private lemma bet_sq (t : ℝ) : |t| - 2 ≤ -|t| + t ^ 2 / 2 := by
  rw [← sq_abs t]; nlinarith [sq_nonneg (|t| - 2)]

private lemma bet_sq2 {a r : ℝ} (h : 0 ≤ a * (r - a)) : (r - a) ^ 2 ≤ r ^ 2 := by
  nlinarith [sq_nonneg a]

/-- Bounds for the extension before smoothing; `W` is the potential of the extension. -/
private lemma bet_bd (hp : Asm p) {c : ℝ} (hc : 1 ≤ c)
    (hg : ∀ r, |p.b r| ≤ c * (1 + p.F r) ∧ |r| ≤ c * (1 + p.F r)) {u v : ℝ} (hu : u ≤ 0)
    (hv : 0 ≤ v) (hu' : p.b u - p.lam * u ≤ 1) (hv' : -1 ≤ p.b v - p.lam * v) (r : ℝ) {W : ℝ}
    (hW : W = (∫ s in (0 : ℝ)..r, bet_g p.b (p.lam + 1) u v s) - p.lam / 2 * r ^ 2 + p.F 0) :
    -2 ≤ W ∧ |r| ≤ (c + p.lam + 1) * (3 + W) ∧
      |bet_g p.b (p.lam + 1) u v r| ≤ (c + p.lam + 1) * (3 + W) ∧
      W ≤ p.F r + (p.lam + 1) / 2 * r ^ 2 := by
  have hl := hp.lam0
  have hbc := b_cont hp
  obtain ⟨a, -, -, h1, h2, h3, h4, h5⟩ := bet_nf hbc (bet_prim hp) (by simp) (p.lam + 1) hu hv r
  have h6 := bet_conv hp.bm (bet_prim hp) a r
  have h7 := bet_sq2 h3
  have h8 := bet_sq (r - a)
  obtain ⟨g1, g2⟩ := hg a
  have hF := hp.Fpos a
  rw [h2] at hW
  rw [h1]
  have h9 : -|r - a| ≤ (p.b a - p.lam * a) * (r - a) := by
    rcases lt_trichotomy (r - a) 0 with h | h | h
    · have ha := h5 h
      rw [ha] at h ⊢; rw [abs_of_neg h]; nlinarith
    · rw [h]; simp
    · have ha := h4 h
      rw [ha] at h ⊢; rw [abs_of_pos h]; nlinarith
  have hW2 : W = p.F a + (p.b a - p.lam * a) * (r - a) + (r - a) ^ 2 / 2 := by rw [hW]; ring
  have hW3 : p.F a + |r - a| ≤ W + 2 := by linarith
  have ht := abs_nonneg (r - a)
  have hm : (c + p.lam + 1) * (1 + p.F a + |r - a|) ≤ (c + p.lam + 1) * (3 + W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m1 : 0 ≤ (p.lam + 1) * (1 + p.F a) := by positivity
  have m2 : 0 ≤ c * |r - a| := by positivity
  have m3 : 0 ≤ p.lam * |r - a| := by positivity
  have m4 : |r - a| ≤ c * |r - a| := le_mul_of_one_le_left ht hc
  refine ⟨by linarith, le_trans ?_ hm, le_trans ?_ hm, ?_⟩
  · have := abs_add_le a (r - a)
    rw [add_sub_cancel] at this
    linarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ p.lam + 1 by linarith)]
    linarith
  · have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (p.lam + 1) / 2 by linarith)
    rw [hW]; linarith

private lemma bet_close {f g G H : ℝ → ℝ} {δ : ℝ} (hG : ∀ r, HasDerivAt G (g r) r)
    (hH : ∀ r, HasDerivAt H (f r) r) (h0 : G 0 = 0) (h1 : H 0 = 0) (h : ∀ r, |f r - g r| ≤ δ)
    (r : ℝ) : |H r - G r| ≤ δ * |r| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => H r - G r)
    (fun x _ => ((hH x).sub (hG x)).hasDerivWithinAt) (fun x _ => h x) (mem_univ 0) (mem_univ r)
  simpa [h0, h1] using this

private lemma bet_sc {C f0 δ r l F I J g b W0 K : ℝ} (hC : 1 ≤ C) (hl : l + 1 ≤ C) (hf : 0 < f0)
    (hδ : 0 < δ) (h1 : δ * (2 * C) ≤ 1) (h2 : δ ≤ f0) (hW : W0 = I - l / 2 * r ^ 2 + f0)
    (a1 : -2 ≤ W0) (a2 : |r| ≤ C * (3 + W0)) (a3 : |g| ≤ C * (3 + W0))
    (a4 : W0 ≤ F + (l + 1) / 2 * r ^ 2) (a5 : |J - I| ≤ δ * |r|) (a6 : |b - g| ≤ δ)
    (hK : K = 2 * (C + 1) + f0 + 3) :
    0 ≤ J - l / 2 * r ^ 2 + K ∧ |b| ≤ K * (1 + (J - l / 2 * r ^ 2 + K)) ∧
      |r| ≤ K * (1 + (J - l / 2 * r ^ 2 + K)) ∧
      J - l / 2 * r ^ 2 + K ≤ F + K * (1 + r ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 3 + W0 := ⟨_, rfl⟩
  rw [← hX] at a2 a3
  have hX1 : 1 ≤ X := by linarith
  have b1 : δ * |r| ≤ X / 2 := by
    have c1 := mul_le_mul_of_nonneg_left a2 hδ.le
    have c2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ X by linarith)
    linarith
  have b2 : X / 2 ≤ 1 + (J - l / 2 * r ^ 2 + K) := by linarith [(abs_le.1 a5).1]
  have b3 : (C + 1) * X ≤ K * (1 + (J - l / 2 * r ^ 2 + K)) := by
    have c1 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * (C + 1) by linarith)
    have c2 := mul_le_mul_of_nonneg_right (show 2 * (C + 1) ≤ K by linarith)
      (show 0 ≤ 1 + (J - l / 2 * r ^ 2 + K) by linarith)
    linarith
  have b4 : |b| ≤ δ + |g| := by linarith [abs_sub_abs_le_abs_sub b g]
  have b5 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hC hδ.le
    linarith
  have b6 : δ * |r| ≤ f0 * (1 + r ^ 2) := by
    refine mul_le_mul h2 ?_ (abs_nonneg r) hf.le
    rw [← sq_abs r]
    linarith [sq_nonneg (|r| - 1), sq_nonneg |r|]
  have b7 : 0 ≤ (K - f0 - (l + 1) / 2) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
  exact ⟨by linarith [(abs_le.1 a5).1], by linarith, by linarith, by linarith [(abs_le.1 a5).2]⟩

/-- One regularised nonlinearity. -/
private lemma bet_one (hp : Asm p) {c : ℝ} (hc : 1 ≤ c)
    (hg : ∀ r, |p.b r| ≤ c * (1 + p.F r) ∧ |r| ≤ c * (1 + p.F r)) {n δ : ℝ} (hn : 0 ≤ n)
    (hδ : 0 < δ) (h1 : δ * (2 * (c + p.lam + 1)) ≤ 1) (h2 : δ ≤ p.F 0) :
    ∃ b Bh : ℝ → ℝ, Rg p (2 * (c + p.lam + 2) + p.F 0 + 3) b Bh ∧ ∀ r, |r| ≤ n →
      |b r - p.b r| ≤ δ ∧ |Bh r - (p.F r - p.F 0 + p.lam / 2 * r ^ 2)| ≤ δ * |r| := by
  have hl := hp.lam0
  have hbc := b_cont hp
  obtain ⟨⟨v, hv, hv'⟩, u, hu, hu'⟩ := bet_far hp n
  have hu0 : u ≤ 0 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hnf := bet_nf hbc (bet_prim hp) (by simp) (p.lam + 1) hu0 hv0
  have hbd := fun r => bet_bd hp hc hg hu0 hv0 hu' hv' r rfl
  have huc := bet_g_uc hbc (p.lam + 1) (hu0.trans hv0)
  have hmo := bet_g_mono hp.bm (show 0 ≤ p.lam + 1 by linarith) u v
  have h0 : bet_g p.b (p.lam + 1) u v 0 = 0 := by
    rw [bet_g, bet_cl_eq ⟨hu0, hv0⟩, hp.b0]; simp
  obtain ⟨b, Bh, e1, e2, e3, e4, e5, e6, e7⟩ := bet_smooth huc hmo h0 hδ
  have hcl := bet_close (fun x => (huc.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt) e6
    (by simp) e5 e7
  generalize bet_g p.b (p.lam + 1) u v = g at *
  have hF := hp.Fpos 0
  have main : ∀ r, 0 ≤ Wp p (2 * (c + p.lam + 2) + p.F 0 + 3) Bh r ∧
      |b r| ≤ (2 * (c + p.lam + 2) + p.F 0 + 3) *
        (1 + Wp p (2 * (c + p.lam + 2) + p.F 0 + 3) Bh r) ∧
      |r| ≤ (2 * (c + p.lam + 2) + p.F 0 + 3) *
        (1 + Wp p (2 * (c + p.lam + 2) + p.F 0 + 3) Bh r) ∧
      Wp p (2 * (c + p.lam + 2) + p.F 0 + 3) Bh r ≤
        p.F r + (2 * (c + p.lam + 2) + p.F 0 + 3) * (1 + r ^ 2) := by
    intro r
    obtain ⟨a1, a2, a3, a4⟩ := hbd r
    exact bet_sc (by linarith) (by linarith) hF hδ h1 h2 rfl a1 a2 a3 a4 (hcl r) (e7 r) (by ring)
  refine ⟨b, Bh, ⟨e1, e2, e3, e4, e5, e6, fun r => (main r).1, fun r => (main r).2.1,
    fun r => (main r).2.2.1, fun r => (main r).2.2.2⟩, fun r hr => ?_⟩
  obtain ⟨a, -, a1, a2, a3, -⟩ := hnf r
  have ha := a1 ⟨by linarith [(abs_le.1 hr).1], by linarith [(abs_le.1 hr).2]⟩
  subst ha
  have b1 := e7 a
  have b2 := hcl a
  rw [a2] at b1
  rw [a3] at b2
  simp only [sub_self, mul_zero, add_zero] at b1 b2
  refine ⟨b1, ?_⟩
  simpa using b2

private theorem rg_ex (hp : Asm p) : ∃ c, 1 ≤ c ∧ ∃ b Bh : ℕ → ℝ → ℝ,
    (∀ n, Rg p c (b n) (Bh n)) ∧
    ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => b n (x n)) atTop (𝓝 (p.b y)) ∧
      Tendsto (fun n => Bh n (x n)) atTop (𝓝 (p.F y - p.F 0 + p.lam / 2 * y ^ 2)) := by
  obtain ⟨c0, hc0, hg0⟩ := hp.bgr
  have hl := hp.lam0
  have hF := hp.Fpos 0
  set c := max c0 1 with hcd
  have hc : 1 ≤ c := le_max_right _ _
  have hg : ∀ r, |p.b r| ≤ c * (1 + p.F r) ∧ |r| ≤ c * (1 + p.F r) := fun r => by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left c0 1)
      (show 0 ≤ 1 + p.F r by linarith [hp.Fpos r])
    exact ⟨(hg0 r).1.trans h1, (hg0 r).2.trans h1⟩
  set d := min (1 / (2 * (c + p.lam + 1))) (p.F 0) with hd
  have hd0 : 0 < d := lt_min (by positivity) hF
  have hdn : ∀ n : ℕ, 0 < d / (n + 1) ∧ d / (n + 1) ≤ d := fun n =>
    ⟨by positivity, div_le_self hd0.le (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hex := fun n : ℕ => bet_one hp hc hg (n.cast_nonneg (α := ℝ)) (hdn n).1
    ((mul_le_mul_of_nonneg_right ((hdn n).2.trans (min_le_left _ _)) (by positivity)).trans_eq
      (one_div_mul_cancel (by positivity))) ((hdn n).2.trans (min_le_right _ _))
  choose b Bh h1 h2 using hex
  refine ⟨_, ?_, b, Bh, h1, fun x y hx => ?_⟩
  · linarith
  have hlim : Tendsto (fun n : ℕ => d / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat d |>.comp (tendsto_add_atTop_nat 1) |>.congr
      fun n => by simp
  have hev : ∀ᶠ n : ℕ in atTop, |x n| ≤ n := by
    filter_upwards [hx.abs.eventually_le_const (lt_add_one |y|),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (|y| + 1)] with n a1 a2 using a1.trans a2
  have hBc : Continuous fun r => p.F r - p.F 0 + p.lam / 2 * r ^ 2 :=
    continuous_iff_continuousAt.2 fun r => (bet_prim hp r).continuousAt
  have aux : ∀ (f : ℕ → ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ), Continuous g → Tendsto e atTop (𝓝 0) →
      (∀ᶠ n in atTop, |f n - g (x n)| ≤ e n) → Tendsto f atTop (𝓝 (g y)) :=
    fun f g e hgc he h => by
      have := (squeeze_zero_norm' h he).add ((hgc.tendsto y).comp hx)
      simpa using this
  refine ⟨aux _ p.b _ (b_cont hp) hlim ?_,
    aux _ (fun r => p.F r - p.F 0 + p.lam / 2 * r ^ 2) _ hBc
      (by simpa using hlim.mul hx.abs) ?_⟩
  · filter_upwards [hev] with n hn using (h2 n _ hn).1
  · filter_upwards [hev] with n hn using (h2 n _ hn).2

end

/-! ### The nutrient step -/

section

/-- A strongly monotone Lipschitz map of a Hilbert space is onto. -/
private theorem sig_zar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E → E) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hm : ∀ u v, c * ‖u - v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫)
    (hl : ∀ u v, ‖A u - A v‖ ≤ L * ‖u - v‖) (g : E) : ∃ u, A u = g := by
  set D := L + c with hD
  have hD0 : 0 < D := by positivity
  set r := c / D ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hq : 0 ≤ 1 - r * c := by
    have : r * c ≤ 1 := by
      rw [hr, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    linarith
  have hq1 : √(1 - r * c) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have := mul_pos hr0 hc
    linarith
  have key : ContractingWith (Real.toNNReal √(1 - r * c)) fun u => u - r • (A u - g) := by
    refine ⟨by simpa using hq1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    have e : u - r • (A u - g) - (v - r • (A v - g)) = (u - v) - r • (A u - A v) := by module
    rw [e]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hq, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hr0.le, real_inner_comm]
    have h1 := hm u v
    have h2 : ‖A u - A v‖ ^ 2 ≤ D ^ 2 * ‖u - v‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((hl u v).trans ?_) 2
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : r ^ 2 * D ^ 2 = r * c := by rw [hr]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    rw [← mul_assoc, h3] at h5
    rw [mul_pow]
    linarith
  have h := key.fixedPoint_isFixedPt
  refine ⟨_, sub_eq_zero.1 ((smul_eq_zero.1 (sub_eq_self.1 h)).resolve_left hr0.ne')⟩

/-- Variational equations with a strongly monotone lower order term. -/
private theorem sig_abs {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (ι : V →L[ℝ] H) (G : V →L[ℝ] K)
    (hn : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2) (N : H → H) {a L τ : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hm : ∀ u v, a * ‖u - v‖ ^ 2 ≤ ⟪N u - N v, u - v⟫)
    (hl : ∀ u v, ‖N u - N v‖ ≤ L * ‖u - v‖) (g : H) :
    ∃ u, ∀ v, ⟪N (ι u), ι v⟫ + τ * ⟪G u, G v⟫ = ⟪g, ι v⟫ := by
  have hι : ∀ v, ‖ι v‖ ≤ ‖v‖ := fun v => abs_le_of_sq_le_sq' (by
    have := hn v; nlinarith [sq_nonneg ‖G v‖]) (norm_nonneg v) |>.2
  have hG : ∀ v, ‖G v‖ ≤ ‖v‖ := fun v => abs_le_of_sq_le_sq' (by
    have := hn v; nlinarith [sq_nonneg ‖ι v‖]) (norm_nonneg v) |>.2
  set A : V → V := fun u => (InnerProductSpace.toDual ℝ V).symm
    ((innerSL ℝ (N (ι u))).comp ι + τ • (innerSL ℝ (G u)).comp G) with hA
  have hA' : ∀ u v, ⟪A u, v⟫ = ⟪N (ι u), ι v⟫ + τ * ⟪G u, G v⟫ := fun u v => by
    rw [hA, InnerProductSpace.toDual_symm_apply]
    simp
  have hs : ∀ u v w, ⟪A u - A v, w⟫ = ⟪N (ι u) - N (ι v), ι w⟫ + τ * ⟪G (u - v), G w⟫ :=
    fun u v w => by
    rw [inner_sub_left, hA', hA', map_sub, inner_sub_left, inner_sub_left]
    ring
  obtain ⟨u, hu⟩ := sig_zar A (lt_min ha hτ) (add_nonneg hL hτ.le) (fun u v => by
    rw [hs, hn, real_inner_self_eq_norm_sq, map_sub ι]
    have h1 := hm (ι u) (ι v)
    have h2 := mul_le_mul_of_nonneg_right (min_le_left a τ) (sq_nonneg ‖ι u - ι v‖)
    have h3 := mul_le_mul_of_nonneg_right (min_le_right a τ) (sq_nonneg ‖G (u - v)‖)
    linarith) (fun u v => by
    rcases (norm_nonneg (A u - A v)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, ← real_inner_self_eq_norm_sq, hs, add_mul, add_mul]
    have h1 := (real_inner_le_norm (N (ι u) - N (ι v)) (ι (A u - A v))).trans
      (mul_le_mul ((hl _ _).trans (mul_le_mul_of_nonneg_left
        ((map_sub ι u v).symm ▸ hι (u - v)) hL)) (hι _) (norm_nonneg _) (by positivity))
    have h2 := (real_inner_le_norm (G (u - v)) (G (A u - A v))).trans
      (mul_le_mul (hG _) (hG _) (norm_nonneg _) (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
    rw [← mul_assoc] at h3
    exact add_le_add h1 h3) ((InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ g).comp ι))
  refine ⟨u, fun v => ?_⟩
  rw [← hA', hu, InnerProductSpace.toDual_symm_apply]
  simp

/-- Pointwise comparison with the truncation. -/
private theorem sig_clamp {k : ℝ → ℝ} {a α β y : ℝ} (hab : α ≤ β)
    (hm : ∀ r s, a * (r - s) ^ 2 ≤ (k r - k s) * (r - s)) (h1 : k α ≤ y) (h2 : y ≤ k β) (r : ℝ) :
    a * (r - max α (min β r)) ^ 2 ≤ (k r - y) * (r - max α (min β r)) := by
  rcases le_total r α with h | h
  · rw [min_eq_right (h.trans hab), max_eq_left h]
    nlinarith [hm r α, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  rcases le_total r β with h' | h'
  · rw [min_eq_right h', max_eq_right h]
    simp
  · rw [min_eq_left h', max_eq_right hab]
    nlinarith [hm r β, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h')]

/-- The upper bound of the nutrient is a supersolution. -/
private theorem sig_sup {m a b c s t : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 < b)
    (hc : c < 1) (hs : s ≤ m) (ht : -a ≤ t) :
    s + b * c ≤ (1 + b + t) * (m * (1 + 2 * a)) := by
  have h1 : (1 + b - a) * (m * (1 + 2 * a)) ≤ (1 + b + t) * (m * (1 + 2 * a)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 1 + b ≤ (1 + b - a) * (1 + 2 * a) := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 ha'), mul_nonneg ha hb.le]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ m)
  have h4 : b * c ≤ b * m := mul_le_mul_of_nonneg_left (by linarith) hb.le
  nlinarith

/-- Differences in `L²`. -/
private theorem sig_sub {Ω : Set (Sp 3)} (u v : HH Ω) :
    ∀ᵐ x ∂𝓛 Ω, (u - v : HH Ω) x = u x - v x := Lp.coeFn_sub u v

/-- Comparison of inner products. -/
private theorem sig_in {Ω : Set (Sp 3)} {a : ℝ} {u v : HH Ω}
    (h : ∀ᵐ x ∂𝓛 Ω, a * u x ^ 2 ≤ v x * u x) : a * ‖u‖ ^ 2 ≤ ⟪v, u⟫ := by
  have h1 : Integrable (fun x => u x * u x) (𝓛 Ω) :=
    (Lp.memLp u).integrable_mul (Lp.memLp u)
  have h2 : Integrable (fun x => v x * u x) (𝓛 Ω) :=
    (Lp.memLp v).integrable_mul (Lp.memLp u)
  rw [← real_inner_self_eq_norm_sq, hh_inner, hh_inner, ← integral_const_mul]
  refine integral_mono_ae (h1.const_mul a) h2 ?_
  filter_upwards [h] with x hx
  rwa [← sq]

/-- Superposition operators in `L²`. -/
private theorem sig_op {Ω : Set (Sp 3)} {k : Sp 3 → ℝ → ℝ} {a L : ℝ}
    (hk : ∀ u : HH Ω, MemLp (fun x => k x (u x)) 2 (𝓛 Ω))
    (hm : ∀ x r s, a * (r - s) ^ 2 ≤ (k x r - k x s) * (r - s))
    (hl : ∀ x r s, |k x r - k x s| ≤ L * |r - s|) (u v : HH Ω) :
    a * ‖u - v‖ ^ 2 ≤ ⟪(mk Ω fun x => k x (u x)) - mk Ω fun x => k x (v x), u - v⟫ ∧
      ‖(mk Ω fun x => k x (u x)) - mk Ω fun x => k x (v x)‖ ≤ L * ‖u - v‖ := by
  have h1 := sig_sub u v
  have h2 := mk_ae (hk u)
  have h3 := mk_ae (hk v)
  have h4 := sig_sub (mk Ω fun x => k x (u x)) (mk Ω fun x => k x (v x))
  constructor
  · refine sig_in ?_
    filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
    rw [h1, h4, h2, h3]
    exact hm x _ _
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
    rw [h1, h4, h2, h3]
    exact hl x _ _

/-- The truncation reduces the Dirichlet integral. -/
private theorem sig_gr {Ω : Set (Sp 3)} {u w : VV Ω} {P : Sp 3 → Prop} [DecidablePred P]
    (h : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = if P x then gr Ω u i x else 0) :
    0 ≤ ⟪gr Ω u, gr Ω (u - w)⟫ := by
  have h0 : ∀ i, gr Ω (u - w) i = gr Ω u i - gr Ω w i := fun i => by rw [map_sub]; rfl
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [hh_inner, h0]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h i, sig_sub (gr Ω u i) (gr Ω w i)] with x h1 h2
  rw [h2, h1]
  split_ifs
  · simp
  · simpa using mul_self_nonneg _

set_option maxHeartbeats 1000000 in
-- several steps in `L²` and `H¹`
/-- Semilinear Neumann problem with constant sub- and supersolutions. -/
private theorem sig_semi {Ω : Set (Sp 3)} (hΩ : Dm Ω) {k : Sp 3 → ℝ → ℝ} {a L τ : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hk : ∀ u : HH Ω, MemLp (fun x => k x (u x)) 2 (𝓛 Ω))
    (hm : ∀ x r s, a * (r - s) ^ 2 ≤ (k x r - k x s) * (r - s))
    (hl : ∀ x r s, |k x r - k x s| ≤ L * |r - s|) (g : HH Ω) {α β : ℝ} (hab : α ≤ β)
    (hα : ∀ᵐ x ∂𝓛 Ω, k x α ≤ g x) (hβ : ∀ᵐ x ∂𝓛 Ω, g x ≤ k x β) :
    ∃ u : VV Ω, (∀ v : VV Ω, ⟪mk Ω fun x => k x (inc Ω u x), inc Ω v⟫ +
      τ * ⟪gr Ω u, gr Ω v⟫ = ⟪g, inc Ω v⟫) ∧
      ∀ᵐ x ∂𝓛 Ω, α ≤ inc Ω u x ∧ inc Ω u x ≤ β := by
  have hn : ∀ v : VV Ω, ‖v‖ ^ 2 = ‖inc Ω v‖ ^ 2 + ‖gr Ω v‖ ^ 2 := fun v => vv_nsq v
  have h1 := fun u v : HH Ω => (sig_op hk hm hl u v).1
  have h2 := fun u v : HH Ω => (sig_op hk hm hl u v).2
  have key := @sig_abs (VV Ω) (HH Ω) (KK Ω) _ _ _ _ _ _ _ (inc Ω) (gr Ω)
  replace key := key (by with_reducible_and_instances exact hn)
    (fun u => mk Ω fun x => k x (u x)) ha hL hτ h1 h2 g
  obtain ⟨u, hu⟩ := key
  beta_reduce at hu
  refine ⟨u, by with_reducible_and_instances exact hu, ?_⟩
  obtain ⟨w, hw, hw'⟩ := chn_clamp hΩ hab u
  have e1 := sig_gr hw'
  have h0 : inc Ω (u - w) = inc Ω u - inc Ω w := map_sub _ _ _
  have e2 : ∀ᵐ x ∂𝓛 Ω, a * (inc Ω u - inc Ω w : HH Ω) x ^ 2 ≤
      ((mk Ω fun x => k x (inc Ω u x)) - g : HH Ω) x * (inc Ω u - inc Ω w : HH Ω) x := by
    filter_upwards [hw, sig_sub (inc Ω u) (inc Ω w), mk_ae (hk (inc Ω u)), hα, hβ,
      sig_sub (mk Ω fun x => k x (inc Ω u x)) g] with x h1 h2 h3 h4 h5 h6
    rw [h2, h6, h1, h3]
    exact sig_clamp hab (hm x) h4 h5 _
  replace e2 := sig_in e2
  have e3 : inc Ω u = inc Ω w := by
    have h1 := hu (u - w)
    rw [h0] at h1
    rw [inner_sub_left] at e2
    have h2 := mul_nonneg hτ.le e1
    have h3 : a * ‖inc Ω u - inc Ω w‖ ^ 2 ≤ 0 := by linarith
    have h4 := pow_eq_zero_iff two_ne_zero |>.1
      ((nonpos_of_mul_nonpos_right h3 ha).antisymm (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  rw [← e3] at hw
  filter_upwards [hw] with x hx
  rw [hx]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Products of bounded functions and functions in `L²`. -/
private theorem sig_bdd {Ω : Set (Sp 3)} {k : Sp 3 → ℝ} {c : ℝ}
    (h : AEStronglyMeasurable k (𝓛 Ω)) (hc : ∀ x, |k x| ≤ c) (u : HH Ω) :
    MemLp (fun x => k x * u x) 2 (𝓛 Ω) := by
  refine (Lp.memLp u).of_le_mul (c := c) (h.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

/-- The equation of the nutrient in divergence form. -/
private theorem sig_id {Ω : Set (Sp 3)} {p : Par} {τ : ℝ} {f s u : HH Ω}
    (hS : MemLp (fun x => -p.C * u x * p.h (f x) + p.B * (p.sB - u x)) 2 (𝓛 Ω))
    (hg : MemLp (fun x => s x + τ * p.B * p.sB) 2 (𝓛 Ω))
    (hk : MemLp (fun x => (1 + τ * p.B + τ * (p.C * p.h (f x))) * u x) 2 (𝓛 Ω)) :
    u - s - τ • Ss p Ω u f =
      (mk Ω fun x => (1 + τ * p.B + τ * (p.C * p.h (f x))) * u x) -
        mk Ω fun x => s x + τ * p.B * p.sB := by
  refine Lp.ext ?_
  filter_upwards [sig_sub (u - s) (τ • Ss p Ω u f), sig_sub u s,
    Lp.coeFn_smul τ (Ss p Ω u f), mk_ae hS, mk_ae hg, mk_ae hk,
    sig_sub (mk Ω fun x => (1 + τ * p.B + τ * (p.C * p.h (f x))) * u x)
      (mk Ω fun x => s x + τ * p.B * p.sB)] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h7, h2, h3, Pi.smul_apply, h5, h6, Ss, h4, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
-- several steps in `L²` and `H¹`
/-- The nutrient step. -/
private theorem sig_step {Ω : Set (Sp 3)} {p : Par} (hΩ : Dm Ω) (hp : Asm p) {H : ℝ}
    (hH : ∀ r, |p.h r| ≤ H) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ * (p.C * H) ≤ 1 / 2) {m : ℝ} (hm : 1 ≤ m) (f s : HH Ω)
    (hs : ∀ᵐ x ∂𝓛 Ω, 0 ≤ s x ∧ s x ≤ m) : ∃ u : VV Ω,
      (∀ v : VV Ω, ⟪inc Ω u - s, inc Ω v⟫ + τ * ⟪gr Ω u, gr Ω v⟫ =
        τ * ⟪Ss p Ω (inc Ω u) f, inc Ω v⟫) ∧
      ∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω u x ∧ inc Ω u x ≤ m * (1 + 2 * (τ * (p.C * H))) := by
  have hfin : IsFiniteMeasure (𝓛 Ω) := ⟨by simpa using hΩ.2.1.measure_lt_top⟩
  have hB := hp.hB
  have hC := hp.hC
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hB' : 0 < τ * p.B := mul_pos hτ hB
  set a0 := τ * (p.C * H) with ha0
  have ha00 : 0 ≤ a0 := by positivity
  have hh : ∀ r, |τ * (p.C * p.h r)| ≤ a0 := fun r => by
    rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hC, ha0]
    have := hH r
    gcongr
  have hms : AEStronglyMeasurable (fun x => p.h (f x)) (𝓛 Ω) :=
    hp.hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  have hg : MemLp (fun x => s x + τ * p.B * p.sB) 2 (𝓛 Ω) :=
    (Lp.memLp s).add (memLp_const _)
  have hms' : AEStronglyMeasurable (fun x => 1 + τ * p.B + τ * (p.C * p.h (f x)))
      (𝓛 Ω) := aestronglyMeasurable_const.add ((hms.const_mul _).const_mul _)
  have hk : ∀ u : HH Ω, MemLp (fun x => (1 + τ * p.B + τ * (p.C * p.h (f x))) * u x) 2
      (𝓛 Ω) := fun u => sig_bdd hms' (c := 1 + τ * p.B + a0) (fun x => by
    have := abs_le.1 (hh (f x))
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩) u
  obtain ⟨u, hu, hb⟩ := sig_semi hΩ (k := fun x r => (1 + τ * p.B + τ * (p.C * p.h (f x))) * r)
    (a := 1 / 2) (L := 1 + τ * p.B + a0) (by norm_num) (by positivity) hτ hk (fun x r t => by
      rw [← mul_sub, mul_assoc, ← sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith [(abs_le.1 (hh (f x))).1]) (fun x r t => by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
      have := abs_le.1 (hh (f x))
      constructor <;> linarith [this.1, this.2]) (mk Ω fun x => s x + τ * p.B * p.sB)
    (α := 0) (β := m * (1 + 2 * a0)) (by positivity) (by
      filter_upwards [mk_ae hg, hs] with x h1 h2
      rw [h1, mul_zero]
      have := hp.sB0.1
      have := h2.1
      positivity) (by
      filter_upwards [mk_ae hg, hs] with x h1 h2
      rw [h1]
      exact sig_sup hm ha00 hτ' hB' hp.sB0.2 h2.2 (abs_le.1 (hh (f x))).1)
  refine ⟨u, fun v => ?_, hb⟩
  have h1 : MemLp (fun x => -p.C * p.h (f x) * inc Ω u x) 2 (𝓛 Ω) :=
    sig_bdd (hms.const_mul _) (c := p.C * H) (fun x => by
      rw [abs_mul, abs_neg, abs_of_pos hC]
      exact mul_le_mul_of_nonneg_left (hH _) hC.le) _
  have h2 : MemLp (fun x => p.B * (p.sB - inc Ω u x)) 2 (𝓛 Ω) :=
    ((memLp_const p.sB).sub (Lp.memLp (inc Ω u))).const_mul _
  have hS : MemLp (fun x => -p.C * inc Ω u x * p.h (f x) + p.B * (p.sB - inc Ω u x)) 2
      (𝓛 Ω) := (h1.add h2).ae_eq (.of_forall fun x => by
    simp only [Pi.add_apply]
    ring)
  have e := sig_id hS hg (hk (inc Ω u))
  have h1 := hu v
  have h2 := congrArg (fun w => ⟪w, inc Ω v⟫) e
  simp only [inner_sub_left _ _ (inc Ω v), real_inner_smul_left] at h2
  rw [inner_sub_left]
  linarith

end

/-! ### The nonlinear resolvent of the heat equation -/

section

/-- The inverse of the primitive of `1 + r ^ q`, truncated above `M`. -/
private theorem thr_J {q M : ℝ} (hq : 2 ≤ q) (hM : 0 < M) : ∃ (J : ℝ → ℝ) (c : ℝ), 0 < c ∧
    ContDiff ℝ 1 J ∧ J 0 = 0 ∧ Function.Surjective J ∧
    (∀ r, |deriv J r| ≤ 1) ∧ (∀ r, 0 ≤ J r → J r ≤ M → (1 + J r ^ q) * deriv J r = 1) ∧
    (∀ r s, c * (r - s) ^ 2 ≤ (J r - J s) * (r - s)) ∧ ∀ r s, |J r - J s| ≤ 1 * |r - s| := by
  have hq0 : 0 ≤ q := by linarith
  set κ : ℝ → ℝ := fun r => 1 + (max 0 (min M r)) ^ q with hκ
  have hκc : Continuous κ :=
    continuous_const.add ((by fun_prop : Continuous fun r : ℝ => max 0 (min M r)).rpow_const
      fun _ => .inr hq0)
  have hκ1 : ∀ r, 1 ≤ κ r := fun r => by
    have : 0 ≤ (max 0 (min M r)) ^ q := Real.rpow_nonneg (le_max_left _ _) _
    simp only [hκ]
    linarith
  set D := 1 + M ^ q with hD
  have hD0 : 0 < D := by positivity
  have hκ2 : ∀ r, κ r ≤ D := fun r => by
    simp only [hκ, hD]
    gcongr
    exact max_le hM.le (min_le_left _ _)
  set K : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, κ t with hK
  have hKd : ∀ r, HasDerivAt K (κ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hκc.intervalIntegrable _ _)
      (hκc.stronglyMeasurableAtFilter _ _) hκc.continuousAt
  have m1 : Monotone fun r => K r - r := monotone_of_hasDerivAt_nonneg
    (fun r => (hKd r).sub (hasDerivAt_id r)) fun r => sub_nonneg.2 (hκ1 r)
  have m2 : Monotone fun r => D * r - K r := monotone_of_hasDerivAt_nonneg
    (fun r => ((hasDerivAt_id r).const_mul D).sub (hKd r)) fun r => by simpa using hκ2 r
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun r => (hKd r).continuousAt
  have hKm : StrictMono K := fun r s h => by
    have := m1 h.le
    simp only at this
    linarith
  have hKs : Function.Surjective K := by
    refine hKc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ tendsto_id
      filter_upwards [eventually_ge_atTop 0] with r hr
      have := m1 hr
      simp only [hK, intervalIntegral.integral_same] at this
      simp only [hK, id]
      linarith
    · refine tendsto_atBot_mono' _ ?_ tendsto_id
      filter_upwards [eventually_le_atBot 0] with r hr
      have := m1 hr
      simp only [hK, intervalIntegral.integral_same] at this
      simp only [hK, id]
      linarith
  set J : ℝ → ℝ := Function.surjInv hKs with hJ
  have hKJ : ∀ r, K (J r) = r := Function.surjInv_eq hKs
  have hJK : ∀ r, J (K r) = r := fun r => hKm.injective (hKJ _)
  have hb : ∀ r s, r ≤ s → 0 ≤ J s - J r ∧ J s - J r ≤ s - r ∧ s - r ≤ D * (J s - J r) := by
    intro r s h
    have h0 : J r ≤ J s := hKm.le_iff_le.1 (by rwa [hKJ, hKJ])
    have h1 := m1 h0
    have h2 := m2 h0
    simp only [hKJ] at h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hl : ∀ r s, |J r - J s| ≤ 1 * |r - s| := fun r s => by
    rw [one_mul]
    rcases le_total r s with h | h
    · have := hb r s h
      rw [abs_sub_comm, abs_sub_comm r, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2.1
    · have := hb s r h
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2.1
  have hJc : Continuous J := (LipschitzWith.of_dist_le_mul (K := 1) fun r s => by
    simpa [Real.dist_eq] using hl r s).continuous
  have hJd : ∀ r, HasDerivAt J (κ (J r))⁻¹ r := fun r =>
    (hKd (J r)).of_local_left_inverse hJc.continuousAt (by linarith [hκ1 (J r)])
      (.of_forall hKJ)
  have hJd' : deriv J = fun r => (κ (J r))⁻¹ := funext fun r => (hJd r).deriv
  refine ⟨J, D⁻¹, inv_pos.2 hD0, contDiff_one_iff_deriv.2 ⟨fun r => (hJd r).differentiableAt, ?_⟩,
    ?_, fun r => ⟨K r, hJK r⟩, fun r => ?_, fun r h1 h2 => ?_, fun r s => ?_, hl⟩
  · rw [hJd']
    exact (hκc.comp hJc).inv₀ fun r => by
      have := hκ1 (J r)
      simp only [Function.comp]
      linarith
  · have := hJK 0
    simpa [hK] using this
  · rw [hJd']
    have := hκ1 (J r)
    simp only
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ this
  · have h3 : κ (J r) = 1 + J r ^ q := by
      simp only [hκ]
      rw [min_eq_right h2, max_eq_right h1]
    rw [hJd', ← h3]
    exact mul_inv_cancel₀ (by linarith [hκ1 (J r)])
  · rw [inv_mul_le_iff₀ hD0]
    rcases le_total r s with h | h
    · have := hb r s h
      nlinarith [mul_le_mul_of_nonneg_right this.2.2 (sub_nonneg.2 h)]
    · have := hb s r h
      nlinarith [mul_le_mul_of_nonneg_right this.2.2 (sub_nonneg.2 h)]

set_option maxHeartbeats 1000000 in
-- integrals of products in `L²`
/-- The flux in the new variable. -/
private theorem thr_flux {Ω : Set (Sp 3)} {q : ℝ} {J : ℝ → ℝ} {u θ v : VV Ω}
    (h1 : ∀ᵐ x ∂𝓛 Ω, inc Ω θ x = J (inc Ω u x))
    (h2 : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω θ i x = deriv J (inc Ω u x) * gr Ω u i x)
    (h3 : ∀ᵐ x ∂𝓛 Ω, (1 + J (inc Ω u x) ^ q) * deriv J (inc Ω u x) = 1) :
    ∫ x in Ω, (1 + inc Ω θ x ^ q) * ∑ i, gr Ω θ i x * gr Ω v i x = ⟪gr Ω u, gr Ω v⟫ := by
  rw [PiLp.inner_apply]
  simp only [hh_inner]
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => gr Ω u i x * gr Ω v i x)
      (𝓛 Ω) := fun i _ => (Lp.memLp (gr Ω u i)).integrable_mul (Lp.memLp (gr Ω v i))
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae ?_
  filter_upwards [h1, h3, ae_all_iff.2 h2] with x h1 h3 h2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, h2, ← mul_assoc, ← mul_assoc, h3, one_mul]

set_option maxHeartbeats 1000000 in
-- several steps in `L²` and `H¹`
/-- The resolvent when the range is nonempty. -/
private theorem thr_main {Ω : Set (Sp 3)} (hΩ : Dm Ω) {q : ℝ} (hq : 2 ≤ q) {τ m M : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hmM : m ≤ M)
    (g : HH Ω) (hg : ∀ᵐ x ∂𝓛 Ω, m ≤ g x ∧ g x ≤ M) : ∃ θ : VV Ω,
      (∀ᵐ x ∂𝓛 Ω, m ≤ inc Ω θ x ∧ inc Ω θ x ≤ M) ∧
      ∀ v : VV Ω, ⟪inc Ω θ, inc Ω v⟫ +
        τ * ∫ x in Ω, (1 + inc Ω θ x ^ q) * ∑ i, gr Ω θ i x * gr Ω v i x = ⟪g, inc Ω v⟫ := by
  obtain ⟨J, c, hc, hJ1, hJ0, hJs, hJb, hJd, hJm, hJl⟩ := thr_J hq (hm.trans_le hmM)
  obtain ⟨α, rfl⟩ := hJs m
  obtain ⟨β, rfl⟩ := hJs M
  have hmono : ∀ r s, r ≤ s → J r ≤ J s := fun r s h => by
    rcases h.eq_or_lt with rfl | h
    · rfl
    have h1 := (mul_nonneg hc.le (sq_nonneg (s - r))).trans (hJm s r)
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 (sub_pos.2 h))
  have hk : ∀ u : HH Ω, MemLp (fun x => J (u x)) 2 (𝓛 Ω) := fun u =>
    (LipschitzWith.of_dist_le_mul (K := 1) fun r s => by
      simpa [Real.dist_eq] using hJl r s).comp_memLp hJ0 (Lp.memLp u)
  have hab : α ≤ β := by
    by_contra h
    have h1 := (hJm α β).trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hmM)
      (sub_nonneg.2 (not_le.1 h).le))
    have h2 := mul_pos hc (pow_pos (sub_pos.2 (not_le.1 h)) 2)
    linarith
  obtain ⟨u, hu, hub⟩ := sig_semi hΩ (k := fun _ => J) hc zero_le_one hτ hk (fun _ => hJm)
    (fun _ => hJl) g hab (hg.mono fun x h => h.1) (hg.mono fun x h => h.2)
  obtain ⟨θ, h1, h2⟩ := chn_c1 hΩ hJ1 hJb u
  have h3 : ∀ᵐ x ∂𝓛 Ω, J α ≤ inc Ω θ x ∧ inc Ω θ x ≤ J β := by
    filter_upwards [h1, hub] with x h1 h3
    rw [h1]
    exact ⟨hmono _ _ h3.1, hmono _ _ h3.2⟩
  refine ⟨θ, h3, fun v => ?_⟩
  have e1 : inc Ω θ = mk Ω fun x => J (inc Ω u x) := by
    refine Lp.ext ?_
    filter_upwards [h1, mk_ae (hk (inc Ω u))] with x h1 h2
    rw [h1, h2]
  have e2 := thr_flux (v := v) h1 h2 (by
    filter_upwards [h1, h3] with x h1 h3
    rw [h1] at h3
    exact hJd _ (hm.le.trans h3.1) h3.2)
  rw [e2, e1]
  exact hu v

/-- The nonlinear resolvent of the heat conduction step. -/
private theorem th_res {Ω : Set (Sp 3)} (hΩ : Dm Ω) {q : ℝ} (hq : 2 ≤ q) {τ m M : ℝ}
    (hτ : 0 < τ) (hm : 0 < m)
    (g : HH Ω) (hg : ∀ᵐ x ∂𝓛 Ω, m ≤ g x ∧ g x ≤ M) : ∃ θ : VV Ω,
      (∀ᵐ x ∂𝓛 Ω, m ≤ inc Ω θ x ∧ inc Ω θ x ≤ M) ∧
      ∀ v : VV Ω, ⟪inc Ω θ, inc Ω v⟫ +
        τ * ∫ x in Ω, (1 + inc Ω θ x ^ q) * ∑ i, gr Ω θ i x * gr Ω v i x = ⟪g, inc Ω v⟫ := by
  obtain ⟨θ, h1, h2⟩ := thr_main hΩ hq hτ hm (le_max_left m M) g
    (hg.mono fun x h => ⟨h.1, h.2.trans (le_max_right _ _)⟩)
  refine ⟨θ, ?_, h2⟩
  filter_upwards [h1, hg] with x h1 h3
  rwa [max_eq_right (h3.1.trans h3.2)] at h1

end

/-! ### The heat conduction step -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- Scalar identity for the squares of the gradients. -/
private theorem ths_sq {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) (y : ℝ) :
    (y / t) ^ 2 + 4 / q ^ 2 * (q / 2 * t ^ (q / 2 - 1) * y) ^ 2 = (1 + t ^ q) * y ^ 2 / t ^ 2 := by
  have h1 : t ^ q = t ^ 2 * (t ^ (q / 2 - 1)) ^ 2 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_natCast (t ^ (q / 2 - 1)) 2, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hq0 : q ≠ 0 := by linarith
  rw [h1]
  generalize t ^ (q / 2 - 1) = r
  field_simp
  ring

/-- Scalar identity for the flux. -/
private theorem ths_fl {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) (y : ℝ) :
    y / t + 2 / q * t ^ (q / 2) * (q / 2 * t ^ (q / 2 - 1) * y) = (1 + t ^ q) * y / t := by
  have h1 : t ^ q = t * (t ^ (q / 2) * t ^ (q / 2 - 1)) := by
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hq0 : q ≠ 0 := by linarith
  rw [h1]
  generalize t ^ (q / 2 - 1) = r
  generalize t ^ (q / 2) = w
  field_simp

/-- Scalar entropy inequality. -/
private theorem ths_lg {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    Real.log g ≤ Real.log t + (g - t) / t := by
  have h := Real.log_le_sub_one_of_pos (div_pos hg ht)
  rw [Real.log_div hg.ne' ht.ne'] at h
  have e : (g - t) / t = g / t - 1 := by field_simp
  linarith

/-- The logarithm of a function with values in `[m, M]` is bounded. -/
private theorem ths_lb {m M g : ℝ} (hm : 0 < m) (h : m ≤ g ∧ g ≤ M) :
    |Real.log g| ≤ |Real.log m| + |Real.log M| := by
  have h1 := Real.log_le_log hm h.1
  have h2 := Real.log_le_log (hm.trans_le h.1) h.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
  · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]

/-- The entropy inequality for functions on a finite measure space. -/
private theorem ths_ent {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {q τ m M C : ℝ} (hq : 2 ≤ q) (hm : 0 < m) {g t L Z X V : α → ℝ}
    {T l z x v : Fin 3 → α → ℝ} (hg : MemLp g 2 ν) (ht : MemLp t 2 ν) (hL : MemLp L 2 ν)
    (hZ : MemLp Z 2 ν) (hX : MemLp X 2 ν) (hV : MemLp V 2 ν) (hl : ∀ i, MemLp (l i) 2 ν)
    (hz : ∀ i, MemLp (z i) 2 ν) (hx : ∀ i, MemLp (x i) 2 ν)
    (bg : ∀ᵐ a ∂ν, m ≤ g a ∧ g a ≤ M) (bt : ∀ᵐ a ∂ν, m ≤ t a ∧ t a ≤ M)
    (bX : ∀ᵐ a ∂ν, |X a| ≤ C) (bx : ∀ i, ∀ᵐ a ∂ν, |x i a| ≤ C) (pX : ∀ᵐ a ∂ν, 0 ≤ X a)
    (eL : ∀ᵐ a ∂ν, L a = Real.log (t a)) (el : ∀ i, ∀ᵐ a ∂ν, l i a = T i a / t a)
    (eZ : ∀ᵐ a ∂ν, Z a = t a ^ (q / 2))
    (ez : ∀ i, ∀ᵐ a ∂ν, z i a = q / 2 * t a ^ (q / 2 - 1) * T i a)
    (eV : ∀ᵐ a ∂ν, V a = X a / t a)
    (ev : ∀ i, ∀ᵐ a ∂ν, v i a = x i a / t a - X a * T i a / t a ^ 2)
    (h : ∫ a, t a * V a ∂ν + τ * ∫ a, (1 + t a ^ q) * ∑ i, T i a * v i a ∂ν = ∫ a, g a * V a ∂ν) :
    (∫ a, Real.log (g a) * X a ∂ν) + τ * (∫ a, (∑ i, l i a ^ 2 + 4 / q ^ 2 * ∑ i, z i a ^ 2) * X a
      ∂ν) ≤ (∫ a, L a * X a ∂ν) + τ * ∫ a, ∑ i, (l i a + 2 / q * Z a * z i a) * x i a ∂ν := by
  have i1 : Integrable (fun a => (∑ i, l i a ^ 2 + 4 / q ^ 2 * ∑ i, z i a ^ 2) * X a) ν :=
    ((integrable_finsetSum _ fun i _ => (hl i).integrable_sq).add
      ((integrable_finsetSum _ fun i _ => (hz i).integrable_sq).const_mul _)).mul_bdd
      hX.aestronglyMeasurable bX
  have i2 : Integrable (fun a => ∑ i, (l i a + 2 / q * Z a * z i a) * x i a) ν := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.mul_bdd (c := C) (((hl i).integrable (by norm_num)).add ?_)
      (hx i).aestronglyMeasurable (bx i)
    have := (hZ.integrable_mul (hz i)).const_mul (2 / q)
    refine this.congr (.of_forall fun a => ?_)
    simp only [Pi.mul_apply]
    ring
  have i3 : Integrable (fun a => Real.log (g a) * X a) ν := by
    refine Integrable.bdd_mul (hX.integrable (by norm_num))
      (Real.measurable_log.comp_aemeasurable
        hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (c := |Real.log m| + |Real.log M|) ?_
    filter_upwards [bg] with a ha using ths_lb hm ha
  have i4 : Integrable (fun a => L a * X a) ν := hL.integrable_mul hX
  have i5 : Integrable (fun a => t a * V a) ν := ht.integrable_mul hV
  have i6 : Integrable (fun a => g a * V a) ν := hg.integrable_mul hV
  have e1 : ∫ a, (1 + t a ^ q) * ∑ i, T i a * v i a ∂ν =
      (∫ a, ∑ i, (l i a + 2 / q * Z a * z i a) * x i a ∂ν) -
        ∫ a, (∑ i, l i a ^ 2 + 4 / q ^ 2 * ∑ i, z i a ^ 2) * X a ∂ν := by
    rw [← integral_sub i2 i1]
    refine integral_congr_ae ?_
    filter_upwards [bt, eZ, ae_all_iff.2 el, ae_all_iff.2 ez, ae_all_iff.2 ev] with a h1 h2 h3 h4 h5
    have h0 : 0 < t a := hm.trans_le h1.1
    have k1 : ∑ i, l i a ^ 2 + 4 / q ^ 2 * ∑ i, z i a ^ 2 =
        ∑ i, (1 + t a ^ q) * T i a ^ 2 / t a ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h3, h4, ths_sq hq h0]
    rw [k1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, h3, h4, h5, ths_fl hq h0]
    field_simp
  have e2 : ∫ a, Real.log (g a) * X a ∂ν ≤ ∫ a, (L a * X a + (g a * V a - t a * V a)) ∂ν := by
    refine integral_mono_ae i3 (i4.add (i6.sub i5)) ?_
    filter_upwards [bg, bt, pX, eL, eV] with a h1 h2 h3 h4 h5
    have h0 : 0 < t a := hm.trans_le h2.1
    have := mul_le_mul_of_nonneg_right (ths_lg (hm.trans_le h1.1) h0) h3
    refine this.trans (le_of_eq ?_)
    rw [h4, h5]
    field_simp
  have e3 : ∫ a, (L a * X a + (g a * V a - t a * V a)) ∂ν =
      (∫ a, L a * X a ∂ν) + ((∫ a, g a * V a ∂ν) - ∫ a, t a * V a ∂ν) := by
    rw [← integral_sub i6 i5]
    exact integral_add i4 (i6.sub i5)
  rw [e1] at h
  rw [e3] at e2
  linarith

/-- Products of bounded functions and square integrable functions. -/
private theorem ths_bm {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f ν) (hb : ∀ᵐ a ∂ν, |f a| ≤ C) (hg : MemLp g 2 ν) :
    MemLp (fun a => f a * g a) 2 ν :=
  MemLp.mul (p := ⊤) (memLp_top_of_bound hf C hb) hg

set_option maxHeartbeats 1000000 in
-- many coercions of classes in `L²(Ω)`
/-- The quotient `ξ / θ`. -/
private theorem ths_quo (hΩ : Dm Ω) {θ ξ : VV Ω} (hθ : Pb Ω (inc Ω θ)) (hξ : Bd Ω ξ) :
    ∃ v : VV Ω, (∀ᵐ x ∂𝓛 Ω, inc Ω v x = inc Ω ξ x / inc Ω θ x) ∧
      ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω v i x =
        gr Ω ξ i x / inc Ω θ x - inc Ω ξ x * gr Ω θ i x / inc Ω θ x ^ 2 := by
  obtain ⟨m, M, hm, hb⟩ := id hθ
  obtain ⟨C, c1, c2⟩ := hξ
  have hf : ContDiffOn ℝ 1 (fun r : ℝ => r⁻¹) (Ioi 0) := fun r hr =>
    (contDiffAt_inv ℝ (ne_of_gt hr)).contDiffWithinAt
  obtain ⟨w, w1, w2⟩ := chn_pos hΩ hf hθ
  have w3 : ∀ᵐ x ∂𝓛 Ω, |inc Ω w x| ≤ m⁻¹ := by
    filter_upwards [w1, hb] with x h1 h2
    have := hm.trans_le h2.1
    rw [h1, abs_of_pos (inv_pos.2 this)]
    exact inv_anti₀ hm h2.1
  have m0 := ths_bm (Lp.aestronglyMeasurable (inc Ω ξ)) c1 (Lp.memLp (inc Ω w))
  have m1 : ∀ i, MemLp (fun x => inc Ω ξ x * gr Ω w i x + inc Ω w x * gr Ω ξ i x) 2
      (𝓛 Ω) := fun i =>
    (ths_bm (Lp.aestronglyMeasurable (inc Ω ξ)) c1 (Lp.memLp (gr Ω w i))).add
      (ths_bm (Lp.aestronglyMeasurable (inc Ω w)) w3 (Lp.memLp (gr Ω ξ i)))
  obtain ⟨v, v1, v2⟩ := vv_mul hΩ ξ w m0 m1
  refine ⟨v, ?_, fun i => ?_⟩
  · rw [v1]
    filter_upwards [mk_ae m0, w1] with x h1 h2
    rw [h1, h2, div_eq_mul_inv]
  · rw [v2 i]
    filter_upwards [mk_ae (m1 i), w1, w2 i, hb] with x h1 h2 h3 h4
    have := hm.trans_le h4.1
    rw [h1, h2, h3, deriv_inv]
    field_simp
    ring

/-- The components of a vanishing gradient vanish almost everywhere. -/
private theorem ths_gz {o : VV Ω} (h : gr Ω o = 0) (i : Fin 3) :
    ∀ᵐ x ∂𝓛 Ω, gr Ω o i x = 0 := by
  have h1 : gr Ω o i = 0 := by
    rw [h]
    rfl
  rw [h1]
  exact Lp.coeFn_zero ℝ 2 (𝓛 Ω)

set_option maxHeartbeats 1000000 in
-- many coercions of classes in `L²(Ω)`
private theorem th_step (hΩ : Dm Ω) (hp : Asm p) {τ : ℝ} (hτ : 0 < τ) (g : HH Ω) (hg : Pb Ω g) :
    ∃ θ l z : VV Ω, ThS p Ω τ g θ l z := by
  obtain ⟨m, M, hm, hb⟩ := hg
  obtain ⟨θ, t1, t2⟩ := th_res hΩ hp.q2 hτ hm g hb
  have hθ : Pb Ω (inc Ω θ) := ⟨m, M, hm, t1⟩
  have : IsFiniteMeasure (𝓛 Ω) :=
    isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  obtain ⟨l, l1, l2⟩ := chn_pos hΩ (f := Real.log)
    (fun r hr => (Real.contDiffAt_log.2 (ne_of_gt hr)).contDiffWithinAt) hθ
  obtain ⟨z, z1, z2⟩ := chn_pos hΩ (f := fun r => r ^ (p.q / 2))
    (fun r hr => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hr)).contDiffWithinAt) hθ
  have l3 : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω l i x = gr Ω θ i x / inc Ω θ x := fun i => by
    filter_upwards [l2 i] with x h1
    rw [h1, Real.deriv_log, div_eq_inv_mul]
  have z3 : ∀ i, ∀ᵐ x ∂𝓛 Ω,
      gr Ω z i x = p.q / 2 * (inc Ω θ x) ^ (p.q / 2 - 1) * gr Ω θ i x := fun i => by
    filter_upwards [z2 i, t1] with x h1 h2
    rw [h1, Real.deriv_rpow_const]
  refine ⟨θ, l, z, hθ, l1, l3, z1, z3, ?_, fun ξ hξ hξ0 => ?_⟩
  · obtain ⟨o, o1, o2⟩ := cst_ex hΩ 1
    have h := t2 o
    have e0 : ∫ x in Ω, (1 + inc Ω θ x ^ p.q) * ∑ i, gr Ω θ i x * gr Ω o i x = 0 := by
      have k : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω o i x = 0 := ths_gz o2
      rw [integral_eq_zero_of_ae]
      filter_upwards [ae_all_iff.2 k] with x hx
      simp [hx]
    rw [e0, mul_zero, add_zero, hh_inner, hh_inner] at h
    have k : ∀ f : HH Ω, ∫ x in Ω, f x * inc Ω o x = ∫ x in Ω, f x := fun f =>
      integral_congr_ae (o1.mono fun x hx => by simp only [hx, mul_one])
    rwa [k, k] at h
  · obtain ⟨v, v1, v2⟩ := ths_quo hΩ hθ hξ
    obtain ⟨C, c1, c2⟩ := hξ
    have h := t2 v
    rw [hh_inner, hh_inner] at h
    exact ths_ent hp.q2 hm (Lp.memLp g) (Lp.memLp (inc Ω θ)) (Lp.memLp (inc Ω l))
      (Lp.memLp (inc Ω z)) (Lp.memLp (inc Ω ξ)) (Lp.memLp (inc Ω v))
      (fun i => Lp.memLp (gr Ω l i)) (fun i => Lp.memLp (gr Ω z i)) (fun i => Lp.memLp (gr Ω ξ i))
      hb t1 c1 c2 hξ0 l1 l3 z1 z3 v1 v2 h

end

/-! ### Convexity of the energy and the chemical potential -/

section

variable {Ω : Set (Sp 3)} {p : Par}

private theorem phv_fin (hΩ : Dm Ω) : IsFiniteMeasure (𝓛 Ω) :=
  isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne

/-- Convexity of the primitive of a monotone function. -/
private theorem phv_conv {b Bh : ℝ → ℝ} (hm : Monotone b) (hd : ∀ r, HasDerivAt Bh (b r) r)
    (x y : ℝ) : Bh x - Bh y ≤ b x * (x - y) := by
  have hc : ConvexOn ℝ univ Bh := by
    refine Monotone.convexOn_univ_of_deriv (fun r => (hd r).differentiableAt) ?_
    rwa [funext fun r => (hd r).deriv]
  rcases lt_trichotomy x y with h | rfl | h
  · have := hc.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h (hd x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hc.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) h (hd x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

private theorem phv_nl {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ r, |b r| ≤ L * |r| ∧ |Bh r| ≤ L * r ^ 2 := by
  obtain ⟨L, hL⟩ := hb.lip
  refine ⟨L, L.2, fun r => ?_⟩
  have h1 : |b r| ≤ L * |r| := by
    have := hL.dist_le_mul r 0
    rwa [Real.dist_eq, Real.dist_eq, hb.z, sub_zero, sub_zero] at this
  have h2 := phv_conv hb.mono hb.dB r 0
  have h3 := phv_conv hb.mono hb.dB 0 r
  rw [hb.zB, sub_zero, sub_zero] at h2
  rw [hb.zB, hb.z, zero_mul, zero_sub, neg_nonpos] at h3
  refine ⟨h1, ?_⟩
  rw [abs_of_nonneg h3]
  calc Bh r ≤ |b r * r| := h2.trans (le_abs_self _)
    _ = |b r| * |r| := abs_mul _ _
    _ ≤ L * |r| * |r| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = L * r ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

private theorem phv_b {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (u : HH Ω) :
    MemLp (fun x => b (u x)) 2 (𝓛 Ω) := by
  obtain ⟨L, -, hL⟩ := phv_nl hb
  exact (Lp.memLp u).of_le_mul (hb.c1.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable u)) (.of_forall fun x => (hL (u x)).1)

private theorem phv_W (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (u : HH Ω) :
    Integrable (fun x => Wp p c Bh (u x)) (𝓛 Ω) := by
  have := phv_fin hΩ
  obtain ⟨L, -, hL⟩ := phv_nl hb
  have hc : Continuous Bh := continuous_iff_continuousAt.2 fun r => (hb.dB r).continuousAt
  have h2 : Integrable (fun x => u x ^ 2) (𝓛 Ω) := (Lp.memLp u).integrable_sq
  have h1 : Integrable (fun x => Bh (u x)) (𝓛 Ω) :=
    (h2.const_mul L).mono' (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (.of_forall fun x => (hL (u x)).2)
  exact (h1.sub (h2.const_mul _)).add (integrable_const c)

private theorem phv_L1 (hΩ : Dm Ω) (u : HH Ω) : Integrable (fun x => u x) (𝓛 Ω) :=
  have := phv_fin hΩ
  (Lp.memLp u).integrable one_le_two

/-- The temperature `tsn` is given by its formula and is nonnegative. -/
private theorem phv_t (hΩ : Dm Ω) {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ}
    (hR : Sm Ω R Rv M) {φm θ φ : VV Ω} (hθ : Pb Ω (inc Ω θ)) :
    ∀ᵐ x ∂𝓛 Ω, 0 < inc Ω θ x ∧ tsn Ω R θ φm φ x =
      inc Ω θ x * Real.exp (-(R (inc Ω φ - inc Ω φm) x)) := by
  have := phv_fin hΩ
  obtain ⟨m, K, hm, hK⟩ := hθ
  have h : MemLp (fun x => inc Ω θ x * Real.exp (-(R (inc Ω φ - inc Ω φm) x))) 2
      (𝓛 Ω) := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _).neg))
      (K * Real.exp (M * ‖inc Ω φ - inc Ω φm‖)) ?_
    filter_upwards [hK, hR.sup (inc Ω φ - inc Ω φm)] with x h1 h2
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_pos (hm.trans_le h1.1)]
    exact mul_le_mul h1.2 (Real.exp_le_exp.2 ((neg_le_abs _).trans h2)) (Real.exp_pos _).le
      ((hm.trans_le h1.1).le.trans h1.2)
  filter_upwards [mk_ae h, hK] with x h1 h2
  exact ⟨hm.trans_le h2.1, h1⟩

private theorem phv_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    ‖a‖ ^ 2 / 2 ≤ ‖b‖ ^ 2 / 2 + ⟪a, a - b⟫ := by
  have h1 := norm_sub_sq_real a b
  have h2 := sq_nonneg ‖a - b‖
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

private theorem phv_pt {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (hl : 0 ≤ p.lam)
    {x y t d : ℝ} (ht : 0 < t) : Wp p c Bh x + t * Real.exp (-d) ≤
      Wp p c Bh y + t + (b x - p.lam * y) * (x - y) - t * Real.exp (-d) * d := by
  have h1 := phv_conv hb.mono hb.dB x y
  have h2 : 0 ≤ p.lam / 2 * (x - y) ^ 2 := by positivity
  have h3 : Real.exp (-d) * (1 + d) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 ht.le
  unfold Wp
  linarith

private theorem phv_B {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (φm φ : VV Ω) :
    ∀ᵐ x ∂𝓛 Ω, ((mk Ω fun x => b (inc Ω φ x)) - p.lam • inc Ω φm : HH Ω) x =
      b (inc Ω φ x) - p.lam * inc Ω φm x := by
  filter_upwards [mk_ae (phv_b hb (inc Ω φ)), Lp.coeFn_sub (mk Ω fun x => b (inc Ω φ x))
    (p.lam • inc Ω φm), Lp.coeFn_smul p.lam (inc Ω φm)] with x h1 h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.smul_apply, smul_eq_mul]

private theorem phv_key (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (hl : 0 ≤ p.lam)
    {u v w r B t : HH Ω} (hB : ∀ᵐ x ∂𝓛 Ω, B x = b (u x) - p.lam * v x)
    (ht : ∀ᵐ x ∂𝓛 Ω, 0 < w x ∧ t x = w x * Real.exp (-r x)) :
    (∫ x in Ω, Wp p c Bh (u x)) + ∫ x in Ω, t x ≤
      (∫ x in Ω, Wp p c Bh (v x)) + (∫ x in Ω, w x) + ⟪B, u - v⟫ - ⟪t, r⟫ := by
  have hW := phv_W hΩ hb u
  have hWm := phv_W hΩ hb v
  have i1 : Integrable (fun x => Wp p c Bh (v x) + w x) (𝓛 Ω) :=
    hWm.add (phv_L1 hΩ w)
  have i2 := cal_ii B (u - v)
  have i3 := cal_ii t r
  have i4 : Integrable (fun x => Wp p c Bh (v x) + w x + B x * (u - v) x)
      (𝓛 Ω) := i1.add i2
  rw [hh_inner, hh_inner, ← integral_add hW (phv_L1 hΩ t),
    ← integral_add hWm (phv_L1 hΩ w), ← integral_add i1 i2, ← integral_sub i4 i3]
  refine integral_mono_ae (hW.add (phv_L1 hΩ t)) (i4.sub i3) ?_
  filter_upwards [hB, ht, Lp.coeFn_sub u v] with x h1 h2 h3
  have := phv_pt (x := u x) (y := v x) (d := r x) hb hl h2.1
  simpa only [h1, h2.2, h3, Pi.sub_apply] using this

private theorem phv_sc1 {g g' G W W' T H i B r : ℝ} (h0 : i = G + (B - r))
    (hg : g ≤ g' + G) (h : W + T ≤ W' + H + B - r) : g + W + T ≤ g' + W' + H + i := by
  linarith

/-- Convexity inequality for the energy, including the internal energy at constant entropy. -/
private theorem phi_cvx (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (hl : 0 ≤ p.lam)
    {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) {φm θ φ μ : VV Ω}
    (hθ : Pb Ω (inc Ω θ)) (h : Mu p Ω b R φm θ φ μ) :
    Eph p Ω c Bh φ + ∫ x in Ω, tsn Ω R θ φm φ x ≤
      Eph p Ω c Bh φm + (∫ x in Ω, inc Ω θ x) + ⟪inc Ω μ, inc Ω φ - inc Ω φm⟫ := by
  have h0 := h (φ - φm)
  rw [map_sub, map_sub, inner_sub_left, hR.sym] at h0
  have hg := phv_sq (gr Ω φ) (gr Ω φm)
  have key := phv_key hΩ hb hl (phv_B hb φm φ) (phv_t (φm := φm) (φ := φ) hΩ hR hθ)
  exact phv_sc1 h0 hg key

private theorem phv_sc {C0 K m g X : ℝ} (h0 : 0 ≤ C0) (hK : 1 ≤ K) (hg : 0 ≤ g)
    (hm : m ≤ K * X) {n : ℝ} (hn : n ≤ C0 * (g + m)) : n ≤ C0 * K * (g + X) := by
  have h1 : g ≤ K * g := le_mul_of_one_le_left hg hK
  calc n ≤ C0 * (g + m) := hn
    _ ≤ C0 * (K * g + K * X) := mul_le_mul_of_nonneg_left (add_le_add h1 hm) h0
    _ = C0 * K * (g + X) := by ring

private theorem phv_sc2 {c l V a0 a1 e0 e1 t : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hV : 0 ≤ V)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h0' : a0 ≤ e0) (h1' : a1 ≤ e1) (ht : 0 ≤ t) :
    c * (V + a1) + l * (c * (V + a0)) + t ≤
      (c * (1 + l) * (V + 1) + 1) * (1 + e1 + e0 + t) := by
  have p1 : 0 ≤ c * l := mul_nonneg hc hl
  have p2 : 0 ≤ c * (1 + l) := by positivity
  have h3 : c * (V + a1) ≤ c * (V + e1) := by gcongr
  have h4 : l * (c * (V + a0)) ≤ l * (c * (V + e0)) := by gcongr
  have e0' := h0.trans h0'
  have e1' := h1.trans h1'
  have h5 : 0 ≤ c * e0 + c * l * e1 + c * (1 + l) * t + c * (1 + l) +
      c * (1 + l) * V * (e1 + e0 + t) + 1 + e1 + e0 := by positivity
  linarith

private theorem phv_ker (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (hl : 0 ≤ p.lam)
    {u v B t e : HH Ω} (hB : ∀ᵐ x ∂𝓛 Ω, B x = b (u x) - p.lam * v x)
    (ht : ∀ᵐ x ∂𝓛 Ω, 0 ≤ t x) (he : ∀ᵐ x ∂𝓛 Ω, |e x| ≤ 1) :
    |⟪B, e⟫ - ⟪t, e⟫| ≤ c * ((𝓛 Ω).real univ + ∫ x in Ω, Wp p c Bh (u x)) +
      p.lam * (c * ((𝓛 Ω).real univ + ∫ x in Ω, Wp p c Bh (v x))) +
        ∫ x in Ω, t x := by
  have := phv_fin hΩ
  have hW := phv_W hΩ hb u
  have hWm := phv_W hΩ hb v
  have i1 : Integrable (fun x => c * (1 + Wp p c Bh (u x))) (𝓛 Ω) :=
    ((integrable_const (1 : ℝ)).add hW).const_mul c
  have i2 : Integrable (fun x => p.lam * (c * (1 + Wp p c Bh (v x)))) (𝓛 Ω) :=
    (((integrable_const (1 : ℝ)).add hWm).const_mul c).const_mul p.lam
  have i3 : Integrable (fun x => c * (1 + Wp p c Bh (u x)) + p.lam * (c * (1 + Wp p c Bh (v x))))
      (𝓛 Ω) := i1.add i2
  have hi : c * ((𝓛 Ω).real univ + ∫ x in Ω, Wp p c Bh (u x)) +
      p.lam * (c * ((𝓛 Ω).real univ + ∫ x in Ω, Wp p c Bh (v x))) +
        ∫ x in Ω, t x = ∫ x in Ω, (c * (1 + Wp p c Bh (u x)) +
          p.lam * (c * (1 + Wp p c Bh (v x))) + t x) := by
    rw [integral_add i3 (phv_L1 hΩ t), integral_add i1 i2]
    simp only [integral_const_mul]
    rw [integral_add (integrable_const _) hW, integral_add (integrable_const _) hWm]
    simp
  rw [hh_inner, hh_inner, ← integral_sub (cal_ii B e) (cal_ii t e), hi, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.add (phv_L1 hΩ t)) ?_
  filter_upwards [hB, ht, he] with x h2 h3 h4
  have a1 : |B x| ≤ c * (1 + Wp p c Bh (u x)) + p.lam * (c * (1 + Wp p c Bh (v x))) := by
    rw [h2]
    refine (abs_sub _ _).trans (add_le_add (hb.gb _) ?_)
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (hb.gr _) hl
  have a2 : |B x - t x| ≤ |B x| + t x := (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h3])
  calc ‖B x * e x - t x * e x‖ = |B x - t x| * |e x| := by
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    _ ≤ |B x - t x| := mul_le_of_le_one_right (abs_nonneg _) h4
    _ ≤ _ := a2.trans (by gcongr)

/-- Bound of the chemical potential by its gradient and the energy. -/
private theorem mu_bd (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M : ℝ) (φm θ φ μ : VV Ω),
      Rg p c b Bh → Sm Ω R Rv M → Pb Ω (inc Ω θ) → Mu p Ω b R φm θ φ μ →
      ‖inc Ω μ‖ ≤ C * (‖gr Ω μ‖ + 1 + Eph p Ω c Bh φ + Eph p Ω c Bh φm +
        ∫ x in Ω, tsn Ω R θ φm φ x) := by
  have := phv_fin hΩ
  obtain ⟨C0, hC0, hP⟩ := pkr hΩ
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hl := hp.lam0
  have hV0 : 0 ≤ (𝓛 Ω).real univ := measureReal_nonneg
  have hK : 1 ≤ c * (1 + p.lam) * ((𝓛 Ω).real univ + 1) + 1 :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨C0 * _, mul_nonneg hC0 (zero_le_one.trans hK), ?_⟩
  intro b Bh R Rv M φm θ φ μ hb hR hθ h
  have ht : ∀ᵐ x ∂𝓛 Ω, 0 ≤ tsn Ω R θ φm φ x :=
    (phv_t (φm := φm) (φ := φ) hΩ hR hθ).mono fun x hx =>
      hx.2.symm ▸ mul_nonneg hx.1.le (Real.exp_pos _).le
  have w0 : 0 ≤ ∫ x in Ω, Wp p c Bh (inc Ω φm x) := integral_nonneg fun x => hb.pos _
  have w1 : 0 ≤ ∫ x in Ω, Wp p c Bh (inc Ω φ x) := integral_nonneg fun x => hb.pos _
  have t0 : 0 ≤ ∫ x in Ω, tsn Ω R θ φm φ x := integral_nonneg_of_ae ht
  have e0 : ∫ x in Ω, Wp p c Bh (inc Ω φm x) ≤ Eph p Ω c Bh φm :=
    le_add_of_nonneg_left (by positivity)
  have e1 : ∫ x in Ω, Wp p c Bh (inc Ω φ x) ≤ Eph p Ω c Bh φ :=
    le_add_of_nonneg_left (by positivity)
  have hm := phv_sc2 hc0 hl hV0 w0 w1 e0 e1 t0
  have hn := phv_sc hC0 hK (norm_nonneg (gr Ω μ)) hm (hP μ _ (by positivity) fun e he he1 => ?_)
  · refine hn.trans_eq ?_
    simp only [add_assoc]
  have h1 := h e
  rw [he, inner_zero_right, zero_add, inner_sub_left, hR.sym, hR.ker e he] at h1
  have h2 := phv_ker hΩ hb hl (phv_B hb φm φ) ht he1
  exact (congrArg abs h1).trans_le h2

end

/-! ### The phase field step with a zero order term -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- A strongly convex function on a Hilbert space with a continuous gradient `A` has a critical
point. -/
private theorem phd_min {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {J : V → ℝ} {A : V → V} {c : ℝ} (hc : 0 < c) (hA : Continuous A)
    (h : ∀ u v, J u + ⟪A u, v - u⟫ + c * ‖v - u‖ ^ 2 ≤ J v) : ∃ u, A u = 0 := by
  have hbd : BddBelow (range J) := by
    refine ⟨J 0 - ‖A 0‖ ^ 2 / (4 * c), ?_⟩
    rintro _ ⟨v, rfl⟩
    have h1 := h 0 v
    rw [sub_zero] at h1
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (A 0) v)
    have h3 : ‖A 0‖ * ‖v‖ - c * ‖v‖ ^ 2 ≤ ‖A 0‖ ^ 2 / (4 * c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖A 0‖ - 2 * c * ‖v‖)]
    linarith
  set m := ⨅ v, J v with hm
  have hle : ∀ v, m ≤ J v := fun v => ciInf_le hbd v
  have hmid : ∀ u v, c / 2 * ‖u - v‖ ^ 2 ≤ J u + J v - 2 * m := by
    intro u v
    have h1 := h ((1 / 2 : ℝ) • (u + v)) u
    have h2 := h ((1 / 2 : ℝ) • (u + v)) v
    have e1 : u - (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • (u - v) := by module
    have e2 : v - (1 / 2 : ℝ) • (u + v) = -((1 / 2 : ℝ) • (u - v)) := by module
    have e3 : ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2 = 1 / 4 * ‖u - v‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      norm_num
    rw [e1, e3] at h1
    rw [e2, norm_neg, e3, inner_neg_right] at h2
    linarith [hle ((1 / 2 : ℝ) • (u + v))]
  have hex : ∀ n : ℕ, ∃ u, J u < m + 1 / (n + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose u hu using hex
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show 0 < c * ε ^ 2 / 4 by positivity))).exists
    refine ⟨n, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 := hmid (u k) (u n)
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / (n + 1) := by gcongr
    have h3 : c * ‖u k - u n‖ ^ 2 < c * ε ^ 2 := by linarith [hu k, hu n]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h3 hc.le)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hJw : J w ≤ m := by
    have h1 : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1) - ⟪A w, u n - w⟫) atTop
        (𝓝 (m + 0 - ⟪A w, w - w⟫)) :=
      (hlim.const_add m).sub (tendsto_const_nhds.inner (hw.sub_const w))
    rw [sub_self, inner_zero_right, add_zero, sub_zero] at h1
    refine ge_of_tendsto' h1 fun n => ?_
    have := h w (u n)
    have h3 : 0 ≤ c * ‖u n - w‖ ^ 2 := by positivity
    linarith [hu n]
  refine ⟨w, ?_⟩
  have hv : ∀ t : ℝ, 0 < t → 0 ≤ ⟪A (w + t • -A w), -A w⟫ := by
    intro t ht
    have h1 := h (w + t • -A w) w
    have e : w - (w + t • -A w) = -(t • -A w) := by abel
    rw [e, inner_neg_right, inner_smul_right] at h1
    have h2 : 0 ≤ c * ‖-(t • -A w)‖ ^ 2 := by positivity
    have h3 : 0 ≤ t * ⟪A (w + t • -A w), -A w⟫ := by linarith [hle (w + t • -A w)]
    exact nonneg_of_mul_nonneg_right h3 ht
  have hcont : Continuous fun t : ℝ => ⟪A (w + t • -A w), -A w⟫ := by fun_prop
  have h1 : 0 ≤ ⟪A (w + (0 : ℝ) • -A w), -A w⟫ :=
    ge_of_tendsto (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      (eventually_nhdsWithin_of_forall fun t ht => hv t ht)
  rw [zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖A w‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

section Abs

variable {H V K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Solution operator of `-Δ u + δ u = f`. -/
private theorem phd_res (ι : V →L[ℝ] H) (G : V →L[ℝ] K)
    (hn : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : H →L[ℝ] V, ∀ f v, ⟪G (N f), G v⟫ + δ * ⟪ι (N f), ι v⟫ = ⟪f, ι v⟫ := by
  let T : V →L[ℝ] V := G.adjoint ∘L G + δ • (ι.adjoint ∘L ι)
  have hT : ∀ u v, ⟪T u, v⟫ = ⟪G u, G v⟫ + δ * ⟪ι u, ι v⟫ := by
    intro u v
    simp only [T, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hB : ∀ u v, B u v = ⟪T u, v⟫ := fun u v => rfl
  have hco : IsCoercive B := by
    refine ⟨min 1 δ, lt_min one_pos hδ, fun u => ?_⟩
    rw [hB, hT, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq, hn]
    have h1 : min 1 δ * ‖G u‖ ^ 2 ≤ 1 * ‖G u‖ ^ 2 := by gcongr; exact min_le_left _ _
    have h2 : min 1 δ * ‖ι u‖ ^ 2 ≤ δ * ‖ι u‖ ^ 2 := by gcongr; exact min_le_right _ _
    linarith
  let E := hco.continuousLinearEquivOfBilin
  refine ⟨(E.symm : V →L[ℝ] V) ∘L ι.adjoint, fun f v => ?_⟩
  rw [← hT, ← hB, ← hco.continuousLinearEquivOfBilin_apply]
  change ⟪E (E.symm (ι.adjoint f)), v⟫ = _
  rw [E.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Scalar form of the strong convexity. -/
private theorem phd_scal {τ δ g q w W : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hq : 0 ≤ q)
    (hw : w ^ 2 ≤ (q + g ^ 2) / 2 + δ * q) (hW : W ^ 2 = w ^ 2 + g ^ 2) :
    min (1 / 3) (1 / (τ * (1 + 2 * δ))) * W ^ 2 ≤ g ^ 2 / 2 + q / (2 * τ) := by
  set c := min (1 / 3) (1 / (τ * (1 + 2 * δ))) with hc
  have c0 : 0 ≤ c := le_min (by norm_num) (by positivity)
  have c1 : c ≤ 1 / 3 := min_le_left _ _
  have c2 : c * ((1 + 2 * δ) / 2) ≤ 1 / (2 * τ) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 3) (1 / (τ * (1 + 2 * δ))))
      (show 0 ≤ (1 + 2 * δ) / 2 by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
  have h1 : c * W ^ 2 ≤ c * (3 / 2 * g ^ 2 + (1 + 2 * δ) / 2 * q) := by
    gcongr
    linarith
  have h2 : c * (3 / 2 * g ^ 2) ≤ 1 / 3 * (3 / 2 * g ^ 2) := by gcongr
  have h3 := mul_le_mul_of_nonneg_right c2 hq
  have h4 : q / (2 * τ) = 1 / (2 * τ) * q := by ring
  rw [h4]
  linarith

/-- The implicit step for a convex function `j` with continuous gradient `B`. -/
private theorem phd_abs (ι : V →L[ℝ] H) (G : V →L[ℝ] K)
    (hn : ∀ v, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖G v‖ ^ 2) {j : H → ℝ} {B : H → H} (hB : Continuous B)
    (hj : ∀ u w, j u + ⟪B u, w - u⟫ ≤ j w) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (y S : H) :
    ∃ φ μ : V, (∀ v, ⟪ι φ - y, ι v⟫ + τ * (⟪G μ, G v⟫ + δ * ⟪ι μ, ι v⟫) = τ * ⟪S, ι v⟫) ∧
      ∀ v, ⟪ι μ, ι v⟫ = ⟪G φ, G v⟫ + ⟪B (ι φ), ι v⟫ := by
  obtain ⟨N, hN⟩ := phd_res ι G hn hδ
  have hsym : ∀ f g, ⟪ι (N f), g⟫ = ⟪ι (N g), f⟫ := by
    intro f g
    rw [real_inner_comm, ← hN g (N f), real_inner_comm f, ← hN f (N g),
      real_inner_comm (G (N g)), real_inner_comm (ι (N g))]
  let g : V → H := fun φ => S - τ⁻¹ • (ι φ - y)
  let A : V → V := fun φ => G.adjoint (G φ) + ι.adjoint (B (ι φ)) - ι.adjoint (ι (N (g φ)))
  have hA : ∀ φ v, ⟪A φ, v⟫ = ⟪G φ, G v⟫ + ⟪B (ι φ), ι v⟫ - ⟪ι (N (g φ)), ι v⟫ := by
    intro φ v
    simp only [A, inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  let J : V → ℝ := fun φ => ‖G φ‖ ^ 2 / 2 + j (ι φ) + τ / 2 * ⟪ι (N (g φ)), g φ⟫
  have hAc : Continuous A := by
    have hg : Continuous g := by fun_prop
    fun_prop
  obtain ⟨φ, hφ⟩ := phd_min (J := J) (A := A) (c := min (1 / 3) (1 / (τ * (1 + 2 * δ))))
    (lt_min (by norm_num) (by positivity)) hAc (by
    intro u v
    obtain ⟨w, rfl⟩ : ∃ w, v = u + w := ⟨v - u, by abel⟩
    rw [add_sub_cancel_left, hA]
    have hjj := hj (ι u) (ι u + ι w)
    rw [add_sub_cancel_left] at hjj
    have eg : g (u + w) = g u - τ⁻¹ • ι w := by
      simp only [g, map_add]
      module
    have e1 : ‖G (u + w)‖ ^ 2 = ‖G u‖ ^ 2 + 2 * ⟪G u, G w⟫ + ‖G w‖ ^ 2 := by
      rw [map_add, norm_add_sq_real]
    have e2 : ⟪ι (N (g (u + w))), g (u + w)⟫ = ⟪ι (N (g u)), g u⟫ -
        2 * τ⁻¹ * ⟪ι (N (g u)), ι w⟫ + τ⁻¹ * τ⁻¹ * ⟪ι (N (ι w)), ι w⟫ := by
      rw [eg]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hsym (ι w) (g u)]
      ring
    have hq : ⟪ι (N (ι w)), ι w⟫ = ‖G (N (ι w))‖ ^ 2 + δ * ‖ι (N (ι w))‖ ^ 2 := by
      have h := hN (ι w) (N (ι w))
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      rw [h, real_inner_comm]
    have hw : ‖ι w‖ ^ 2 ≤ (⟪ι (N (ι w)), ι w⟫ + ‖G w‖ ^ 2) / 2 + δ * ⟪ι (N (ι w)), ι w⟫ := by
      have h := hN (ι w) w
      rw [real_inner_self_eq_norm_sq] at h
      have h1 := real_inner_le_norm (G (N (ι w))) (G w)
      have h2 : 0 ≤ δ * ‖ι (N (ι w))‖ ^ 2 := by positivity
      rw [← h]
      linarith [two_mul_le_add_sq ‖G (N (ι w))‖ ‖G w‖]
    have hq0 : 0 ≤ ⟪ι (N (ι w)), ι w⟫ := by
      rw [hq]
      positivity
    have key := phd_scal hτ hδ hq0 hw (hn w)
    have e3 : τ / 2 * ⟪ι (N (g (u + w))), g (u + w)⟫ = τ / 2 * ⟪ι (N (g u)), g u⟫ -
        ⟪ι (N (g u)), ι w⟫ + ⟪ι (N (ι w)), ι w⟫ / (2 * τ) := by
      rw [e2]
      field_simp
    change ‖G u‖ ^ 2 / 2 + j (ι u) + τ / 2 * ⟪ι (N (g u)), g u⟫ + _ + _ ≤
      ‖G (u + w)‖ ^ 2 / 2 + j (ι (u + w)) + τ / 2 * ⟪ι (N (g (u + w))), g (u + w)⟫
    rw [e1, e3, map_add ι]
    linarith)
  refine ⟨φ, N (g φ), fun v => ?_, fun v => ?_⟩
  · rw [hN]
    simp only [g, inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  · have h := hA φ v
    rw [hφ, inner_zero_left] at h
    linarith

end Abs

/-- First order convexity of the primitive of a monotone function. -/
private theorem phd_Bh {b Bh : ℝ → ℝ} (hm : Monotone b) (hd : ∀ r, HasDerivAt Bh (b r) r)
    (r s : ℝ) : Bh r + b r * (s - r) ≤ Bh s := by
  have hc : ConvexOn ℝ univ Bh := by
    refine MonotoneOn.convexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    rw [show deriv Bh = b from funext fun x => (hd x).deriv]
    exact hm.monotoneOn _
  rcases lt_trichotomy r s with h | rfl | h
  · have h1 := hc.le_slope_of_hasDerivAt (mem_univ r) (mem_univ s) h (hd r)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := hc.slope_le_of_hasDerivAt (mem_univ s) (mem_univ r) h (hd r)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- The superposition operator of a Lipschitz function. -/
private theorem phd_b (hb : Bornology.IsBounded Ω) {b : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L b) (h0 : b 0 = 0) :
    (∀ u : HH Ω, MemLp (fun x => b (u x)) 2 (𝓛 Ω)) ∧
      Continuous fun u : HH Ω => mk Ω fun x => b (u x) := by
  have hF : Continuous fun z : Fin 1 → ℝ => b (z 0) := hL.continuous.comp (continuous_apply 0)
  have hC : ∀ z : Fin 1 → ℝ, |b (z 0)| ≤ L * (1 + ‖z‖) := by
    intro z
    have h1 := hL.dist_le_mul (z 0) 0
    rw [h0, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    gcongr
    linarith [norm_le_pi_norm z 0]
  exact ⟨fun u => nem_memLp hb hF hC fun _ => u,
    (nem_cont hb hF hC).comp (continuous_pi fun _ => continuous_id)⟩

/-- Integrability of the primitive. -/
private theorem phd_Bi (hb : Bornology.IsBounded Ω) {b Bh : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L b) (h0 : b 0 = 0) (hB0 : Bh 0 = 0) (hm : Monotone b)
    (hd : ∀ r, HasDerivAt Bh (b r) r) (u : HH Ω) :
    Integrable (fun x => Bh (u x)) (𝓛 Ω) := by
  have hc : Continuous Bh := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 := (Lp.memLp u).integrable_mul ((phd_b hb hL h0).1 u)
  refine h1.mono (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (.of_forall fun x => ?_)
  have h2 := phd_Bh hm hd (u x) 0
  have h3 := phd_Bh hm hd 0 (u x)
  rw [hB0, h0] at h3
  rw [hB0] at h2
  have h4 : 0 ≤ Bh (u x) := by linarith
  rw [Real.norm_of_nonneg h4]
  refine le_trans ?_ (le_abs_self _)
  change _ ≤ u x * b (u x)
  linarith

/-- The internal energy at constant entropy. -/
private noncomputable def phd_T (Ω : Set (Sp 3)) (R : HH Ω →L[ℝ] HH Ω) (θ y u : HH Ω) : HH Ω :=
  mk Ω fun x => θ x * Real.exp (-(R (u - y) x))

private theorem phd_Tm {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M)
    (θ y u : HH Ω) :
    phd_T Ω R θ y u =ᵐ[𝓛 Ω] fun x => θ x * Real.exp (-(R (u - y) x)) := by
  refine mk_ae (mk_mono (g := θ) (c := Real.exp (M * ‖u - y‖)) ?_ ?_).1
  · exact (Lp.aestronglyMeasurable θ).mul (Real.continuous_exp.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (R (u - y))).neg)
  · filter_upwards [hR.sup (u - y)] with x hx
    rw [abs_mul, Real.abs_exp, mul_comm]
    gcongr
    exact (neg_le_abs _).trans hx

private theorem phd_Tc (hb : Bornology.IsBounded Ω) {R : HH Ω →L[ℝ] HH Ω}
    {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) {θ : HH Ω} (hθ : Pb Ω θ) (y : HH Ω) :
    Continuous (phd_T Ω R θ y) := by
  obtain ⟨m, Θ, hm, hθ⟩ := hθ
  refine continuous_iff_continuousAt.2 fun u0 => ?_
  set r := ‖u0 - y‖ + 1 with hr
  let F : (Fin 2 → ℝ) → ℝ := fun z =>
    max 0 (min (z 0) |Θ|) * Real.exp (-(max (z 1) (-(M * r))))
  have hF : Continuous F := by fun_prop
  have hC : ∀ z, |F z| ≤ |Θ| * Real.exp (M * r) * (1 + ‖z‖) := by
    intro z
    have h1 : 0 ≤ max 0 (min (z 0) |Θ|) := le_max_left _ _
    have h2 : max 0 (min (z 0) |Θ|) ≤ |Θ| := max_le (abs_nonneg _) (min_le_right _ _)
    have h3 : Real.exp (-(max (z 1) (-(M * r)))) ≤ Real.exp (M * r) :=
      Real.exp_le_exp.2 (by linarith [le_max_right (z 1) (-(M * r))])
    rw [abs_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
    calc _ ≤ |Θ| * Real.exp (M * r) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z])
  have hc := (nem_cont hb hF hC).comp (f := fun u : HH Ω => (![θ, R (u - y)] : Fin 2 → HH Ω))
    (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_const,
      R.continuous.comp (continuous_id.sub continuous_const)⟩))
  refine hc.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds u0 one_pos] with u hu
  refine mk_congr ?_
  filter_upwards [hθ, hR.sup (u - y)] with x h1 h2
  have h3 : ‖u - y‖ ≤ r := by
    rw [mem_ball_iff_norm] at hu
    calc ‖u - y‖ = ‖(u - u0) + (u0 - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ r := (norm_add_le _ _).trans (by linarith)
  have h4 : -(M * r) ≤ R (u - y) x :=
    (neg_le_neg (mul_le_mul_of_nonneg_left h3 hR.M0)).trans (neg_le_of_abs_le h2)
  change max 0 (min (θ x) |Θ|) * Real.exp (-(max (R (u - y) x) (-(M * r)))) = _
  rw [max_eq_left h4, min_eq_left (h1.2.trans (le_abs_self _)), max_eq_right (hm.le.trans h1.1)]

/-- The gradient of the nonlinear part. -/
private noncomputable def phd_B (Ω : Set (Sp 3)) (b : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω)
    (θ y a u : HH Ω) : HH Ω := (mk Ω fun x => b (u x)) - a - R (phd_T Ω R θ y u)

/-- The nonlinear part of the energy. -/
private noncomputable def phd_J (Ω : Set (Sp 3)) (Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω)
    (θ y a u : HH Ω) : ℝ := (∫ x in Ω, Bh (u x)) - ⟪a, u⟫ + ∫ x in Ω, phd_T Ω R θ y u x

/-- Convexity inequality for the nonlinear part. -/
private theorem phd_j (hb : Bornology.IsBounded Ω) {b Bh : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L b) (h0 : b 0 = 0) (hB0 : Bh 0 = 0) (hm : Monotone b)
    (hd : ∀ r, HasDerivAt Bh (b r) r) {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ}
    (hR : Sm Ω R Rv M) {θ : HH Ω} (hθ : Pb Ω θ) (y a u w : HH Ω) :
    phd_J Ω Bh R θ y a u + ⟪phd_B Ω b R θ y a u, w - u⟫ ≤ phd_J Ω Bh R θ y a w := by
  have := conv_finite hb
  have hi : ∀ f : HH Ω, Integrable f (𝓛 Ω) := fun f =>
    (Lp.memLp f).integrable one_le_two
  have hi2 : ∀ f g : HH Ω, Integrable (fun x => f x * g x) (𝓛 Ω) := fun f g =>
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have h1 : (∫ x in Ω, Bh (u x)) + ⟪mk Ω fun x => b (u x), w - u⟫ ≤ ∫ x in Ω, Bh (w x) := by
    rw [hh_inner, ← integral_add (phd_Bi hb hL h0 hB0 hm hd u) (hi2 _ _)]
    refine integral_mono_ae ((phd_Bi hb hL h0 hB0 hm hd u).add (hi2 _ _))
      (phd_Bi hb hL h0 hB0 hm hd w) ?_
    filter_upwards [mk_ae ((phd_b hb hL h0).1 u), Lp.coeFn_sub w u] with x h1 h2
    simp only [h1, h2, Pi.sub_apply]
    exact phd_Bh hm hd _ _
  have h2 : (∫ x in Ω, phd_T Ω R θ y u x) - ⟪R (phd_T Ω R θ y u), w - u⟫ ≤
      ∫ x in Ω, phd_T Ω R θ y w x := by
    rw [hR.sym, hh_inner, ← integral_sub (hi _) (hi2 _ _)]
    refine integral_mono_ae ((hi _).sub (hi2 _ _)) (hi _) ?_
    obtain ⟨m, Θ, h0, hθ⟩ := hθ
    have e : R (w - u) = R (w - y) - R (u - y) := by rw [← map_sub, sub_sub_sub_cancel_right]
    filter_upwards [phd_Tm hR θ y u, phd_Tm hR θ y w, Lp.coeFn_sub (R (w - y)) (R (u - y)), hθ]
      with x h1 h2 h3 h4
    simp only [h1, h2, e, h3, Pi.sub_apply]
    have h5 := Real.add_one_le_exp (R (u - y) x - R (w - y) x)
    have h6 : Real.exp (-(R (w - y) x)) =
        Real.exp (-(R (u - y) x)) * Real.exp (R (u - y) x - R (w - y) x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 : 0 ≤ θ x * Real.exp (-(R (u - y) x)) :=
      mul_nonneg (h0.le.trans h4.1) (Real.exp_pos _).le
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_left h5 h7]
  rw [phd_J, phd_J, phd_B, inner_sub_left, inner_sub_left, inner_sub_right a]
  linarith

private theorem phi_del (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh)
    {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (φm θ : VV Ω) (hθ : Pb Ω (inc Ω θ)) (S : HH Ω) : ∃ φ μ : VV Ω,
      (∀ v : VV Ω, ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * (⟪gr Ω μ, gr Ω v⟫ +
        δ * ⟪inc Ω μ, inc Ω v⟫) = τ * ⟪S, inc Ω v⟫) ∧ Mu p Ω b R φm θ φ μ := by
  have _ := hp
  obtain ⟨L, hL⟩ := hb.lip
  have hB : Continuous (phd_B Ω b R (inc Ω θ) (inc Ω φm) (p.lam • inc Ω φm)) :=
    ((phd_b hΩ.2.1 hL hb.z).2.sub continuous_const).sub
      (R.continuous.comp (phd_Tc hΩ.2.1 hR hθ _))
  have hj := phd_j hΩ.2.1 hL hb.z hb.zB hb.mono hb.dB hR hθ (inc Ω φm) (p.lam • inc Ω φm)
  have key := @phd_abs (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
    (fun v => by with_reducible_and_instances exact vv_nsq v)
    (phd_J Ω Bh R (inc Ω θ) (inc Ω φm) (p.lam • inc Ω φm))
    (phd_B Ω b R (inc Ω θ) (inc Ω φm) (p.lam • inc Ω φm)) hB hj τ δ hτ hδ (inc Ω φm) S
  exact key

end

/-! ### The phase field step -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- Subsequences that converge strongly in `L²(Ω)`, with weakly convergent gradients. -/
private theorem phs_sub (hΩ : Dm Ω) {K : ℝ} {v : ℕ → VV Ω} (hv : ∀ n, ‖v n‖ ≤ K) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ z : VV Ω,
      Tendsto (fun n => inc Ω (v (κ n))) atTop (𝓝 (inc Ω z)) ∧
      ∀ w, Tendsto (fun n => ⟪gr Ω (v (κ n)), w⟫) atTop (𝓝 ⟪gr Ω z, w⟫) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hv 0)
  have hK' : K + 1 ≠ 0 := by positivity
  obtain ⟨κ, hκ, z, -, h1, h2⟩ := cpr_sub hΩ (v := fun n => (K + 1)⁻¹ • v n) fun n => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
    linarith [hv n]
  refine ⟨κ, hκ, (K + 1) • z, ?_, fun w => ?_⟩
  · have := h1.const_smul (K + 1)
    simpa only [map_smul, smul_smul, mul_inv_cancel₀ hK', one_smul] using this
  · have := (h2 w).const_mul (K + 1)
    simpa only [map_smul, real_inner_smul_left, mul_inv_cancel_left₀ hK'] using this

/-- The absorption argument for the energy. -/
private theorem phs_sc {A a E I G τ D : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hE : 0 ≤ E) (hτ : 0 < τ)
    (hτ' : τ * D ≤ 1 / 2)
    (h : A + a + τ * G ^ 2 ≤ E + I + τ * (D * (G + 1 + A + E + a))) :
    A + a + τ * G ^ 2 ≤ 2 * (E + I) + 1 + E + τ * D ^ 2 := by
  have h1 : τ * D * (1 + A + E + a) ≤ 1 / 2 * (1 + A + E + a) :=
    mul_le_mul_of_nonneg_right hτ' (by positivity)
  have h2 : 0 ≤ τ * (G - D) ^ 2 := by positivity
  linarith

private theorem phs_nn (R : HH Ω →L[ℝ] HH Ω) {θ : VV Ω} (hθ : Pb Ω (inc Ω θ)) (φm φ : VV Ω) :
    0 ≤ ∫ x in Ω, tsn Ω R θ φm φ x := by
  obtain ⟨m, M, hm, h⟩ := hθ
  refine integral_nonneg_of_ae ?_
  rw [tsn]
  by_cases hf : MemLp (fun x => inc Ω θ x * Real.exp (-(R (inc Ω φ - inc Ω φm) x))) 2
      (𝓛 Ω)
  · filter_upwards [h, mk_ae hf] with x h1 h2
    rw [h2]
    exact mul_nonneg (hm.le.trans h1.1) (Real.exp_nonneg _)
  · rw [mk, dite_eq_right hf]
    filter_upwards [Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x h2
    rw [h2]

/-- The integral of `|φ|` is controlled by the energy. -/
private theorem phs_l1 (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (u : HH Ω) :
    ∫ x in Ω, |u x| ≤ c * (volume.real Ω + ∫ x in Ω, Wp p c Bh (u x)) := by
  have := conv_finite hΩ.2.1
  have h1 := phv_W hΩ hb u
  have h2 : ∫ x in Ω, c * (1 + Wp p c Bh (u x)) =
      c * (volume.real Ω + ∫ x in Ω, Wp p c Bh (u x)) := by
    rw [integral_const_mul, integral_add (integrable_const _) h1, integral_const, smul_eq_mul,
      mul_one, measureReal_restrict_apply_univ]
  rw [← h2]
  exact integral_mono ((Lp.memLp u).integrable one_le_two).abs
    (((integrable_const _).add h1).const_mul c) fun x => hb.gr (u x)

/-- The energy inequality of the step. -/
private theorem phs_en (hΩ : Dm Ω) (hp : Asm p) {c C S0 τ δ : ℝ} {b Bh : ℝ → ℝ}
    (hb : Rg p c b Bh) {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M)
    {φm θ φ μ : VV Ω} {S : HH Ω} (hS : ‖S‖ ≤ S0) (hθ : Pb Ω (inc Ω θ)) (hτ : 0 < τ) (hδ : 0 < δ)
    (hτ' : τ * (S0 * C) ≤ 1 / 2)
    (h1 : ∀ v : VV Ω, ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * (⟪gr Ω μ, gr Ω v⟫ +
      δ * ⟪inc Ω μ, inc Ω v⟫) = τ * ⟪S, inc Ω v⟫) (h2 : Mu p Ω b R φm θ φ μ)
    (h3 : ‖inc Ω μ‖ ≤ C * (‖gr Ω μ‖ + 1 + Eph p Ω c Bh φ + Eph p Ω c Bh φm +
      ∫ x in Ω, tsn Ω R θ φm φ x)) (hE : ∀ u : VV Ω, 0 ≤ Eph p Ω c Bh u) :
    Eph p Ω c Bh φ + (∫ x in Ω, tsn Ω R θ φm φ x) + τ * ‖gr Ω μ‖ ^ 2 ≤
      2 * (Eph p Ω c Bh φm + ∫ x in Ω, inc Ω θ x) + 1 + Eph p Ω c Bh φm + τ * (S0 * C) ^ 2 := by
  have h4 := phi_cvx hΩ hb hp.lam0 hR hθ h2
  have h5 := h1 μ
  have h6 : ⟪S, inc Ω μ⟫ ≤ S0 * ‖inc Ω μ‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hS0 : 0 ≤ S0 := (norm_nonneg _).trans hS
  have i1 : ⟪gr Ω μ, gr Ω μ⟫ = ‖gr Ω μ‖ ^ 2 := real_inner_self_eq_norm_sq _
  have i2 : ⟪inc Ω μ, inc Ω μ⟫ = ‖inc Ω μ‖ ^ 2 := real_inner_self_eq_norm_sq _
  have i3 : ⟪inc Ω φ - inc Ω φm, inc Ω μ⟫ = ⟪inc Ω μ, inc Ω φ - inc Ω φm⟫ := real_inner_comm _ _
  rw [i1, i2, i3] at h5
  refine phs_sc (hE φ) (phs_nn R hθ φm φ) (hE φm) hτ hτ' ?_
  have h11 := mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h3 hS0)) hτ.le
  rw [← mul_assoc S0] at h11
  have h12 : 0 ≤ τ * (δ * ‖inc Ω μ‖ ^ 2) := by positivity
  linarith

/-- Bounds of the norms by the energy. -/
private theorem phs_nm (hΩ : Dm Ω) {c C C1 E τ K0 : ℝ} (hc : 1 ≤ c) {b Bh : ℝ → ℝ}
    (hb : Rg p c b Bh) (hτ : 0 < τ) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) {φ μ : VV Ω} {a : ℝ} (ha : 0 ≤ a)
    (hp1 : ‖φ‖ ≤ C1 * (‖gr Ω φ‖ + ∫ x in Ω, |inc Ω φ x|))
    (h3 : ‖inc Ω μ‖ ≤ C * (‖gr Ω μ‖ + 1 + Eph p Ω c Bh φ + E + a))
    (h10 : Eph p Ω c Bh φ + a + τ * ‖gr Ω μ‖ ^ 2 ≤ K0) :
    ‖φ‖ ≤ C1 * (√(2 * K0) + c * (volume.real Ω + K0)) ∧
      ‖μ‖ ≤ C * (√(K0 / τ) + 1 + K0 + E) + √(K0 / τ) := by
  have h13 : Eph p Ω c Bh φ = ‖gr Ω φ‖ ^ 2 / 2 + ∫ x in Ω, Wp p c Bh (inc Ω φ x) := rfl
  have h14 : 0 ≤ ∫ x in Ω, Wp p c Bh (inc Ω φ x) := integral_nonneg fun x => hb.pos _
  have hτG : 0 ≤ τ * ‖gr Ω μ‖ ^ 2 := by positivity
  have hgr : 0 ≤ ‖gr Ω φ‖ ^ 2 / 2 := by positivity
  have h11 : ‖gr Ω μ‖ ≤ √(K0 / τ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hτ]
    linarith
  have h12 : ‖gr Ω φ‖ ≤ √(2 * K0) := Real.le_sqrt_of_sq_le (by linarith)
  constructor
  · refine hp1.trans (mul_le_mul_of_nonneg_left (add_le_add h12 ?_) hC1)
    exact (phs_l1 hΩ hb _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith)) (by linarith))
  · refine (pkr_gn μ).trans (add_le_add (h3.trans ?_) h11)
    exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- Bounds that do not depend on `δ`. -/
private theorem phs_bd (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) (S0 : ℝ) : ∃ τ0 > 0, ∀ τ,
    0 < τ → τ ≤ τ0 → ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M : ℝ),
      Rg p c b Bh → Sm Ω R Rv M → ∀ (φm θ : VV Ω) (S : HH Ω), ‖S‖ ≤ S0 → Pb Ω (inc Ω θ) →
        ∃ K : ℝ, ∀ (δ : ℝ) (φ μ : VV Ω), 0 < δ →
          (∀ v : VV Ω, ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * (⟪gr Ω μ, gr Ω v⟫ +
            δ * ⟪inc Ω μ, inc Ω v⟫) = τ * ⟪S, inc Ω v⟫) → Mu p Ω b R φm θ φ μ →
          ‖φ‖ ≤ K ∧ ‖μ‖ ≤ K := by
  obtain ⟨C, hC, hμ⟩ := mu_bd hΩ hp hc
  obtain ⟨C1, hC1, hp1⟩ := pkr1 hΩ
  have hD : 0 ≤ |S0| * C := by positivity
  refine ⟨1 / (2 * (|S0| * C + 1)), by positivity,
    fun τ hτ hτ0 b Bh R Rv M hb hR φm θ S hS hθ => ?_⟩
  have hτ' : τ * (|S0| * C) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hτ0
    linarith
  have hE : ∀ u : VV Ω, 0 ≤ Eph p Ω c Bh u := fun u => by
    rw [Eph]
    exact add_nonneg (by positivity) (integral_nonneg fun x => hb.pos _)
  have key := fun δ φ μ (hδ : 0 < δ) h1 h2 =>
    have h3 := hμ b Bh R Rv M φm θ φ μ hb hR hθ h2
    phs_nm hΩ hc hb hτ hC hC1 (phs_nn R hθ φm φ) (hp1 φ) h3
      (phs_en hΩ hp hb hR (hS.trans (le_abs_self S0)) hθ hτ hδ hτ' h1 h2 h3 hE)
  exact ⟨max _ _, fun δ φ μ hδ h1 h2 => ⟨(key δ φ μ hδ h1 h2).1.trans (le_max_left _ _),
    (key δ φ μ hδ h1 h2).2.trans (le_max_right _ _)⟩⟩

/-- Truncation at level `A`. -/
private noncomputable def phs_cl (A r : ℝ) : ℝ := max (-A) (min A r)

private theorem phs_cl_eq {A r : ℝ} (h : |r| ≤ A) : phs_cl A r = r := by
  rw [phs_cl, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

private theorem phs_cl_le {A : ℝ} (hA : 0 ≤ A) (r : ℝ) : |phs_cl A r| ≤ A :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Continuity of the temperature after the step. -/
private theorem phs_tsn (hΩ : Dm Ω) {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ}
    (hR : Sm Ω R Rv M) {θ : VV Ω} (hθ : Pb Ω (inc Ω θ)) (φm : VV Ω) {φn : ℕ → VV Ω} {φ : VV Ω}
    (h : Tendsto (fun n => inc Ω (φn n)) atTop (𝓝 (inc Ω φ))) :
    Tendsto (fun n => tsn Ω R θ φm (φn n)) atTop (𝓝 (tsn Ω R θ φm φ)) := by
  obtain ⟨m, B, hm, hB⟩ := hθ
  have h1 : Tendsto (fun n => R (inc Ω (φn n) - inc Ω φm)) atTop
      (𝓝 (R (inc Ω φ - inc Ω φm))) := (R.continuous.tendsto _).comp (h.sub_const _)
  obtain ⟨K, hK⟩ := (h.sub_const (inc Ω φm)).norm.bddAbove_range
  have hK1 : ∀ n, ‖inc Ω (φn n) - inc Ω φm‖ ≤ K := fun n => hK ⟨n, rfl⟩
  have hK2 : ‖inc Ω φ - inc Ω φm‖ ≤ K := le_of_tendsto' (h.sub_const (inc Ω φm)).norm hK1
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK2
  have hM := hR.M0
  set A := max |B| (M * K)
  have hA : 0 ≤ A := (abs_nonneg B).trans (le_max_left _ _)
  let F : (Fin 2 → ℝ) → ℝ := fun z => phs_cl A (z 0) * Real.exp (-phs_cl A (z 1))
  have hF : Continuous F := by
    unfold F phs_cl
    fun_prop
  have hFb : ∀ z, |F z| ≤ A * Real.exp A * (1 + ‖z‖) := fun z => by
    have h2 : |F z| ≤ A * Real.exp A := by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (phs_cl_le hA _) (Real.exp_le_exp.2 (by
        linarith [(abs_le.1 (phs_cl_le hA (z 1))).1])) (Real.exp_nonneg _) hA
    refine h2.trans (le_mul_of_one_le_right (by positivity) ?_)
    linarith [norm_nonneg z]
  have key : ∀ u : VV Ω, ‖inc Ω u - inc Ω φm‖ ≤ K → tsn Ω R θ φm u =
      mk Ω fun x => F fun i => (![inc Ω θ, R (inc Ω u - inc Ω φm)] : Fin 2 → HH Ω) i x := by
    intro u hu
    refine mk_congr ?_
    filter_upwards [hB, hR.sup (inc Ω u - inc Ω φm)] with x h2 h3
    have h4 : |inc Ω θ x| ≤ A := by
      rw [abs_of_nonneg (hm.le.trans h2.1)]
      exact (h2.2.trans (le_abs_self B)).trans (le_max_left _ _)
    have h5 : |R (inc Ω u - inc Ω φm) x| ≤ A :=
      (h3.trans (mul_le_mul_of_nonneg_left hu hM)).trans (le_max_right _ _)
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, phs_cl_eq h4, phs_cl_eq h5]
  have h6 : Tendsto (fun n => (![inc Ω θ, R (inc Ω (φn n) - inc Ω φm)] : Fin 2 → HH Ω)) atTop
      (𝓝 ![inc Ω θ, R (inc Ω φ - inc Ω φm)]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact tendsto_const_nhds
    · exact h1
  have h7 := ((nem_cont hΩ.2.1 hF hFb).tendsto _).comp h6
  rw [key φ hK2]
  exact h7.congr fun n => (key _ (hK1 n)).symm

/-- Continuity of the superposition with a Lipschitz function. -/
private theorem phs_b (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) {u : ℕ → HH Ω}
    {u0 : HH Ω} (h : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun n => mk Ω fun x => b (u n x)) atTop (𝓝 (mk Ω fun x => b (u0 x))) := by
  obtain ⟨L, hL⟩ := hb.lip
  have hF : Continuous fun z : Fin 1 → ℝ => b (z 0) := hL.continuous.comp (continuous_apply 0)
  have hFb : ∀ z : Fin 1 → ℝ, |b (z 0)| ≤ L * (1 + ‖z‖) := fun z => by
    have h1 := hL.dist_le_mul (z 0) 0
    rw [hb.z, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    have := norm_le_pi_norm z 0
    rw [Real.norm_eq_abs] at this
    linarith
  have h6 : Tendsto (fun n => fun _ : Fin 1 => u n) atTop (𝓝 fun _ => u0) :=
    tendsto_pi_nhds.2 fun _ => h
  have h7 := ((nem_cont hΩ.2.1 hF hFb).tendsto _).comp h6
  exact h7

/-- Limit of the first equation. -/
private theorem phs_e1 {τ : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {φm φ μ : VV Ω}
    {φn μn : ℕ → VV Ω} {S : HH Ω} (hφ : Tendsto (fun n => inc Ω (φn n)) atTop (𝓝 (inc Ω φ)))
    (hμ : Tendsto (fun n => inc Ω (μn n)) atTop (𝓝 (inc Ω μ)))
    (hμg : ∀ w, Tendsto (fun n => ⟪gr Ω (μn n), w⟫) atTop (𝓝 ⟪gr Ω μ, w⟫)) (v : VV Ω)
    (h : ∀ n, ⟪inc Ω (φn n) - inc Ω φm, inc Ω v⟫ + τ * (⟪gr Ω (μn n), gr Ω v⟫ +
      δ n * ⟪inc Ω (μn n), inc Ω v⟫) = τ * ⟪S, inc Ω v⟫) :
    ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * ⟪gr Ω μ, gr Ω v⟫ = τ * ⟪S, inc Ω v⟫ := by
  have h1 : Tendsto (fun n => ⟪inc Ω (φn n) - inc Ω φm, inc Ω v⟫) atTop
      (𝓝 ⟪inc Ω φ - inc Ω φm, inc Ω v⟫) := (hφ.sub_const _).inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪inc Ω (μn n), inc Ω v⟫) atTop (𝓝 ⟪inc Ω μ, inc Ω v⟫) :=
    hμ.inner tendsto_const_nhds
  have h3 := h1.add (((hμg (gr Ω v)).add (hδ.mul h2)).const_mul τ)
  rw [zero_mul, add_zero] at h3
  exact tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => (h n).symm)

/-- Limit of the second equation. -/
private theorem phs_e2 (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh)
    {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) {φm θ φ μ : VV Ω}
    (hθ : Pb Ω (inc Ω θ)) {φn μn : ℕ → VV Ω}
    (hφ : Tendsto (fun n => inc Ω (φn n)) atTop (𝓝 (inc Ω φ)))
    (hφg : ∀ w, Tendsto (fun n => ⟪gr Ω (φn n), w⟫) atTop (𝓝 ⟪gr Ω φ, w⟫))
    (hμ : Tendsto (fun n => inc Ω (μn n)) atTop (𝓝 (inc Ω μ)))
    (h : ∀ n, Mu p Ω b R φm θ (φn n) (μn n)) : Mu p Ω b R φm θ φ μ := by
  intro v
  have h2 : Tendsto (fun n => ⟪inc Ω (μn n), inc Ω v⟫) atTop (𝓝 ⟪inc Ω μ, inc Ω v⟫) :=
    hμ.inner tendsto_const_nhds
  have h3 : Tendsto (fun n => R (tsn Ω R θ φm (φn n))) atTop (𝓝 (R (tsn Ω R θ φm φ))) :=
    (R.continuous.tendsto _).comp (phs_tsn hΩ hR hθ φm hφ)
  have h4 := ((phs_b hΩ hb hφ).sub_const (p.lam • inc Ω φm)).sub h3
  have h5 := h4.inner (𝕜 := ℝ) (tendsto_const_nhds (x := inc Ω v))
  exact tendsto_nhds_unique h2 (((hφg (gr Ω v)).add h5).congr fun n => (h n v).symm)

set_option maxHeartbeats 600000 in
-- the statement quantifies over all data of the step
private theorem phi_step (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) (S0 : ℝ) : ∃ τ0 > 0, ∀ τ,
    0 < τ → τ ≤ τ0 → ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M : ℝ),
      Rg p c b Bh → Sm Ω R Rv M → ∀ (φm θ : VV Ω) (S : HH Ω), ‖S‖ ≤ S0 → Pb Ω (inc Ω θ) →
        ∃ φ μ : VV Ω, (∀ v : VV Ω, ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * ⟪gr Ω μ, gr Ω v⟫ =
          τ * ⟪S, inc Ω v⟫) ∧ Mu p Ω b R φm θ φ μ := by
  obtain ⟨τ0, hτ0, H⟩ := phs_bd hΩ hp hc S0
  refine ⟨τ0, hτ0, fun τ hτ hτ' b Bh R Rv M hb hR φm θ S hS hθ => ?_⟩
  obtain ⟨K, hK⟩ := H τ hτ hτ' b Bh R Rv M hb hR φm θ S hS hθ
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  choose φn μn h1 h2 using fun n : ℕ => phi_del hΩ hp hb hR hτ (hδ n) φm θ hθ S
  have hK' := fun n => hK _ _ _ (hδ n) (h1 n) (h2 n)
  obtain ⟨κ1, hκ1, φ, hφ, hφg⟩ := phs_sub hΩ fun n => (hK' n).1
  obtain ⟨κ2, hκ2, μ, hμ, hμg⟩ := phs_sub hΩ (v := fun n => μn (κ1 n)) fun n => (hK' (κ1 n)).2
  have hκ := hκ2.tendsto_atTop
  have hδ0 : Tendsto (fun n => 1 / (((κ1 (κ2 n) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hκ1.tendsto_atTop.comp hκ)
  exact ⟨φ, μ, fun v => phs_e1 hδ0 (hφ.comp hκ) hμ hμg v fun n => h1 (κ1 (κ2 n)) v,
    phs_e2 hΩ hb hR hθ (φn := fun n => φn (κ1 (κ2 n))) (hφ.comp hκ) (fun w => (hφg w).comp hκ) hμ
      fun n => h2 (κ1 (κ2 n))⟩

end

/-! ### Existence of discrete solutions -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- The temperature after the step stays between positive constants. -/
private theorem sch_tsn (hΩ : Dm Ω) {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ}
    (hR : Sm Ω R Rv M) {θ : VV Ω} (hθ : Pb Ω (inc Ω θ)) (φm φ : VV Ω) :
    Pb Ω (tsn Ω R θ φm φ) := by
  have := conv_finite hΩ.2.1
  obtain ⟨m, B, hm, hB⟩ := hθ
  obtain ⟨w, hw⟩ : ∃ w, w = R (inc Ω φ - inc Ω φm) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ᵐ x ∂𝓛 Ω, |w x| ≤ A := ⟨_, hw ▸ hR.sup _⟩
  have hb : ∀ᵐ x ∂𝓛 Ω, m * Real.exp (-A) ≤ inc Ω θ x * Real.exp (-(w x)) ∧
      inc Ω θ x * Real.exp (-(w x)) ≤ |B| * Real.exp A := by
    filter_upwards [hB, hA] with x h1 h2
    have h3 := abs_le.1 h2
    exact ⟨mul_le_mul h1.1 (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _)
      (hm.le.trans h1.1), mul_le_mul (h1.2.trans (le_abs_self B))
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _) (abs_nonneg _)⟩
  have hf : MemLp (fun x => inc Ω θ x * Real.exp (-(w x))) 2 (𝓛 Ω) := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w).neg))
      (|B| * Real.exp A) ?_
    filter_upwards [hb] with x h1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h1.1)]
    exact h1.2
  refine ⟨m * Real.exp (-A), |B| * Real.exp A, by positivity, ?_⟩
  rw [tsn, ← hw]
  filter_upwards [hb, mk_ae hf] with x h1 h2
  rwa [h2]

/-- The truncated heat source is bounded. -/
private theorem sch_fe (hΩ : Dm Ω) {ε : ℝ} (hε : 0 < ε) (μ : VV Ω) :
    ∀ᵐ x ∂𝓛 Ω, 0 ≤ fe Ω ε μ x ∧ fe Ω ε μ x ≤ 1 / ε := by
  have := conv_finite hΩ.2.1
  have hb : ∀ t : ℝ, 0 ≤ t → 0 ≤ t / (1 + ε * t) ∧ t / (1 + ε * t) ≤ 1 / ε := fun t ht => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hε]
    linarith
  have hb' : ∀ x, 0 ≤ (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2) ∧
      (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2) ≤ 1 / ε :=
    fun x => hb _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hs : AEMeasurable (fun x => ∑ i, gr Ω μ i x ^ 2) (𝓛 Ω) :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (Lp.aestronglyMeasurable (gr Ω μ i)).aemeasurable.pow_const 2
  have hf : MemLp (fun x => (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2)) 2
      (𝓛 Ω) := by
    refine MemLp.of_bound (hs.div ((hs.const_mul ε).const_add 1)).aestronglyMeasurable (1 / ε)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb' x).1]
    exact (hb' x).2
  rw [fe]
  filter_upwards [mk_ae hf] with x h1
  rw [h1]
  exact hb' x

private theorem sch_add {u v : HH Ω} {τ B : ℝ} (hτ : 0 ≤ τ) (hu : Pb Ω u)
    (hv : ∀ᵐ x ∂𝓛 Ω, 0 ≤ v x ∧ v x ≤ B) : Pb Ω (u + τ • v) := by
  obtain ⟨m, M, hm, h⟩ := hu
  refine ⟨m, M + τ * B, hm, ?_⟩
  filter_upwards [h, hv, Lp.coeFn_add u (τ • v), Lp.coeFn_smul τ v] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
  have h5 := mul_nonneg hτ h2.1
  have h6 := mul_le_mul_of_nonneg_left h2.2 hτ
  exact ⟨by linarith, by linarith⟩

/-- The source of the phase equation is bounded. -/
private theorem sch_src (hΩ : Dm Ω) (hp : Asm p) {H Sx : ℝ} (hH : ∀ r, |p.h r| ≤ H) {s : HH Ω}
    (hs : ∀ᵐ x ∂𝓛 Ω, 0 ≤ s x ∧ s x ≤ Sx) (f : HH Ω) :
    ‖Sf p Ω s f‖ ≤ |(p.P * Sx + p.A) * H| * ‖one Ω‖ := by
  have := conv_finite hΩ.2.1
  have h1 : AEStronglyMeasurable (fun x => (p.P * s x - p.A) * p.h (f x)) (𝓛 Ω) :=
    (((Lp.aestronglyMeasurable s).const_mul _).sub aestronglyMeasurable_const).mul
      (hp.hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  refine (mk_mono (g := one Ω) h1 ?_).2
  filter_upwards [hs, mk_ae (Ω := Ω) (f := fun _ => 1) (memLp_const 1)] with x h2 h3
  rw [one, h3, abs_one, mul_one, abs_mul]
  have h4 := mul_nonneg hp.hP.le h2.1
  have h5 := mul_le_mul_of_nonneg_left h2.2 hp.hP.le
  have h6 := hp.hA
  exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hH _) (abs_nonneg _) (by linarith)

/-- The unknowns of one step. -/
private structure sch_St (Ω : Set (Sp 3)) where
  φ : VV Ω
  μ : VV Ω
  θ : VV Ω
  l : VV Ω
  z : VV Ω
  σ : VV Ω
  s : HH Ω
  Θ : HH Ω

/-- The state `a'` follows the state `a`. -/
private structure sch_Rel (p : Par) (Ω : Set (Sp 3)) (b : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (ε τ : ℝ)
    (a a' : sch_St Ω) : Prop where
  seq : ∀ v : VV Ω, ⟪a'.s - a.s, inc Ω v⟫ + τ * ⟪gr Ω a'.σ, gr Ω v⟫ =
    τ * ⟪Ss p Ω a'.s (inc Ω a.φ), inc Ω v⟫
  th : ThS p Ω τ a.Θ a'.θ a'.l a'.z
  e1 : ∀ v : VV Ω, ⟪inc Ω a'.φ - inc Ω a.φ, inc Ω v⟫ + τ * ⟪gr Ω a'.μ, gr Ω v⟫ =
    τ * ⟪Sf p Ω a.s (inc Ω a.φ), inc Ω v⟫
  e2 : Mu p Ω b R a.φ a'.θ a'.φ a'.μ
  Θeq : a'.Θ = tsn Ω R a'.θ a.φ a'.φ + τ • fe Ω ε a'.μ

/-- Bounds of the state. -/
private def sch_Inv (Ω : Set (Sp 3)) (m : ℝ) (a : sch_St Ω) : Prop :=
  Pb Ω a.Θ ∧ ∀ᵐ x ∂𝓛 Ω, 0 ≤ a.s x ∧ a.s x ≤ m

/-- One step of the scheme. -/
private theorem sch_one (hΩ : Dm Ω) (hp : Asm p) {H : ℝ} (hH : ∀ r, |p.h r| ≤ H) {ε τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ * (p.C * H) ≤ 1 / 2) (hε : 0 < ε) {b : ℝ → ℝ} {R : HH Ω →L[ℝ] HH Ω}
    {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) {S0 Sx : ℝ}
    (hS : |(p.P * Sx + p.A) * H| * ‖one Ω‖ ≤ S0)
    (hφ : ∀ (φm θ : VV Ω) (S : HH Ω), ‖S‖ ≤ S0 → Pb Ω (inc Ω θ) →
        ∃ φ μ : VV Ω, (∀ v : VV Ω, ⟪inc Ω φ - inc Ω φm, inc Ω v⟫ + τ * ⟪gr Ω μ, gr Ω v⟫ =
          τ * ⟪S, inc Ω v⟫) ∧ Mu p Ω b R φm θ φ μ) {m : ℝ} (hm : 1 ≤ m) (hmS : m ≤ Sx)
    (a : sch_St Ω) (ha : sch_Inv Ω m a) : ∃ a' : sch_St Ω, a'.s = inc Ω a'.σ ∧
      sch_Rel p Ω b R ε τ a a' ∧ sch_Inv Ω (m * (1 + 2 * (τ * (p.C * H)))) a' := by
  obtain ⟨σ, hσ, hσb⟩ := sig_step hΩ hp hH hτ hτ' hm (inc Ω a.φ) a.s ha.2
  obtain ⟨θ, l, z, hθ⟩ := th_step hΩ hp hτ a.Θ ha.1
  obtain ⟨φ, μ, h1, h2⟩ := hφ a.φ θ (Sf p Ω a.s (inc Ω a.φ))
    ((sch_src hΩ hp hH (ha.2.mono fun x hx => ⟨hx.1, hx.2.trans hmS⟩) _).trans hS) hθ.rng
  exact ⟨⟨φ, μ, θ, l, z, σ, inc Ω σ, tsn Ω R θ a.φ φ + τ • fe Ω ε μ⟩, rfl, ⟨hσ, hθ, h1, h2, rfl⟩,
    sch_add hτ.le (sch_tsn hΩ hR hθ.rng _ _) (sch_fe hΩ hε μ), hσb⟩

/-- Recursion with a step that exists only for `k < N`. -/
private theorem sch_rec {X : Type*} (N : ℕ) (I : ℕ → X → Prop) (J : X → Prop) (Q : X → X → Prop)
    (hJ : ∃ a', J a') (h : ∀ k < N, ∀ a, I k a → ∃ a', J a' ∧ Q a a' ∧ I (k + 1) a') (a0 : X)
    (h0 : I 0 a0) : ∃ f : ℕ → X, f 0 = a0 ∧ (∀ k, J (f (k + 1))) ∧ (∀ k ≤ N, I k (f k)) ∧
      ∀ k < N, Q (f k) (f (k + 1)) := by
  have h1 : ∀ k a, ∃ a', J a' ∧ (k < N → I k a → Q a a' ∧ I (k + 1) a') := fun k a => by
    by_cases hk : k < N ∧ I k a
    · obtain ⟨a', h2, h3⟩ := h k hk.1 a hk.2
      exact ⟨a', h2, fun _ _ => h3⟩
    · obtain ⟨a', h2⟩ := hJ
      exact ⟨a', h2, fun h3 h4 => absurd ⟨h3, h4⟩ hk⟩
  choose g hg hg' using h1
  let f : ℕ → X := fun k => Nat.rec a0 g k
  have h2 : ∀ k ≤ N, I k (f k) := fun k => by
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun hk => (hg' k (f k) hk (ih (Nat.le_of_succ_le hk))).2
  exact ⟨f, rfl, fun k => hg k (f k), h2, fun k hk => (hg' k (f k) hk (h2 k hk.le)).1⟩

private theorem sch_ex (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) {T : ℝ} (hT : 0 < T) :
    ∃ τ0 > 0, ∃ Sx ≥ 1, ∀ τ, 0 < τ → τ ≤ τ0 → ∀ N : ℕ, N * τ ≤ T →
      ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M ε : ℝ),
        Rg p c b Bh → Sm Ω R Rv M → 0 < ε → ∀ (φ0 : VV Ω) (Θ0 σ0 : HH Ω), Pb Ω Θ0 →
          (∀ᵐ x ∂𝓛 Ω, 0 ≤ σ0 x ∧ σ0 x ≤ 1) →
          ∃ φ μ θ l z σ s Θ, Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ := by
  obtain ⟨H, hH0, hH⟩ := hp.hb
  have hx : 0 ≤ p.C * H := mul_nonneg hp.hC.le hH0
  obtain ⟨Sx, hSx⟩ : ∃ Sx, Sx = Real.exp (2 * (p.C * H) * T) := ⟨_, rfl⟩
  obtain ⟨τ1, hτ1, h1⟩ := phi_step hΩ hp hc (|(p.P * Sx + p.A) * H| * ‖one Ω‖)
  refine ⟨min τ1 (1 / (2 * (p.C * H + 1))), lt_min hτ1 (by positivity), Sx,
    hSx ▸ Real.one_le_exp (by positivity),
    fun τ hτ hτ0 N hN b Bh R Rv M ε hb hR hε φ0 Θ0 σ0 hΘ0 hσ0 => ?_⟩
  have hτ' : τ * (p.C * H) ≤ 1 / 2 := by
    have := hτ0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hy : 0 ≤ τ * (p.C * H) := mul_nonneg hτ.le hx
  have hm : ∀ k : ℕ, 1 ≤ (1 + 2 * (τ * (p.C * H))) ^ k := fun k => one_le_pow₀ (by linarith)
  have hmS : ∀ k ≤ N, (1 + 2 * (τ * (p.C * H))) ^ k ≤ Sx := fun k hk => by
    have h2 : 1 + 2 * (τ * (p.C * H)) ≤ Real.exp (2 * (τ * (p.C * H))) := by
      linarith [Real.add_one_le_exp (2 * (τ * (p.C * H)))]
    refine (pow_le_pow_left₀ (by linarith) h2 k).trans ?_
    rw [← Real.exp_nat_mul, hSx]
    refine Real.exp_le_exp.2 ?_
    have h3 : (k : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hτ.le).trans hN
    have h4 := mul_le_mul_of_nonneg_right h3 hx
    linarith
  obtain ⟨f, f0, fJ, fI, fQ⟩ := sch_rec (X := sch_St Ω) N
    (fun k a => sch_Inv Ω ((1 + 2 * (τ * (p.C * H))) ^ k) a) (fun a => a.s = inc Ω a.σ)
    (sch_Rel p Ω b R ε τ) ⟨⟨0, 0, 0, 0, 0, 0, inc Ω 0, 0⟩, rfl⟩ (fun k hk a ha => by
      rw [pow_succ]
      exact sch_one hΩ hp hH hτ hτ' hε hR le_rfl
        (h1 τ hτ (hτ0.trans (min_le_left _ _)) b Bh R Rv M hb hR) (hm k) (hmS k hk.le) a ha)
    ⟨φ0, 0, 0, 0, 0, 0, σ0, Θ0⟩ ⟨hΘ0, by simpa only [pow_zero] using hσ0⟩
  exact ⟨fun k => (f k).φ, fun k => (f k).μ, fun k => (f k).θ, fun k => (f k).l, fun k => (f k).z,
    fun k => (f k).σ, fun k => (f k).s, fun k => (f k).Θ,
    { φi := congrArg sch_St.φ f0
      Θi := congrArg sch_St.Θ f0
      si := congrArg sch_St.s f0
      sσ := fJ
      srng := fun k hk => (fI k hk).2.mono fun x hx => ⟨hx.1, hx.2.trans (hmS k hk)⟩
      seq := fun k hk => (fQ k hk).seq
      Θb := fun k hk => (fI k hk).1
      th := fun k hk => (fQ k hk).th
      e1 := fun k hk => (fQ k hk).e1
      e2 := fun k hk => (fQ k hk).e2
      Θeq := fun k hk => (fQ k hk).Θeq }⟩

end

/-! ### A discrete Gronwall inequality -/

section

/-- Telescoping a one-step inequality. -/
private theorem gro_tel {N : ℕ} {τ : ℝ} {a r : ℕ → ℝ} (h : ∀ k < N, a (k + 1) ≤ a k + τ * r k) :
    ∀ n ≤ N, a n ≤ a 0 + τ * ∑ k ∈ Finset.range n, r k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := h n (by omega)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Discrete Gronwall inequality. -/
private theorem gro_dg {N : ℕ} {A B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ}
    (h : ∀ n ≤ N, a n ≤ A + B * ∑ k ∈ Finset.range n, a k) : ∀ n ≤ N, a n ≤ A * (1 + B) ^ n := by
  have key : ∀ n ≤ N + 1, A + B * ∑ k ∈ Finset.range n, a k ≤ A * (1 + B) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_left ((h n (by omega)).trans h1) hB
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      linarith
  exact fun n hn => (h n hn).trans (key n (by omega))

/-- Scalar inequality for one step of the balance of `e`. -/
private theorem gro_s1 {C Y d m y t Z E E' : ℝ} (hC : 1 ≤ C)
    (hE : E ≤ Y) (hE' : E' ≤ Y) (hm : m ≤ C * (d + 1 + E' + E)) (hy : y ^ 2 ≤ Z)
    (ht : t ≤ C * (y + E)) :
    C * m + d * y + C * t - d ^ 2 ≤ C ^ 4 + 2 * C ^ 2 + 3 * C ^ 2 * Y + (1 + C ^ 2) * Z -
      d ^ 2 / 2 := by
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have h1 : C * m ≤ C ^ 2 * (d + 1 + 2 * Y) := by
    have h := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ C)
    have h' : C ^ 2 * (d + 1 + E' + E) ≤ C ^ 2 * (d + 1 + 2 * Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC2
    linarith
  have h2 : C * t ≤ C ^ 2 * (1 + Z + Y) := by
    have h := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ C)
    have h' : C ^ 2 * (y + E) ≤ C ^ 2 * (1 + Z + Y) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1)]) hC2
    linarith
  have h3 : d * y ≤ d ^ 2 / 4 + Z := by nlinarith [sq_nonneg (d / 2 - y)]
  have h4 : C ^ 2 * d ≤ d ^ 2 / 4 + C ^ 4 := by nlinarith [sq_nonneg (d / 2 - C ^ 2)]
  linarith

/-- The constant bounding the dissipation. -/
private noncomputable def gro_c (T C : ℝ) : ℝ :=
  2 * (C + T * (C ^ 4 + 2 * C ^ 2) + 3 * T * C ^ 2 + (1 + C ^ 2) * C)

private theorem gro_c_pos {T C : ℝ} (hT : 0 < T) (hC : 1 ≤ C) : 0 < gro_c T C := by
  have : 0 < C := by linarith
  unfold gro_c
  positivity

/-- The dissipation is bounded by the energy. -/
private theorem gro_x {T C τ Y : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hτ : 0 < τ) (hY : 0 ≤ Y) {n : ℕ}
    (hn : n * τ ≤ T) {E e d m y t Z : ℕ → ℝ} (he : 0 ≤ e n) (he0 : e 0 ≤ C)
    (hE : ∀ k ≤ n, E k ≤ Y)
    (h2 : ∀ k < n, m (k + 1) ≤ C * (d (k + 1) + 1 + E (k + 1) + E k))
    (h3 : ∀ k < n, e (k + 1) + τ * d (k + 1) ^ 2 ≤ e k + τ * (C * m (k + 1) +
      d (k + 1) * y (k + 1) + C * t (k + 1)))
    (h4 : ∀ k < n, y (k + 1) ^ 2 ≤ Z (k + 1))
    (h5 : ∀ k < n, t (k + 1) ≤ C * (y (k + 1) + E k))
    (h6 : τ * ∑ k ∈ Finset.range n, Z (k + 1) ≤ C * (1 + E n)) :
    τ * ∑ k ∈ Finset.range n, d (k + 1) ^ 2 ≤ gro_c T C * (1 + Y) := by
  have h := gro_tel (N := n) (τ := τ) (a := e) (r := fun k => C ^ 4 + 2 * C ^ 2 + 3 * C ^ 2 * Y +
    (1 + C ^ 2) * Z (k + 1) - 1 / 2 * d (k + 1) ^ 2) (fun k hk => by
      have h7 := mul_le_mul_of_nonneg_left (gro_s1 hC (hE k hk.le) (hE (k + 1) hk) (h2 k hk)
        (h4 k hk) (h5 k hk)) hτ.le
      have h8 := h3 k hk
      linarith) n le_rfl
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hC0 : 0 < C := by linarith
  have h7 : (n * τ) * (C ^ 4 + 2 * C ^ 2 + 3 * C ^ 2 * Y) ≤
      T * (C ^ 4 + 2 * C ^ 2 + 3 * C ^ 2 * Y) := mul_le_mul_of_nonneg_right hn (by positivity)
  have h8 : (1 + C ^ 2) * (τ * ∑ k ∈ Finset.range n, Z (k + 1)) ≤ (1 + C ^ 2) * (C * (1 + Y)) :=
    mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left
      (by linarith [hE n le_rfl]) hC0.le)) (by positivity)
  have h9 : 0 ≤ C * Y + T * (C ^ 4 + 2 * C ^ 2) * Y + 3 * T * C ^ 2 := by positivity
  unfold gro_c
  linarith

/-- The energy inequality in terms of the maximal energy. -/
private theorem gro_e {T C τ Y : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hτ : 0 < τ) {n : ℕ}
    (hn : n * τ ≤ T) {E d m : ℕ → ℝ} (hE0 : E 0 ≤ C)
    (h1 : ∀ k < n, E (k + 1) ≤ E k + τ * (C * m (k + 1)))
    (h2 : ∀ k < n, m (k + 1) ≤ C * (d (k + 1) + 1 + E (k + 1) + E k))
    (hx : τ * ∑ k ∈ Finset.range n, d (k + 1) ^ 2 ≤ gro_c T C * (1 + Y)) :
    E n ≤ C + (1 + Y) / 4 + gro_c T C * C ^ 4 * T + C ^ 2 * T +
      C ^ 2 * (τ * ∑ k ∈ Finset.range n, (E (k + 1) + E k)) := by
  have hC0 : 0 < C := by linarith
  have hc := gro_c_pos hT hC
  set c := gro_c T C
  have h := gro_tel (N := n) (τ := τ) (a := fun k => c * E k) (r := fun k =>
    (c ^ 2 * C ^ 4 + c * C ^ 2) + (1 / 4 * d (k + 1) ^ 2 + c * C ^ 2 * (E (k + 1) + E k)))
    (fun k hk => by
      have h3 := mul_le_mul_of_nonneg_left (h2 k hk) hC0.le
      have h4 : c * (C * m (k + 1)) ≤ c ^ 2 * C ^ 4 + c * C ^ 2 + (1 / 4 * d (k + 1) ^ 2 +
          c * C ^ 2 * (E (k + 1) + E k)) := by
        have h5 := mul_le_mul_of_nonneg_left h3 hc.le
        nlinarith [sq_nonneg (d (k + 1) / 2 - c * C ^ 2)]
      have h6 := mul_le_mul_of_nonneg_left (h1 k hk) hc.le
      have h7 := mul_le_mul_of_nonneg_left h4 hτ.le
      linarith) n le_rfl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h ⊢
  have h7 : (n * τ) * (c ^ 2 * C ^ 4 + c * C ^ 2) ≤ T * (c ^ 2 * C ^ 4 + c * C ^ 2) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h8 := mul_le_mul_of_nonneg_left hE0 hc.le
  refine le_of_mul_le_mul_left ?_ hc
  linarith

/-- Bound for the squares of `m`. -/
private theorem gro_m {C K d m E E' : ℝ} (hC : 1 ≤ C) (hm0 : 0 ≤ m)
    (hE : E ≤ K) (hE' : E' ≤ K) (hm : m ≤ C * (d + 1 + E' + E)) :
    m ^ 2 ≤ 2 * C ^ 2 * d ^ 2 + 2 * C ^ 2 * (1 + 2 * K) ^ 2 := by
  have h1 : m ≤ C * (d + (1 + 2 * K)) := hm.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h2 : m ^ 2 ≤ (C * (d + (1 + 2 * K))) ^ 2 := pow_le_pow_left₀ hm0 h1 2
  have h3 : C ^ 2 * (d + (1 + 2 * K)) ^ 2 ≤ C ^ 2 * (2 * d ^ 2 + 2 * (1 + 2 * K) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d - (1 + 2 * K))]) (sq_nonneg C)
  linarith

private theorem gro {T C : ℝ} (hT : 0 < T) (hC : 1 ≤ C) : ∃ τ0 > 0, ∃ K : ℝ, ∀ (τ : ℝ) (N : ℕ),
    0 < τ →
    τ ≤ τ0 → N * τ ≤ T → ∀ E e d m y t Z : ℕ → ℝ, (∀ k, 0 ≤ E k ∧ 0 ≤ e k ∧ e k ≤ E k ∧ 0 ≤ d k ∧
      0 ≤ m k ∧ 0 ≤ y k ∧ 0 ≤ t k ∧ 0 ≤ Z k) → E 0 ≤ C →
      (∀ k < N, E (k + 1) ≤ E k + τ * (C * m (k + 1))) →
      (∀ k < N, m (k + 1) ≤ C * (d (k + 1) + 1 + E (k + 1) + E k)) →
      (∀ k < N, e (k + 1) + τ * d (k + 1) ^ 2 ≤ e k + τ * (C * m (k + 1) + d (k + 1) * y (k + 1) +
        C * t (k + 1))) →
      (∀ k < N, y (k + 1) ^ 2 ≤ Z (k + 1)) →
      (∀ k < N, t (k + 1) ≤ C * (y (k + 1) + E k)) →
      (∀ n ≤ N, τ * ∑ k ∈ Finset.range n, Z (k + 1) ≤ C * (1 + E n)) →
      (∀ k ≤ N, E k ≤ K) ∧ τ * ∑ k ∈ Finset.range N, d (k + 1) ^ 2 ≤ K ∧
        τ * ∑ k ∈ Finset.range N, m (k + 1) ^ 2 ≤ K ∧ τ * ∑ k ∈ Finset.range N, Z (k + 1) ≤ K := by
  have hC0 : 0 < C := by linarith
  have hc := gro_c_pos hT hC
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (C + 1 / 4 + gro_c T C * C ^ 4 * T + C ^ 2 * T) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = A * Real.exp (4 * C ^ 2 * T) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hk1 : 0 < gro_c T C * (1 + K) := by positivity
  have hk2 : 0 < 2 * C ^ 2 * (gro_c T C * (1 + K)) + T * (2 * C ^ 2 * (1 + 2 * K) ^ 2) := by
    positivity
  have hk3 : 0 < C * (1 + K) := by positivity
  refine ⟨1 / (8 * C ^ 2), by positivity, K + gro_c T C * (1 + K) + (2 * C ^ 2 * (gro_c T C *
    (1 + K)) + T * (2 * C ^ 2 * (1 + 2 * K) ^ 2)) + C * (1 + K), ?_⟩
  intro τ N hτ hτ0 hN E e d m y t Z hp hE0 h1 h2 h3 h4 h5 h6
  have hτ1 : 8 * C ^ 2 * τ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hτ0
    linarith
  have hnT : ∀ n ≤ N, (n * τ : ℝ) ≤ T := fun n hn =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hτ.le).trans hN
  have hX : ∀ n ≤ N, ∀ Y : ℝ, 0 ≤ Y → (∀ k ≤ n, E k ≤ Y) →
      τ * ∑ k ∈ Finset.range n, d (k + 1) ^ 2 ≤ gro_c T C * (1 + Y) := fun n hn Y hY hEY =>
    gro_x hT hC hτ hY (hnT n hn) (hp n).2.1 ((hp 0).2.2.1.trans hE0) hEY
      (fun k hk => h2 k (hk.trans_le hn)) (fun k hk => h3 k (hk.trans_le hn))
      (fun k hk => h4 k (hk.trans_le hn)) (fun k hk => h5 k (hk.trans_le hn)) (h6 n hn)
  have hEY : ∀ {k n : ℕ}, k ≤ n → E k ≤ partialSups E n := fun hk => le_partialSups_of_le E hk
  have hY0 : ∀ n, 0 ≤ partialSups E n := fun n => (hp 0).1.trans (hEY (Nat.zero_le n))
  have hY : ∀ n ≤ N, partialSups E n ≤ A + (4 * C ^ 2 * τ) *
      ∑ k ∈ Finset.range n, partialSups E k := by
    intro n hn
    have hs : ∑ k ∈ Finset.range n, partialSups E (k + 1) ≤
        ∑ k ∈ Finset.range n, partialSups E k + partialSups E n := by
      have := Finset.sum_range_succ' (fun k => partialSups E k) n
      rw [Finset.sum_range_succ] at this
      linarith [hY0 0]
    have hj : ∀ j ≤ n, E j ≤ A / 2 + partialSups E n / 4 + C ^ 2 * (τ *
        (2 * ∑ k ∈ Finset.range n, partialSups E k + partialSups E n)) := by
      intro j hjn
      have h7 := gro_e hT hC hτ (hnT j (hjn.trans hn)) hE0
        (fun k hk => h1 k (hk.trans_le (hjn.trans hn)))
        (fun k hk => h2 k (hk.trans_le (hjn.trans hn)))
        (hX j (hjn.trans hn) _ (hY0 n) fun k hk => hEY (hk.trans hjn))
      have h8 : ∑ k ∈ Finset.range j, (E (k + 1) + E k) ≤
          2 * ∑ k ∈ Finset.range n, partialSups E k + partialSups E n := by
        calc ∑ k ∈ Finset.range j, (E (k + 1) + E k)
            ≤ ∑ k ∈ Finset.range n, (E (k + 1) + E k) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn)
                fun k _ _ => add_nonneg (hp _).1 (hp _).1
          _ ≤ ∑ k ∈ Finset.range n, (partialSups E (k + 1) + partialSups E k) :=
              Finset.sum_le_sum fun k _ => add_le_add (hEY le_rfl) (hEY le_rfl)
          _ ≤ _ := by
              rw [Finset.sum_add_distrib]
              linarith
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hτ.le) (sq_nonneg C)
      linarith
    have h7 := partialSups_le E n _ hj
    have h8 := mul_le_mul_of_nonneg_right hτ1 (hY0 n)
    linarith [hY0 n]
  have hE : ∀ k ≤ N, E k ≤ K := by
    intro k hk
    refine (hEY le_rfl).trans ((gro_dg (by positivity) hY k hk).trans ?_)
    rw [hK]
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    calc (1 + 4 * C ^ 2 * τ) ^ k ≤ Real.exp (4 * C ^ 2 * τ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * C ^ 2 * τ)]) k
      _ = Real.exp (4 * C ^ 2 * (k * τ)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hnT k hk) (by positivity))
  have hd := hX N le_rfl K hK0.le hE
  have hm : τ * ∑ k ∈ Finset.range N, m (k + 1) ^ 2 ≤
      2 * C ^ 2 * (gro_c T C * (1 + K)) + T * (2 * C ^ 2 * (1 + 2 * K) ^ 2) := by
    have h7 : ∑ k ∈ Finset.range N, m (k + 1) ^ 2 ≤ ∑ k ∈ Finset.range N,
        (2 * C ^ 2 * d (k + 1) ^ 2 + 2 * C ^ 2 * (1 + 2 * K) ^ 2) :=
      Finset.sum_le_sum fun k hk => by
        have hk := Finset.mem_range.1 hk
        exact gro_m hC (hp _).2.2.2.2.1 (hE k hk.le) (hE (k + 1) hk) (h2 k hk)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hτ.le
    have h9 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * C ^ 2)
    have h10 := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2 * C ^ 2 * (1 + 2 * K) ^ 2)
    linarith
  have hz : τ * ∑ k ∈ Finset.range N, Z (k + 1) ≤ C * (1 + K) := (h6 N le_rfl).trans
    (mul_le_mul_of_nonneg_left (by linarith [hE N le_rfl]) hC0.le)
  exact ⟨fun k hk => by linarith [hE k hk], by linarith, by linarith, by linarith⟩

end

/-! ### Uniform estimates -/

section

variable {Ω : Set (Sp 3)} {p : Par}

section Est

local notation "𝓥" => (Measure.restrict volume Ω : Measure (Sp 3))
local notation "𝓡" => Finset.range

/-- Volume of the domain. -/
private noncomputable def est_V (Ω : Set (Sp 3)) : ℝ := (𝓛 Ω).real univ

private theorem est_V0 : 0 ≤ est_V Ω := measureReal_nonneg

private theorem est_ml {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc

private theorem est_mr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc

private theorem est_him (f g : HH Ω) : Integrable (fun x => f x * g x) 𝓥 :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private theorem est_hsq (f : HH Ω) : ‖f‖ ^ 2 = ∫ x in Ω, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hh_inner]
  exact integral_congr_ae (.of_forall fun x => by simp [sq])

private theorem est_hsi (f : HH Ω) : Integrable (fun x => f x ^ 2) 𝓥 :=
  (Lp.memLp f).integrable_sq

private theorem est_ksq (w : KK Ω) : ‖w‖ ^ 2 = ∫ x in Ω, ∑ i, w i x ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ fun i _ => est_hsi (w i)]
  exact Finset.sum_congr rfl fun i _ => est_hsq (w i)

private theorem est_ksi (w : KK Ω) : Integrable (fun x => ∑ i, w i x ^ 2) 𝓥 :=
  integrable_finsetSum _ fun i _ => est_hsi (w i)

private theorem est_kin (v w : KK Ω) : ⟪v, w⟫ = ∫ x in Ω, ∑ i, v i x * w i x := by
  rw [PiLp.inner_apply, integral_finsetSum _ fun i _ => est_him (v i) (w i)]
  exact Finset.sum_congr rfl fun i _ => hh_inner (v i) (w i)

private theorem est_pos {u : HH Ω} (hu : Pb Ω u) : ∀ᵐ x ∂𝓥, 0 < u x := by
  obtain ⟨m, M, hm, h⟩ := hu
  exact h.mono fun x hx => hm.trans_le hx.1

private theorem est_ai (u : HH Ω) : ∫ x in Ω, u x ≤ ∫ x in Ω, |u x| :=
  (le_abs_self _).trans abs_integral_le_integral_abs

private theorem est_i0 {u : HH Ω} (hu : Pb Ω u) : 0 ≤ ∫ x in Ω, u x :=
  integral_nonneg_of_ae ((est_pos hu).mono fun _ h => h.le)

variable {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M ε τ : ℝ} {g : HH Ω}
  {φm φ μ θ l z : VV Ω}

local notation "𝓦" => inc Ω φ - inc Ω φm
local notation "𝓠" => PP Ω (Par.q p) l z (fun _ => 1)

private theorem est_Eph {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (φ : VV Ω) :
    0 ≤ Eph p Ω c Bh φ ∧ (∫ x in Ω, Wp p c Bh (inc Ω φ x)) ≤ Eph p Ω c Bh φ ∧
      ‖gr Ω φ‖ ^ 2 ≤ 2 * Eph p Ω c Bh φ := by
  have h1 : 0 ≤ ∫ x in Ω, Wp p c Bh (inc Ω φ x) := integral_nonneg fun x => hb.pos _
  have h2 := sq_nonneg ‖gr Ω φ‖
  unfold Eph
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem est_Rone (hΩ : Dm Ω) (hR : Sm Ω R Rv M) (u : HH Ω) :
    ∫ x in Ω, R u x = ∫ x in Ω, u x := by
  obtain ⟨o, h1, h2⟩ := cst_ex hΩ 1
  have h3 : ∀ v : HH Ω, ⟪v, inc Ω o⟫ = ∫ x in Ω, v x := fun v => by
    rw [hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hx, mul_one]
  rw [← h3, ← h3, hR.sym, hR.ker o h2]

private theorem est_ent (hΩ : Dm Ω) (h : ThS p Ω τ g θ l z) :
    (∫ x in Ω, Real.log (g x)) + τ * 𝓠 ≤ ∫ x in Ω, inc Ω l x := by
  obtain ⟨o, h1, h2⟩ := cst_ex hΩ 1
  have h0 : ∀ i, ∀ᵐ x ∂𝓥, gr Ω o i x = 0 := fun i => by
    rw [h2]
    exact Lp.coeFn_zero ℝ 2 𝓥
  have h3 := h.ent o ⟨1, h1.mono fun x hx => by simp [hx], fun i => (h0 i).mono fun x hx => by
    simp [hx]⟩ (h1.mono fun x hx => by simp [hx])
  have e1 : ∫ x in Ω, Real.log (g x) * inc Ω o x = ∫ x in Ω, Real.log (g x) :=
    integral_congr_ae (h1.mono fun x hx => by simp [hx])
  have e2 : ∫ x in Ω, inc Ω l x * inc Ω o x = ∫ x in Ω, inc Ω l x :=
    integral_congr_ae (h1.mono fun x hx => by simp [hx])
  have e3 : PP Ω p.q l z (inc Ω o) = 𝓠 :=
    integral_congr_ae (h1.mono fun x hx => by simp [hx])
  have e4 : (JJ Ω p.q l z fun i => gr Ω o i) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_all_iff.2 h0] with x hx
    simp [hx]
  rw [e1, e2, e3, e4] at h3
  linarith

private theorem est_sl {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.log a + b / (a + b) ≤ Real.log (a + b) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha (add_pos_of_pos_of_nonneg ha hb))
  rw [Real.log_div ha.ne' (by positivity)] at h1
  have h2 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self (by positivity)]
  linarith

private theorem est_ps {q r : ℝ} (hq : 2 ≤ q) (hr : 0 < r) (a : ℝ) :
    a ^ 2 ≤ (a / r) ^ 2 + 4 / q ^ 2 * (q / 2 * r ^ (q / 2 - 1) * a) ^ 2 := by
  have h1 : 1 ≤ (r⁻¹) ^ 2 + (r ^ (q / 2 - 1)) ^ 2 := by
    rcases le_total r 1 with h | h
    · nlinarith [one_le_inv₀ hr |>.2 h, sq_nonneg (r ^ (q / 2 - 1))]
    · nlinarith [Real.one_le_rpow h (by linarith : 0 ≤ q / 2 - 1), sq_nonneg r⁻¹]
  have h2 : 4 / q ^ 2 * (q / 2 * r ^ (q / 2 - 1) * a) ^ 2 = (r ^ (q / 2 - 1)) ^ 2 * a ^ 2 := by
    field_simp
    ring
  rw [h2, div_eq_mul_inv]
  nlinarith [est_mr h1 (sq_nonneg a)]

private theorem est_Z0 (q : ℝ) (l z : VV Ω) : 0 ≤ PP Ω q l z fun _ => 1 :=
  integral_nonneg fun x => by
    have h1 : 0 ≤ ∑ i, gr Ω l i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, gr Ω z i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    change 0 ≤ (_ + _) * (1 : ℝ)
    positivity

private theorem est_gz (hq : 2 ≤ p.q) (h : ThS p Ω τ g θ l z) :
    ‖gr Ω θ‖ ^ 2 ≤ 𝓠 ∧ ‖gr Ω l‖ ^ 2 ≤ 𝓠 ∧
      ‖gr Ω z‖ ^ 2 ≤ p.q ^ 2 / 4 * 𝓠 := by
  have i1 := est_ksi (gr Ω l)
  have i2 := (est_ksi (gr Ω z)).const_mul (4 / p.q ^ 2)
  have e1 : 𝓠 = ‖gr Ω l‖ ^ 2 + 4 / p.q ^ 2 * ‖gr Ω z‖ ^ 2 := by
    rw [est_ksq, est_ksq, ← integral_const_mul, ← integral_add i1 i2]
    simp only [PP, mul_one]
  have h1 : 0 ≤ 4 / p.q ^ 2 * ‖gr Ω z‖ ^ 2 := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · rw [est_ksq]
    simp only [PP, mul_one]
    refine integral_mono_ae (est_ksi _) (i1.add i2) ?_
    filter_upwards [ae_all_iff.2 h.lgr, ae_all_iff.2 h.zgr, est_pos h.rng] with x a1 a2 a3
    change ∑ i, gr Ω θ i x ^ 2 ≤ ∑ i, gr Ω l i x ^ 2 + 4 / p.q ^ 2 * ∑ i, gr Ω z i x ^ 2
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [a1, a2]
    exact est_ps hq a3 _
  · have h2 : p.q ^ 2 / 4 * (4 / p.q ^ 2 * ‖gr Ω z‖ ^ 2) = ‖gr Ω z‖ ^ 2 := by
      field_simp
    rw [e1, mul_add, h2]
    have : 0 ≤ p.q ^ 2 / 4 * ‖gr Ω l‖ ^ 2 := by positivity
    linarith

/-- The new temperature, almost everywhere. -/
private theorem est_G {G : HH Ω} (hG : G = tsn Ω R θ φm φ + τ • fe Ω ε μ) :
    ∀ᵐ x ∂𝓥, G x = tsn Ω R θ φm φ x + τ * fe Ω ε μ x := by
  rw [hG]
  filter_upwards [Lp.coeFn_add (tsn Ω R θ φm φ) (τ • fe Ω ε μ),
    Lp.coeFn_smul τ (fe Ω ε μ)] with x a1 a2
  rw [a1, Pi.add_apply, a2, Pi.smul_apply, smul_eq_mul]

private theorem est_grle (u : VV Ω) : ‖gr Ω u‖ ≤ ‖u‖ := by
  have := vv_nsq u
  exact abs_le_of_sq_le_sq' (by linarith only [this, sq_nonneg ‖inc Ω u‖]) (norm_nonneg u) |>.2

private theorem est_mono {b : ℝ → ℝ} (hb : Monotone b) {φ v : VV Ω}
    (hv : ∀ i, ∀ᵐ x ∂𝓥, gr Ω v i x = deriv b (inc Ω φ x) * gr Ω φ i x) :
    0 ≤ ⟪gr Ω φ, gr Ω v⟫ := by
  rw [est_kin]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_all_iff.2 hv] with x hx
  refine Finset.sum_nonneg fun i _ => ?_
  rw [hx]
  have := mul_nonneg (hb.deriv_nonneg (x := inc Ω φ x)) (mul_self_nonneg (gr Ω φ i x))
  linarith only [this]

private theorem est_sum {K T α β τ : ℝ} {N : ℕ} {a Z : ℕ → ℝ} (hτ : 0 < τ) (hN : N * τ ≤ T)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∀ k < N, a k ≤ α * Z k + β)
    (hZ : τ * ∑ k ∈ 𝓡 N, Z k ≤ K) :
    τ * ∑ k ∈ 𝓡 N, a k ≤ α * K + β * T := by
  have h1 : ∑ k ∈ 𝓡 N, a k ≤ α * (∑ k ∈ 𝓡 N, Z k) + N * β := by
    refine (Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := est_ml h1 hτ.le
  have h3 := est_ml hZ hα
  have h4 := est_ml hN hβ
  linarith

private theorem est_one {K τ : ℝ} {N : ℕ} {a : ℕ → ℝ} (hτ : 0 < τ) (h0 : ∀ k, 0 ≤ a k)
    (h : τ * ∑ k ∈ 𝓡 N, a k ≤ K) {k : ℕ} (hk : k < N) : τ * a k ≤ K :=
  (est_ml (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 hk))
    hτ.le).trans h

private theorem est_sq2 {x a b C : ℝ} (hx : 0 ≤ x) (h : x ≤ C * (a + b)) :
    x ^ 2 ≤ 2 * C ^ 2 * a ^ 2 + 2 * C ^ 2 * b ^ 2 := by
  have h1 : x ^ 2 ≤ (C * (a + b)) ^ 2 := pow_le_pow_left₀ hx h 2
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (a - b))]

private theorem est_nn {x K : ℝ} (h : x ^ 2 ≤ 2 * K) (hK : 1 ≤ K) : x ≤ 2 * K := by
  nlinarith [sq_nonneg (x - 1)]

private theorem est_dp {x τ d S K B : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hS : 0 ≤ S)
    (hB : 0 ≤ B) (hK : 1 ≤ K) (hdK : τ * d ^ 2 ≤ K) (h : x ≤ τ * (d * B) + τ * (S * B)) :
    x ≤ (K + S) * B * √τ := by
  have h1 := Real.sqrt_nonneg τ
  have h2 := Real.sq_sqrt hτ.le
  have h3 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have h4 : √τ * d ≤ K := by
    have : (√τ * d) ^ 2 ≤ K := by rw [mul_pow, h2]; exact hdK
    nlinarith [sq_nonneg (√τ * d - 1)]
  have h5 := est_mr h4 (mul_nonneg hB h1)
  have h6 := est_mr h3 (mul_nonneg (mul_nonneg hS hB) h1)
  have h7 : x ≤ √τ ^ 2 * (d * B) + √τ ^ 2 * (S * B) := by rwa [h2]
  linarith

variable [IsFiniteMeasure (𝓛 Ω)]

private theorem est_hint (f : HH Ω) : Integrable f 𝓥 := (Lp.memLp f).integrable one_le_two

/-- Logarithms of functions with values between two positive constants. -/
private theorem est_log {u : HH Ω} (hu : Pb Ω u) :
    Integrable (fun x => Real.log (u x)) 𝓥 := by
  obtain ⟨m, M, hm, h⟩ := hu
  refine Integrable.of_bound (Real.measurable_log.comp_aemeasurable
    (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
    (max |Real.log m| |Real.log M|) (h.mono fun x hx => ?_)
  exact abs_le_max_abs_abs (Real.log_le_log hm hx.1) (Real.log_le_log (hm.trans_le hx.1) hx.2)

private theorem est_logle {u : HH Ω} (hu : Pb Ω u) :
    ∫ x in Ω, Real.log (u x) ≤ ∫ x in Ω, u x :=
  integral_mono_ae (est_log hu) (est_hint u) ((est_pos hu).mono fun _ h => Real.log_le_self h.le)

private theorem est_Wi {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh) (u : HH Ω) :
    Integrable (fun x => Wp p c Bh (u x)) 𝓥 := by
  obtain ⟨L, hL⟩ := hb.lip
  have h1 : ∀ r, |Bh r| ≤ L * r ^ 2 := fun r => by
    have h2 := (convex_uIcc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Bh)
      (f' := b) (C := L * |r|) (fun x _ => (hb.dB x).hasDerivWithinAt) (fun x hx => ?_)
      left_mem_uIcc right_mem_uIcc
    · simpa [hb.zB, mul_assoc, ← sq] using h2
    · have h3 : |b x| ≤ L * |x| := by simpa [hb.z, Real.dist_eq] using hL.dist_le_mul x 0
      exact h3.trans (est_ml (by simpa using abs_sub_left_of_mem_uIcc hx) L.2)
  have hc : Continuous (Wp p c Bh) := by
    have : Continuous Bh := continuous_iff_continuousAt.2 fun r => (hb.dB r).continuousAt
    unfold Wp
    fun_prop
  refine (((est_hsi u).const_mul (L + |p.lam / 2|)).add (integrable_const |c|)).mono'
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) (.of_forall fun x => ?_)
  change |Bh (u x) - p.lam / 2 * u x ^ 2 + c| ≤ (L + |p.lam / 2|) * u x ^ 2 + |c|
  have h3 : |p.lam / 2 * u x ^ 2| = |p.lam / 2| * u x ^ 2 := by rw [abs_mul, abs_sq]
  linarith [h1 (u x), abs_add_le (Bh (u x) - p.lam / 2 * u x ^ 2) c,
    abs_sub (Bh (u x)) (p.lam / 2 * u x ^ 2)]

private theorem est_phi1 {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh)
    (u : HH Ω) : ∫ x in Ω, |u x| ≤ c * (est_V Ω + ∫ x in Ω, Wp p c Bh (u x)) := by
  have h1 : ∫ x in Ω, |u x| ≤ ∫ x in Ω, c * (1 + Wp p c Bh (u x)) :=
    integral_mono (est_hint u).abs (((integrable_const 1).add (est_Wi hb u)).const_mul c)
      fun x => hb.gr (u x)
  rwa [integral_const_mul, integral_add (integrable_const 1) (est_Wi hb u), integral_const,
    smul_eq_mul, mul_one] at h1

private theorem est_sr (hp : Asm p) (Sx a b a' b' : ℝ) : ∃ S0 : ℝ, 0 ≤ S0 ∧ ∀ s f : HH Ω,
    (∀ᵐ x ∂𝓥, 0 ≤ s x ∧ s x ≤ Sx) →
      ‖mk Ω fun x => (a * s x + b) * p.h (f x) + (a' * s x + b')‖ ≤ S0 := by
  obtain ⟨H, hH0, hH⟩ := hp.hb
  refine ⟨_, by positivity, fun s f h => Lp.norm_le_of_ae_bound (C := (|a| * |Sx| + |b|) * H +
    (|a'| * |Sx| + |b'|)) (by positivity) ?_⟩
  have m1 := Lp.aestronglyMeasurable s
  have k : ∀ᵐ x ∂𝓥, |(a * s x + b) * p.h (f x) + (a' * s x + b')| ≤
      (|a| * |Sx| + |b|) * H + (|a'| * |Sx| + |b'|) := by
    filter_upwards [h] with x hx
    have h1 : |s x| ≤ |Sx| := abs_le_abs_of_nonneg hx.1 hx.2
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
    · rw [abs_mul]
      refine mul_le_mul ((abs_add_le _ _).trans ?_) (hH _) (abs_nonneg _) (by positivity)
      rw [abs_mul]
      gcongr
    · rw [abs_mul]
      gcongr
  filter_upwards [k, mk_ae (MemLp.of_bound (((m1.const_mul a).add aestronglyMeasurable_const).mul
    (hp.hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) |>.add
    ((m1.const_mul a').add aestronglyMeasurable_const)) _ k)] with x h1 h2
  exact (congrArg norm h2).trans_le h1

private theorem est_src (hp : Asm p) (Sx : ℝ) : ∃ S0 : ℝ, 0 ≤ S0 ∧ ∀ s f : HH Ω,
    (∀ᵐ x ∂𝓥, 0 ≤ s x ∧ s x ≤ Sx) →
      ‖Sf p Ω s f‖ ≤ S0 ∧ ‖Ss p Ω s f‖ ≤ S0 ∧ ‖s‖ ≤ S0 := by
  obtain ⟨A, hA, h1⟩ := est_sr (Ω := Ω) hp Sx p.P (-p.A) 0 0
  obtain ⟨B, hB, h2⟩ := est_sr (Ω := Ω) hp Sx (-p.C) 0 (-p.B) (p.B * p.sB)
  obtain ⟨D, hD, h3⟩ := est_sr (Ω := Ω) hp Sx 0 0 1 0
  refine ⟨A + B + D, by positivity, fun s f h => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) ((h1 s f h).trans (by linarith))
    simp [Sf, sub_eq_add_neg]
  · refine le_trans (le_of_eq ?_) ((h2 s f h).trans (by linarith))
    exact congrArg (‖mk Ω ·‖) (funext fun x => by ring)
  · refine le_trans (le_of_eq ?_) ((h3 s f h).trans (by linarith))
    simp [mk_coe]

private theorem est_tsn (hR : Sm Ω R Rv M) (hθ : Pb Ω (inc Ω θ)) :
    ∀ᵐ x ∂𝓥, tsn Ω R θ φm φ x =
      inc Ω θ x * Real.exp (-(R (𝓦) x)) := by
  obtain ⟨m, K, hm, h⟩ := hθ
  refine mk_ae (MemLp.of_bound ((Lp.aestronglyMeasurable _).mul
    (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _).neg))
    (K * Real.exp (M * ‖𝓦‖)) ?_)
  filter_upwards [h, hR.sup (𝓦)] with x hx h1
  rw [norm_mul, Real.norm_of_nonneg (hm.trans_le hx.1).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul hx.2 (Real.exp_le_exp.2 (by linarith [neg_abs_le (R (𝓦) x)]))
    (Real.exp_pos _).le ((hm.trans_le hx.1).le.trans hx.2)

private theorem est_fe (hε : 0 < ε) (μ : VV Ω) : ∀ᵐ x ∂𝓥,
    0 ≤ fe Ω ε μ x ∧ fe Ω ε μ x ≤ ∑ i, gr Ω μ i x ^ 2 := by
  have hm := (est_ksi (gr Ω μ)).aestronglyMeasurable
  have h0 : ∀ x, 0 ≤ ∑ i, gr Ω μ i x ^ 2 := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : fe Ω ε μ =ᵐ[𝓥]
      fun x => (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2) := by
    refine mk_ae (MemLp.of_bound (hm.div₀ (aestronglyMeasurable_const.add (hm.const_mul ε)))
      (1 / ε) (.of_forall fun x => ?_))
    have h2 := h0 x
    have h3 : 0 ≤ ε * ∑ i, gr Ω μ i x ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hε]
    linarith
  filter_upwards [h1] with x hx
  have h2 := h0 x
  have h3 : 0 ≤ ε * ∑ i, gr Ω μ i x ^ 2 := by positivity
  rw [hx]
  exact ⟨by positivity, div_le_self h2 (by linarith)⟩

private theorem est_fei (hε : 0 < ε) (μ : VV Ω) :
    0 ≤ ∫ x in Ω, fe Ω ε μ x ∧ ∫ x in Ω, fe Ω ε μ x ≤ ‖gr Ω μ‖ ^ 2 := by
  have h := est_fe hε μ
  refine ⟨integral_nonneg_of_ae (h.mono fun _ h => h.1), ?_⟩
  rw [est_ksq]
  exact integral_mono_ae (est_hint _) (est_ksi _) (h.mono fun _ h => h.2)

private theorem est_del (hR : Sm Ω R Rv M) (hθ : Pb Ω (inc Ω θ)) :
    (∫ x in Ω, inc Ω θ x) - (∫ x in Ω, tsn Ω R θ φm φ x) ≤
      ⟪inc Ω θ, R (𝓦)⟫ := by
  rw [hh_inner, ← integral_sub (est_hint (inc Ω θ)) (est_hint (tsn Ω R θ φm φ))]
  refine integral_mono_ae ((est_hint _).sub (est_hint _)) (est_him _ _) ?_
  filter_upwards [est_tsn hR hθ (φ := φ) (φm := φm), est_pos hθ] with x h1 h2
  change inc Ω θ x - tsn Ω R θ φm φ x ≤ _
  rw [h1]
  nlinarith [Real.add_one_le_exp (-(R (𝓦) x))]

private theorem est_mass {G : HH Ω} (hG : G = tsn Ω R θ φm φ + τ • fe Ω ε μ) :
    ∫ x in Ω, G x = (∫ x in Ω, tsn Ω R θ φm φ x) + τ * ∫ x in Ω, fe Ω ε μ x := by
  rw [← integral_const_mul, ← integral_add (est_hint (tsn Ω R θ φm φ))
    ((est_hint (fe Ω ε μ)).const_mul τ)]
  exact integral_congr_ae (est_G hG)

private theorem est_entl (hΩ : Dm Ω) (hR : Sm Ω R Rv M) (hε : 0 < ε) (hτ : 0 < τ)
    (h : ThS p Ω τ g θ l z) {G : HH Ω} (hG : Pb Ω G)
    (hGe : G = tsn Ω R θ φm φ + τ • fe Ω ε μ) :
    0 ≤ ∫ x in Ω, fe Ω ε μ x / G x ∧
    (∫ x in Ω, inc Ω l x) + (∫ x in Ω, inc Ω φm x) + τ * ∫ x in Ω, fe Ω ε μ x / G x ≤
      (∫ x in Ω, Real.log (G x)) + ∫ x in Ω, inc Ω φ x := by
  have h1 := est_fe hε μ
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [h1, est_pos hG] with x a1 a2 using div_nonneg a1.1 a2.le
  have i1 : Integrable (fun x => fe Ω ε μ x / G x) 𝓥 := by
    obtain ⟨m, K, hm, hK⟩ := hG
    refine ((est_hint (fe Ω ε μ)).const_mul m⁻¹).mono' ((Lp.aestronglyMeasurable _).div₀
      (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [h1, hK] with x a1 a2
    rw [Real.norm_of_nonneg (div_nonneg a1.1 (hm.le.trans a2.1)), div_eq_inv_mul]
    exact est_mr (inv_anti₀ hm a2.1) a1.1
  have i2 := est_hint (inc Ω l)
  have i3 := est_hint (R (𝓦))
  have e1 : ∫ x in Ω, R (𝓦) x = (∫ x in Ω, inc Ω φ x) - ∫ x in Ω, inc Ω φm x := by
    rw [est_Rone hΩ hR, ← integral_sub (est_hint (inc Ω φ)) (est_hint (inc Ω φm))]
    exact integral_congr_ae (Lp.coeFn_sub _ _)
  have i4 : Integrable (fun x => inc Ω l x - R (𝓦) x) 𝓥 := i2.sub i3
  have h3 : ∫ x in Ω, ((inc Ω l x - R (𝓦) x) + τ * (fe Ω ε μ x / G x)) ≤
      ∫ x in Ω, Real.log (G x) := by
    refine integral_mono_ae (i4.add (i1.const_mul τ)) (est_log hG) ?_
    filter_upwards [h1, est_G hGe, est_tsn hR h.rng (φ := φ) (φm := φm), h.lg, est_pos h.rng]
      with x a1 a2 a3 a4 a5
    have a6 := est_sl (mul_pos a5 (Real.exp_pos (-(R (𝓦) x))))
      (mul_nonneg hτ.le a1.1)
    rw [← a3, ← a2, a3, Real.log_mul a5.ne' (Real.exp_pos _).ne', Real.log_exp, ← a4,
      mul_div_assoc] at a6
    linarith
  rw [integral_add i4 (i1.const_mul τ), integral_sub i2 i3, integral_const_mul, e1] at h3
  linarith

private theorem est_labs (h : ThS p Ω τ g θ l z) :
    ∫ x in Ω, |inc Ω l x| ≤ 2 * (∫ x in Ω, g x) - ∫ x in Ω, inc Ω l x := by
  rw [← h.mass, ← integral_const_mul, ← integral_sub
    ((est_hint (inc Ω θ)).const_mul 2) (est_hint (inc Ω l))]
  refine integral_mono_ae (est_hint _).abs (((est_hint _).const_mul 2).sub
    (est_hint _)) ?_
  filter_upwards [h.lg, est_pos h.rng] with x a1 a2
  change |inc Ω l x| ≤ 2 * inc Ω θ x - inc Ω l x
  have a3 := Real.log_le_self a2.le
  rw [a1, abs_le]
  constructor <;> linarith

private theorem est_adi (D δ : ℝ) (z r : HH Ω) :
    ∫ x in Ω, (D + δ * (z x * r x)) = D * est_V Ω + δ * ⟪z, r⟫ := by
  rw [integral_add (integrable_const D) ((est_him z r).const_mul δ), integral_const_mul,
    ← hh_inner, integral_const, smul_eq_mul, mul_comm]
  rfl

private theorem est_z1 (hq : 2 ≤ p.q) {K δ : ℝ} (hδ : 0 < δ)
    (h : ThS p Ω τ g θ l z) (hK : ∫ x in Ω, g x ≤ K) : ∫ x in Ω, |inc Ω z x| ≤
      (δ⁻¹ ^ 2) ^ (p.q / 2) * est_V Ω + δ * (‖inc Ω z‖ * (|K| + 1)) := by
  have hD : 0 ≤ (δ⁻¹ ^ 2) ^ (p.q / 2) := by positivity
  obtain ⟨m, B, hm, hb⟩ := h.rng
  have r1 : MemLp (fun x => √(inc Ω θ x)) 2 𝓥 := by
    refine MemLp.of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) (√B) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hx.2
  obtain ⟨r, hr⟩ : ∃ r : HH Ω, ∀ᵐ x ∂𝓥, r x = √(inc Ω θ x) := ⟨_, mk_ae r1⟩
  have r2 : ‖r‖ ≤ |K| + 1 := by
    have : ‖r‖ ^ 2 ≤ |K| := by
      rw [est_hsq]
      refine le_trans (le_of_eq ?_) (hK.trans (le_abs_self K))
      rw [← h.mass]
      refine integral_congr_ae ?_
      filter_upwards [hr, est_pos h.rng] with x a1 a2
      rw [a1, Real.sq_sqrt a2.le]
    nlinarith only [this, norm_nonneg r, abs_nonneg K]
  have a0 : ∫ x in Ω, |inc Ω z x| ≤
      ∫ x in Ω, ((δ⁻¹ ^ 2) ^ (p.q / 2) + δ * (inc Ω z x * r x)) := by
    refine integral_mono_ae (est_hint _).abs ((integrable_const _).add
      ((est_him _ _).const_mul δ)) ?_
    filter_upwards [h.zz, hr, est_pos h.rng] with x a1 a2 a3
    change |inc Ω z x| ≤ (δ⁻¹ ^ 2) ^ (p.q / 2) + δ * (inc Ω z x * _)
    have a4 : 0 ≤ inc Ω z x := by rw [a1]; positivity
    rw [a2, abs_of_nonneg a4]
    rcases le_total (inc Ω θ x) (δ⁻¹ ^ 2) with a5 | a5
    · have a6 : inc Ω z x ≤ (δ⁻¹ ^ 2) ^ (p.q / 2) := by
        rw [a1]
        exact Real.rpow_le_rpow a3.le a5 (by linarith)
      have : 0 ≤ δ * (inc Ω z x * √(inc Ω θ x)) := by positivity
      linarith only [a6, this]
    · have a6 : δ⁻¹ ≤ √(inc Ω θ x) := Real.le_sqrt_of_sq_le a5
      have a7 : 1 ≤ δ * √(inc Ω θ x) := by
        rwa [inv_le_iff_one_le_mul₀' hδ] at a6
      nlinarith only [est_ml a7 a4, hD]
  rw [est_adi] at a0
  linarith only [a0, est_ml ((real_inner_le_norm (inc Ω z) r).trans
    (est_ml r2 (norm_nonneg _))) hδ.le]

private theorem est_z2 {C k x y w D G : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hG : 0 ≤ G) (hxy : x ≤ y) (h1 : y ≤ C * (G + w))
    (h2 : w ≤ D + 1 / (2 * (C + 1) * (k + 1)) * (x * (k + 1))) :
    y ≤ 2 * C * (1 + D) * (1 + G) := by
  have h3 : C * (1 / (2 * (C + 1) * (k + 1)) * (x * (k + 1))) = C / (C + 1) * (x / 2) := by
    field_simp
  have h4 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h5 : C / (C + 1) * (x / 2) ≤ 1 * (x / 2) := est_mr h4 (by linarith)
  have h6 := est_ml h2 hC
  have h7 : 0 ≤ C * D * G := by positivity
  rw [mul_add, h3] at h6
  nlinarith

/-- `z = θ ^ (q / 2)` is controlled by its gradient and the mass. -/
private theorem est_z (hΩ : Dm Ω) (hq : 2 ≤ p.q) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (τ : ℝ) (g : HH Ω) (θ l z : VV Ω), ThS p Ω τ g θ l z → ∫ x in Ω, g x ≤ K →
      ‖z‖ ≤ C * (1 + ‖gr Ω z‖) := by
  obtain ⟨C, hC, h1⟩ := pkr1 hΩ
  have hV := est_V0 (Ω := Ω)
  have hδ : 0 < 1 / (2 * (C + 1) * (|K| + 1)) := by positivity
  have hD : 0 ≤ (((1 / (2 * (C + 1) * (|K| + 1)))⁻¹ ^ 2) ^ (p.q / 2)) * est_V Ω := by positivity
  exact ⟨2 * C * (1 + _), by positivity, fun τ g θ l z h hK => est_z2 hC (abs_nonneg K)
    (norm_nonneg _) hD (norm_nonneg _) (cal_inc_le z) (h1 z) (est_z1 hq hδ h hK)⟩

/-- The two energy inequalities of one step. -/
private theorem est_en (hΩ : Dm Ω) (hl : 0 ≤ p.lam) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh)
    (hR : Sm Ω R Rv M) (hτ : 0 < τ) (h : ThS p Ω τ g θ l z) (hM : Mu p Ω b R φm θ φ μ)
    {S : HH Ω} {S0 : ℝ} (hS : ‖S‖ ≤ S0) (he : ∀ v : VV Ω, ⟪𝓦, inc Ω v⟫ +
      τ * ⟪gr Ω μ, gr Ω v⟫ = τ * ⟪S, inc Ω v⟫) :
    Eph p Ω c Bh φ + (∫ x in Ω, tsn Ω R θ φm φ x) + τ * ‖gr Ω μ‖ ^ 2 ≤
      Eph p Ω c Bh φm + (∫ x in Ω, g x) + τ * (S0 * ‖inc Ω μ‖) ∧
    Eph p Ω c Bh φ + τ * ‖gr Ω μ‖ ^ 2 ≤ Eph p Ω c Bh φm +
      τ * (S0 * ‖inc Ω μ‖ + ‖gr Ω μ‖ * ‖gr Ω θ‖ + S0 * ‖inc Ω θ‖) := by
  have h1 := phi_cvx hΩ hb hl hR h.rng hM
  have h2 := he μ
  rw [real_inner_self_eq_norm_sq, real_inner_comm] at h2
  have cs : ∀ u : HH Ω, τ * ⟪S, u⟫ ≤ τ * (S0 * ‖u‖) := fun u =>
    est_ml ((real_inner_le_norm _ _).trans
      (est_mr hS (norm_nonneg _))) hτ.le
  have h3 := cs (inc Ω μ)
  have h4 := est_del hR h.rng (φ := φ) (φm := φm)
  have h5 := he (Rv θ)
  rw [hR.lift, real_inner_comm, hR.sym] at h5
  have h6 := cs (R (inc Ω θ))
  have h7 : τ * (S0 * ‖R (inc Ω θ)‖) ≤ τ * (S0 * ‖inc Ω θ‖) :=
    est_ml (est_ml (hR.nrm _)
      ((norm_nonneg _).trans hS)) hτ.le
  have h8 : τ * -⟪gr Ω μ, gr Ω (Rv θ)⟫ ≤ τ * (‖gr Ω μ‖ * ‖gr Ω θ‖) := by
    refine est_ml ?_ hτ.le
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact est_ml (hR.grd θ) (norm_nonneg _)
  have h9 := h.mass
  constructor
  · linarith only [h1, h2, h3, h9]
  · linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]

section Sum

variable {c C E0 Sx : ℝ} {b Bh : ℝ → ℝ} {N : ℕ} {φ0 : VV Ω} {Θ0 σ0 : HH Ω}
  {φ μ θ l z σ : ℕ → VV Ω} {s Θ : ℕ → HH Ω}

/-- Discrete total energy (nonnegative on scheme states by `est_E1`). -/
private noncomputable def est_E (p : Par) (c : ℝ) (Bh : ℝ → ℝ) (φ : ℕ → VV Ω) (Θ : ℕ → HH Ω)
    (k : ℕ) : ℝ := Eph p Ω c Bh (φ k) + |∫ x in Ω, Θ k x|

local notation "𝓔" => est_E p c Bh φ Θ
local notation "𝓩" k:max => PP Ω (Par.q p) (l (k + 1)) (z (k + 1)) (fun _ => 1)

omit [IsFiniteMeasure (𝓛 Ω)] in
private theorem est_E1 (hb : Rg p c b Bh) (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ)
    {k : ℕ} (hk : k ≤ N) : 𝓔 k = Eph p Ω c Bh (φ k) + ∫ x in Ω, Θ k x ∧
      0 ≤ Eph p Ω c Bh (φ k) ∧ 0 ≤ ∫ x in Ω, Θ k x :=
  have h := est_i0 (hS.Θb k hk)
  ⟨by rw [est_E, abs_of_nonneg h], (est_Eph hb (φ k)).1, h⟩

omit [IsFiniteMeasure (𝓛 Ω)] in
private theorem est_sig (hτ : 0 < τ) {S0 : ℝ}
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) (hs : ∀ k ≤ N, ‖s k‖ ≤ S0)
    (hq : ∀ k < N, ‖Ss p Ω (s (k + 1)) (inc Ω (φ k))‖ ≤ S0) : ∀ n ≤ N,
    ‖s n‖ ^ 2 + ∑ k ∈ 𝓡 n, ‖s (k + 1) - s k‖ ^ 2 +
      2 * (τ * ∑ k ∈ 𝓡 n, ‖gr Ω (σ (k + 1))‖ ^ 2) ≤
        S0 ^ 2 + 2 * (n * τ * S0 ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hs 0 (Nat.zero_le _)) 2
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hS.seq n hn (σ (n + 1))
    rw [← hS.sσ n, real_inner_self_eq_norm_sq] at h2
    have h3 := norm_sub_sq_real (s (n + 1) - s n) (s (n + 1))
    rw [sub_sub_cancel_left, norm_neg] at h3
    have h4 : ⟪Ss p Ω (s (n + 1)) (inc Ω (φ n)), s (n + 1)⟫ ≤ S0 * S0 :=
      (real_inner_le_norm _ _).trans (mul_le_mul (hq n hn) (hs _ hn) (norm_nonneg _)
        ((norm_nonneg _).trans (hq n hn)))
    have h5 := est_ml h4 hτ.le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add_one]
    linarith only [h1, h2, h3, h5]

omit [IsFiniteMeasure (𝓛 Ω)] in
private theorem est_dphi (hτ : 0 < τ) (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ)
    {S0 B : ℝ} (hB : ∀ k ≤ N, ‖φ k‖ ≤ B) {k : ℕ} (hk : k < N)
    (hq : ‖Sf p Ω (s k) (inc Ω (φ k))‖ ≤ S0) : ‖inc Ω (φ (k + 1)) - inc Ω (φ k)‖ ^ 2 ≤
      τ * (‖gr Ω (μ (k + 1))‖ * (2 * B)) + τ * (S0 * (2 * B)) := by
  have h0 : ‖φ (k + 1) - φ k‖ ≤ 2 * B := by
    linarith [norm_sub_le (φ (k + 1)) (φ k), hB (k + 1) hk, hB k hk.le]
  have h1 := hS.e1 k hk (φ (k + 1) - φ k)
  have h4 := est_ml ((real_inner_le_norm (Sf p Ω (s k) (inc Ω (φ k)))
    (inc Ω (φ (k + 1) - φ k))).trans (mul_le_mul hq ((cal_inc_le _).trans h0) (norm_nonneg _)
      ((norm_nonneg _).trans hq))) hτ.le
  have h5 := est_ml ((neg_le_abs _).trans ((abs_real_inner_le_norm (gr Ω (μ (k + 1)))
    (gr Ω (φ (k + 1) - φ k))).trans (est_ml ((est_grle _).trans h0) (norm_nonneg _)))) hτ.le
  have h6 := real_inner_self_eq_norm_sq (inc Ω (φ (k + 1)) - inc Ω (φ k))
  rw [map_sub (inc Ω)] at h1 h4
  linarith only [h1, h4, h5, h6]

/-- Entropy at step `n`. -/
private theorem est_chain (hΩ : Dm Ω) (hR : Sm Ω R Rv M) (hε : 0 < ε) (hτ : 0 < τ)
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) : ∀ n ≤ N,
    (∫ x in Ω, Real.log (Θ 0 x)) + (∫ x in Ω, inc Ω (φ 0) x) +
      (τ * ∑ k ∈ 𝓡 n, 𝓩 k +
        τ * ∑ k ∈ 𝓡 n, ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x) ≤
      (∫ x in Ω, Real.log (Θ n x)) + ∫ x in Ω, inc Ω (φ n) x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := est_ent hΩ (hS.th n (by omega))
    have h3 := (est_entl hΩ hR hε hτ (hS.th n (by omega)) (hS.Θb (n + 1) hn)
      (hS.Θeq n (by omega))).2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    linarith only [h1, h2, h3]

/-- Upper bounds of the entropy and the phase field by the energy. -/
private theorem est_up (hc : 1 ≤ c) (hb : Rg p c b Bh)
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) {k : ℕ} (hk : k ≤ N) :
    (∫ x in Ω, Real.log (Θ k x)) + ∫ x in Ω, inc Ω (φ k) x ≤
      c * (1 + est_V Ω) * (1 + 𝓔 k) ∧
    ∫ x in Ω, |inc Ω (φ k) x| ≤ c * (1 + est_V Ω) * (1 + 𝓔 k) := by
  obtain ⟨e1, e2, e3⟩ := est_E1 hb hS hk
  have h1 := est_phi1 hb (inc Ω (φ k))
  have h3 := est_logle (hS.Θb k hk)
  have h4 := est_ai (inc Ω (φ k))
  have h7 := est_ml (add_le_add_right (est_Eph hb (φ k)).2.1 (est_V Ω)) (by linarith : 0 ≤ c)
  have h8 : c * (est_V Ω + Eph p Ω c Bh (φ k)) + ∫ x in Ω, Θ k x ≤
      c * (1 + est_V Ω) * (1 + 𝓔 k) := by
    rw [e1]
    have hV := est_V0 (Ω := Ω)
    generalize Eph p Ω c Bh (φ k) = e at *
    generalize ∫ x in Ω, Θ k x = t at *
    nlinarith only [mul_nonneg (by linarith : 0 ≤ c - 1) e3, hc,
      (by positivity : 0 ≤ c * est_V Ω * (e + t))]
  constructor <;> linarith

private theorem est_k {C W E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (h : 2 + E + W * (2 + E) ≤ C) : E + W * (1 + E) + W * (1 + D) + 2 * (1 + D) ≤ C * (1 + D) := by
  have := est_mr h (by linarith : 0 ≤ 1 + D)
  nlinarith [mul_nonneg hE hD, mul_nonneg (mul_nonneg hW hE) hD, mul_nonneg hW hD]

/-- Bounds by the energy that follow from the entropy inequality. -/
private theorem est_ch (hΩ : Dm Ω) (hc : 1 ≤ c) (hb : Rg p c b Bh) (hR : Sm Ω R Rv M) (hε : 0 < ε)
    (hτ : 0 < τ) (hE : 𝓔 0 ≤ E0) (hl : -E0 ≤ ∫ x in Ω, Real.log (Θ 0 x))
    (hC : 2 + E0 + c * (1 + est_V Ω) * (2 + E0) ≤ C)
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) {n : ℕ} (hn : n ≤ N) :
    τ * ∑ k ∈ 𝓡 n, 𝓩 k ≤
      C * (1 + 𝓔 n) ∧
    τ * ∑ k ∈ 𝓡 n, ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x ≤
      C * (1 + 𝓔 n) ∧
    ∫ x in Ω, |inc Ω (φ n) x| ≤ C * (1 + 𝓔 n) ∧
    (n < N → ∫ x in Ω, |inc Ω (l (n + 1)) x| ≤ C * (1 + 𝓔 n)) := by
  have h1 := est_chain hΩ hR hε hτ hS n hn
  obtain ⟨h2, h3⟩ := est_up hc hb hS hn
  have h4 := (est_up hc hb hS (Nat.zero_le N)).2
  have h5 := (neg_le_abs _).trans (abs_integral_le_integral_abs (f := inc Ω (φ 0)) (μ := 𝓥))
  have h6 : 0 ≤ τ * ∑ k ∈ 𝓡 n, ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun k hk =>
      have hk' : k < N := (Finset.mem_range.1 hk).trans_le hn
      (est_entl hΩ hR hε hτ (hS.th k hk') (hS.Θb (k + 1) hk') (hS.Θeq k hk')).1)
  have h7 : 0 ≤ τ * ∑ k ∈ 𝓡 n, 𝓩 k :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun k _ => est_Z0 _ _ _)
  have hE0 := fun k => add_nonneg (est_Eph hb (φ k)).1 (abs_nonneg (∫ x in Ω, Θ k x))
  have hV := est_V0 (Ω := Ω)
  have hW : 0 ≤ c * (1 + est_V Ω) := by positivity
  have h8 := est_k ((hE0 0).trans hE) (hE0 n) hW hC
  have h9 := est_ml (add_le_add_right hE 1) hW
  have h10 := mul_nonneg hW (add_nonneg zero_le_one (hE0 n))
  have h11 := mul_nonneg hW (add_nonneg zero_le_one ((hE0 0).trans hE))
  have h12 : 0 ≤ 1 + 𝓔 n := add_nonneg zero_le_one (hE0 n)
  change _ + c * (1 + est_V Ω) * (1 + 𝓔 n) +
    2 * (1 + 𝓔 n) ≤ C * (1 + 𝓔 n) at h8
  change 0 ≤ c * (1 + est_V Ω) * (1 + 𝓔 n) at h10
  have h13 := (hE0 0).trans hE
  refine ⟨by linarith only [h1, h2, h4, h5, h6, h8, h9, h12, hl],
    by linarith only [h1, h2, h4, h5, h7, h8, h9, h12, hl],
    by linarith only [h3, h8, h11, h12, h13], fun hk => ?_⟩
  have a1 := est_labs (hS.th n hk)
  have a2 := est_ent hΩ (hS.th n hk)
  have a3 := mul_nonneg hτ.le (est_Z0 p.q (l (n + 1)) (z (n + 1)))
  have a4 := est_ai (inc Ω (φ n))
  obtain ⟨a5, a6, -⟩ := est_E1 hb hS hn
  linarith only [h1, h3, h4, h5, h6, h7, h8, h9, hl, a1, a2, a3, a4, a5, a6]

end Sum

private theorem est_tn {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ}
    (hR : Sm Ω R Rv M) {φm θ φ : VV Ω} (hθ : Pb Ω (inc Ω θ))
    (hw : ∀ᵐ x ∂𝓥, |R (inc Ω φ - inc Ω φm) x| ≤ 1) :
    ‖tsn Ω R θ φm φ‖ ≤ 3 * ‖inc Ω θ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [est_tsn hR hθ (φ := φ) (φm := φm), hw] with x a1 a2
  rw [a1, norm_mul, mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine est_mr ?_ (norm_nonneg _)
  refine (Real.exp_le_exp.2 (by linarith only [(abs_le.1 a2).1] :
    -(R (inc Ω φ - inc Ω φm) x) ≤ 1)).trans ?_
  linarith only [Real.exp_one_lt_d9]

private theorem est_ib {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v m t : H}
    {a lam : ℝ} (hl : 0 ≤ lam) (ha : 0 ≤ a) (h : ⟪u, v⟫ = a + ⟪v - lam • m - t, v⟫) :
    ‖v‖ ≤ ‖u‖ + lam * ‖m‖ + ‖t‖ := by
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at h
  have h4 := real_inner_le_norm u v
  have h5 := est_ml (real_inner_le_norm m v) hl
  have h6 := real_inner_le_norm t v
  have h7 : ‖v‖ * ‖v‖ ≤ (‖u‖ + lam * ‖m‖ + ‖t‖) * ‖v‖ := by
    linarith only [h, ha, h4, h5, h6]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h7 h0

private theorem est_b1 (hΩ : Dm Ω) {c : ℝ} {b Bh : ℝ → ℝ} (hb : Rg p c b Bh)
    {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M) (hl : 0 ≤ p.lam)
    {φm θ φ μ : VV Ω} (hθ : Pb Ω (inc Ω θ)) (h : Mu p Ω b R φm θ φ μ)
    (hw : ∀ᵐ x ∂𝓥, |R (inc Ω φ - inc Ω φm) x| ≤ 1) :
    ‖mk Ω fun x => b (inc Ω φ x)‖ ≤ ‖μ‖ + p.lam * ‖φm‖ + 3 * ‖θ‖ := by
  obtain ⟨L, hL⟩ := hb.lip
  have hd : ∀ r, |deriv b r| ≤ L := fun r => by simpa using norm_deriv_le_of_lipschitz hL
  obtain ⟨v, hv, hvg⟩ := chn_c1 hΩ hb.c1 hd φ
  have e1 : (mk Ω fun x => b (inc Ω φ x)) = inc Ω v := by
    rw [← mk_coe (inc Ω v)]
    exact mk_congr (hv.mono fun x hx => hx.symm)
  have h1 := h v
  have h2 := est_mono hb.mono hvg
  have h3 := est_tn hR hθ hw
  rw [e1] at h1 ⊢
  have h4 := est_ib hl h2 h1
  have h5 := (hR.nrm _).trans h3
  have h9 := est_ml (cal_inc_le φm) hl
  linarith only [h4, h5, h9, cal_inc_le μ, cal_inc_le θ]

end Est

set_option maxHeartbeats 1000000 in
-- thirteen estimates with a common constant
private theorem est (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) {T : ℝ} (hT : 0 < T) (E0 Sx : ℝ) :
    ∃ τ0 > 0, ∃ K ≥ 1, ∀ τ, 0 < τ → τ ≤ τ0 → ∀ N : ℕ, N * τ ≤ T →
      ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M ε : ℝ),
        Rg p c b Bh → Sm Ω R Rv M → 0 < ε → ∀ (φ0 : VV Ω) (Θ0 σ0 : HH Ω)
          (φ μ θ l z σ : ℕ → VV Ω) (s Θ : ℕ → HH Ω), Eph p Ω c Bh φ0 + ∫ x in Ω, Θ0 x ≤ E0 →
          -E0 ≤ ∫ x in Ω, Real.log (Θ0 x) → Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ →
          Bds p Ω c Bh ε τ N K φ μ θ l z σ s Θ := by
  have : IsFiniteMeasure (𝓛 Ω) := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  obtain ⟨S0, hS0, hsrc⟩ := est_src (Ω := Ω) hp Sx
  obtain ⟨Cm, hCm, hmu⟩ := mu_bd hΩ hp hc
  obtain ⟨Cp, hCp, hpk'⟩ := pkr1 hΩ
  obtain ⟨C, hC1, hCE, hCS, hCM, hCP, hCe⟩ : ∃ C : ℝ, 1 ≤ C ∧ E0 ≤ C ∧ S0 ≤ C ∧ Cm ≤ C ∧ Cp ≤ C ∧
      2 + E0 + c * (1 + est_V Ω) * (2 + E0) ≤ C := ⟨max 1 (max E0 (max S0 (max Cm (max Cp
        (2 + E0 + c * (1 + est_V Ω) * (2 + E0)))))), by simp⟩
  have hC0 : 0 ≤ C := by linarith
  have hpk : ∀ u : VV Ω, ‖u‖ ≤ C * (‖gr Ω u‖ + ∫ x in Ω, |inc Ω u x|) := fun u =>
    (hpk' u).trans (est_mr hCP (by positivity))
  obtain ⟨τ0, hτ0, K0, hgro⟩ := gro hT hC1
  obtain ⟨K1, hK1, hK01⟩ : ∃ K1 : ℝ, 1 ≤ K1 ∧ K0 ≤ K1 := ⟨max 1 K0, by simp⟩
  obtain ⟨Cz, hCz, hz⟩ := est_z hΩ hp.q2 K1
  let L : ℝ := C * (1 + K1)
  have hL : K1 ≤ L ∧ 0 ≤ L := ⟨by simp only [L]; nlinarith, by positivity⟩
  let B : ℝ := C * (2 * K1 + L)
  have hB : 0 ≤ B := by have := hL.2; positivity
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ : ∃ K : ℝ, 1 ≤ K ∧ K1 + K1 ≤ K ∧ L ≤ K ∧ B ≤ K ∧
      2 * C ^ 2 * K1 + 2 * C ^ 2 * L ^ 2 * T ≤ K ∧
      2 * Cz ^ 2 * (p.q ^ 2 / 4) * K1 + 2 * Cz ^ 2 * 1 ^ 2 * T ≤ K ∧
      1 * (C ^ 2 + 2 * (T * C ^ 2)) + C ^ 2 * T ≤ K ∧ (K1 + C) * (2 * B) ≤ K :=
    ⟨max 1 (max (K1 + K1) (max L (max B (max (2 * C ^ 2 * K1 + 2 * C ^ 2 * L ^ 2 * T) (max
      (2 * Cz ^ 2 * (p.q ^ 2 / 4) * K1 + 2 * Cz ^ 2 * 1 ^ 2 * T) (max
      (1 * (C ^ 2 + 2 * (T * C ^ 2)) + C ^ 2 * T) ((K1 + C) * (2 * B)))))))), by
        simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨min τ0 1, by positivity, K, k1, ?_⟩
  intro τ hτ hττ N hN b Bh R Rv M ε hb hR hε φ0 Θ0 σ0 φ μ θ l z σ s Θ hE hl hS
  have hsr := fun k (hk : k ≤ N) j => (hsrc (s k) (inc Ω (φ j)) (hS.srng k hk)).imp
    hCS.trans' (And.imp hCS.trans' hCS.trans')
  have hEk := fun k (hk : k ≤ N) => est_E1 hb hS hk
  have hEp := fun k => est_Eph (Ω := Ω) hb (φ k)
  have hE0 : ∀ k, 0 ≤ est_E p c Bh φ Θ k := fun k => add_nonneg (hEp k).1 (abs_nonneg _)
  have hen := fun k (hk : k < N) => est_en hΩ hp.lam0 hb hR hτ (hS.th k hk) (hS.e2 k hk)
    (hsr k hk.le k).1 (hS.e1 k hk)
  have hgz := fun k (hk : k < N) => est_gz hp.q2 (hS.th k hk)
  have hθ1 : ∀ k < N, ∫ x in Ω, |inc Ω (θ (k + 1)) x| = ∫ x in Ω, Θ k x := fun k hk =>
    (integral_congr_ae ((est_pos (hS.th k hk).rng).mono fun x hx => abs_of_pos hx)).trans
      (hS.th k hk).mass
  have hE1 : est_E p c Bh φ Θ 0 ≤ E0 := by
    rwa [(hEk 0 (Nat.zero_le _)).1, hS.φi, hS.Θi]
  have hch := fun n (hn : n ≤ N) => est_ch hΩ hc hb hR hε hτ hE1 (by rwa [hS.Θi]) hCe hS hn
  obtain ⟨u1, u2, u3, u4⟩ := hgro τ N hτ (hττ.trans (min_le_left _ _)) hN
    (est_E p c Bh φ Θ) (fun k => Eph p Ω c Bh (φ k)) (fun k => ‖gr Ω (μ k)‖)
    (fun k => ‖inc Ω (μ k)‖) (fun k => ‖gr Ω (θ k)‖) (fun k => ‖inc Ω (θ k)‖)
    (fun k => PP Ω p.q (l k) (z k) fun _ => 1)
    (fun k => ⟨hE0 k, (hEp k).1, le_add_of_nonneg_right (abs_nonneg _), norm_nonneg _,
      norm_nonneg _, norm_nonneg _, norm_nonneg _, est_Z0 _ _ _⟩) (hE1.trans hCE)
    (fun k hk => by
      rw [(hEk (k + 1) hk).1, (hEk k hk.le).1, est_mass (hS.Θeq k hk)]
      linarith only [(hen k hk).1, est_ml (est_fei hε (μ (k + 1))).2 hτ.le])
    (fun k hk => by
      refine (hmu _ _ _ _ _ _ _ _ _ hb hR (hS.th k hk).rng (hS.e2 k hk)).trans
        (le_trans (est_ml ?_ hCm) (est_mr hCM ?_))
      · rw [(hEk (k + 1) hk).1, (hEk k hk.le).1, est_mass (hS.Θeq k hk)]
        linarith only [mul_nonneg hτ.le (est_fei hε (μ (k + 1))).1, (hEk k hk.le).2.2]
      · linarith only [norm_nonneg (gr Ω (μ (k + 1))), hE0 (k + 1), hE0 k])
    (fun k hk => (hen k hk).2) (fun k hk => (hgz k hk).1)
    (fun k hk => (cal_inc_le _).trans ((hpk _).trans (est_ml (add_le_add_right (by
      rw [hθ1 k hk, (hEk k hk.le).1]
      exact le_add_of_nonneg_left (hEp k).1) _) hC0))) fun n hn => (hch n hn).1
  have v2 := u2.trans hK01
  have v3 := u3.trans hK01
  have v4 := u4.trans hK01
  have w1 : ∀ k ≤ N, Eph p Ω c Bh (φ k) ≤ K1 ∧ ∫ x in Ω, Θ k x ≤ K1 := fun k hk => by
    obtain ⟨e1, e2, e3⟩ := hEk k hk
    have := (u1 k hk).trans hK01
    rw [e1] at this
    exact ⟨by linarith only [this, e3], by linarith only [this, e2]⟩
  have w2 : ∀ k ≤ N, C * (1 + est_E p c Bh φ Θ k) ≤ L := fun k hk =>
    est_ml (add_le_add_right ((u1 k hk).trans hK01) 1) hC0
  have w3 : ∀ k ≤ N, ‖φ k‖ ≤ B := fun k hk => (hpk (φ k)).trans (est_ml (add_le_add
    (est_nn ((hEp k).2.2.trans (est_ml (w1 k hk).1 zero_le_two)) hK1)
    ((hch k hk).2.2.1.trans (w2 k hk))) hC0)
  have w4 : ∀ k < N, ∫ x in Ω, |inc Ω (l (k + 1)) x| ≤ L := fun k hk =>
    ((hch k hk.le).2.2.2 hk).trans (w2 k hk.le)
  have w5 : ∀ w : ℕ → VV Ω, (∀ k < N, ‖gr Ω (w (k + 1))‖ ^ 2 ≤ PP Ω p.q (l (k + 1)) (z (k + 1))
      fun _ => 1) → (∀ k < N, ∫ x in Ω, |inc Ω (w (k + 1)) x| ≤ L) →
      τ * ∑ k ∈ Finset.range N, ‖w (k + 1)‖ ^ 2 ≤ K := fun w h1 h2 =>
    (est_sum hτ hN (by positivity) (by positivity) (fun k hk => (est_sq2 (norm_nonneg _)
      ((hpk (w (k + 1))).trans (est_ml (add_le_add_right (h2 k hk) _) hC0))).trans
      (add_le_add_left (est_ml (h1 k hk) (by positivity)) _)) v4).trans k5
  have x1 := est_sig hτ hS (fun k hk => (hsr k hk k).2.2) (fun k hk => (hsr (k + 1) hk k).2.1) N
    le_rfl
  have x2 := est_mr hN (sq_nonneg C)
  have x3 : 0 ≤ τ * ∑ k ∈ Finset.range N, ‖gr Ω (σ (k + 1))‖ ^ 2 := by positivity
  have x4 : 0 ≤ ∑ k ∈ Finset.range N, ‖s (k + 1) - s k‖ ^ 2 := by positivity
  have x5 := sq_nonneg ‖s N‖
  have x6 : 0 ≤ C ^ 2 * T := by positivity
  have hK : K1 ≤ K := by linarith only [k2, hK1]
  refine ⟨fun k hk => (w3 k hk).trans k4, fun k hk => (hEp k).2.1.trans ((w1 k hk).1.trans hK),
    fun k hk => (w1 k hk).2.trans hK, fun k hk => ((hS.th k hk).mass.trans_le
      (w1 k hk.le).2).trans hK, fun k hk => (w4 k hk).trans k3, ?_,
    w5 θ (fun k hk => (hgz k hk).1) fun k hk => (hθ1 k hk).trans_le ((w1 k hk.le).2.trans hL.1),
    w5 l (fun k hk => (hgz k hk).2.1) w4, ?_, ?_, by linarith only [x1, x2, x3, x5, x6, k7],
    fun k hk => ?_, (hch N le_rfl).2.1.trans ((w2 N le_rfl).trans k3)⟩
  · simp only [vv_nsq, Finset.sum_add_distrib, mul_add]
    linarith only [v2, v3, k2]
  · refine (est_sum hτ hN (by positivity) (by positivity) (fun k hk => ?_) v4).trans k6
    linarith only [est_sq2 (norm_nonneg _) (hz _ _ _ _ _ (hS.th k hk) (w1 k hk.le).2),
      est_ml (hgz k hk).2.2 (by positivity : 0 ≤ 2 * Cz ^ 2)]
  · refine (est_sum hτ hN zero_le_one (sq_nonneg C) (Z := fun k => ‖gr Ω (σ (k + 1))‖ ^ 2)
      (fun k hk => ?_) (by linarith only [x1, x2, x3, x4, x5])).trans k7
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hsr (k + 1) hk k).2.2 2
    rw [hS.sσ k] at h1
    linarith only [h1, vv_nsq (σ (k + 1))]
  · exact (est_dp hτ (hττ.trans (min_le_right _ _)) hC0 (by positivity) hK1 (est_one hτ
      (fun k => sq_nonneg _) v2 hk) (est_dphi hτ hS w3 hk (hsr k hk.le k).1)).trans
      (est_mr k8 (Real.sqrt_nonneg _))

private theorem est_b (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) {T : ℝ} (hT : 0 < T) (K : ℝ) :
    ∃ K' : ℝ, ∀ τ, 0 < τ → ∀ N : ℕ, N * τ ≤ T →
      ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M ε Sx : ℝ),
        Rg p c b Bh → Sm Ω R Rv M → 0 < ε → ∀ (φ0 : VV Ω) (Θ0 σ0 : HH Ω)
          (φ μ θ l z σ : ℕ → VV Ω) (s Θ : ℕ → HH Ω), Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ →
          Bds p Ω c Bh ε τ N K φ μ θ l z σ s Θ →
          (∀ k < N, ∀ᵐ x ∂𝓛 Ω, |R (inc Ω (φ (k + 1)) - inc Ω (φ k)) x| ≤ 1) →
          τ * ∑ k ∈ Finset.range N, ‖mk Ω fun x => b (inc Ω (φ (k + 1)) x)‖ ^ 2 ≤ K' := by
  have _ := hc
  have _ := hT
  have : IsFiniteMeasure (𝓛 Ω) := isFiniteMeasure_restrict.2 hΩ.2.1.measure_lt_top.ne
  refine ⟨1 * (3 * K + 27 * K) + 3 * (p.lam * K) ^ 2 * T, ?_⟩
  intro τ hτ N hN b Bh R Rv M ε Sx hb hR hε φ0 Θ0 σ0 φ μ θ l z σ s Θ hS hB hw
  refine est_sum hτ hN zero_le_one (by positivity)
    (Z := fun k => 3 * ‖μ (k + 1)‖ ^ 2 + 27 * ‖θ (k + 1)‖ ^ 2) (fun k hk => ?_) ?_
  · have h1 := est_b1 hΩ hb hR hp.lam0 (hS.th k hk).rng (hS.e2 k hk) (hw k hk)
    have h2 := est_ml (hB.φb k hk.le) hp.lam0
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add_left
      (add_le_add_right h2 ‖μ (k + 1)‖) (3 * ‖θ (k + 1)‖))) 2
    refine h3.trans ?_
    generalize ‖μ (k + 1)‖ = x
    generalize ‖θ (k + 1)‖ = y
    generalize p.lam * K = w
    nlinarith only [sq_nonneg (x - w), sq_nonneg (x - 3 * y), sq_nonneg (w - 3 * y)]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hB.μ2, hB.θ2]

end

/-! ### Step functions in time -/

/-- Step function with value `y (k + 1)` on `(k τ, (k + 1) τ]`. -/
private noncomputable def stp {X : Type*} (τ : ℝ) (y : ℕ → X) (t : ℝ) : X := y ⌈t / τ⌉₊

/-- Step function with value `y k` on `(k τ, (k + 1) τ]`. -/
private noncomputable def stm {X : Type*} (τ : ℝ) (y : ℕ → X) (t : ℝ) : X := y (⌈t / τ⌉₊ - 1)

section

/-- The index of the time step containing `t`. -/
private theorem int_ceil {τ : ℝ} (hτ : 0 < τ) {k : ℕ} {t : ℝ} (ht : t ∈ Ioc (k * τ) ((k + 1) * τ)) :
    ⌈t / τ⌉₊ = k + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hτ]
    simpa using ht.1
  · rw [div_le_iff₀ hτ]
    simpa using ht.2

/-- One time step: integrability and value of the integral. -/
private theorem int_step {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {τ : ℝ} (hτ : 0 < τ) (y w : ℕ → X) (g : X → X → E) (k : ℕ) :
    IntervalIntegrable (fun t => g (stp τ y t) (stm τ w t)) volume (k * τ) ((k + 1 : ℕ) * τ) ∧
    ∫ t in (k * τ : ℝ)..((k + 1 : ℕ) * τ), g (stp τ y t) (stm τ w t) =
      τ • g (y (k + 1)) (w k) := by
  have hle : (k * τ : ℝ) ≤ (k + 1 : ℕ) * τ := by
    push_cast
    nlinarith
  have hc : EqOn (fun _ => g (y (k + 1)) (w k)) (fun t => g (stp τ y t) (stm τ w t))
      (uIoc (k * τ) ((k + 1 : ℕ) * τ)) := by
    intro t ht
    rw [uIoc_of_le hle] at ht
    push_cast at ht
    simp only [stp, stm, int_ceil hτ ht, Nat.add_sub_cancel]
  refine ⟨intervalIntegrable_const.congr hc, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => hc ht),
    intervalIntegral.integral_const]
  congr 1
  push_cast
  ring

private theorem stp_int {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) (y w : ℕ → X) (g : X → X → E) :
    (∫ t, g (stp τ y t) (stm τ w t) ∂tm T = τ • ∑ k ∈ Finset.range N, g (y (k + 1)) (w k)) ∧
    (∀ n ≤ N, ∫ t in (0 : ℝ)..n * τ, g (stp τ y t) (stm τ w t) =
      τ • ∑ k ∈ Finset.range n, g (y (k + 1)) (w k)) := by
  have key : ∀ n : ℕ, ∫ t in (0 : ℝ)..n * τ, g (stp τ y t) (stm τ w t) =
      τ • ∑ k ∈ Finset.range n, g (y (k + 1)) (w k) := by
    intro n
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n)
      (a := fun k : ℕ => (k * τ : ℝ)) (fun k _ => (int_step hτ y w g k).1)
    simp only [Nat.cast_zero, zero_mul] at h
    rw [← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (int_step hτ y w g k).2
  refine ⟨?_, fun n _ => key n⟩
  rw [tm_int (hN ▸ by positivity), ← hN]
  exact key N

private theorem stp_memLp {E : Type*} [NormedAddCommGroup E] {τ T : ℝ} (hτ : 0 < τ) (y : ℕ → E) :
    MemLp (stp τ y) 2 (tm T) ∧ MemLp (stm τ y) 2 (tm T) := by
  have hm : Measurable fun t : ℝ => ⌈t / τ⌉₊ := Nat.measurable_ceil.comp (measurable_id.div_const τ)
  have hb : ∀ j : ℝ → ℕ, Measurable j → (∀ t, j t ≤ ⌈t / τ⌉₊) →
      MemLp (fun t => y (j t)) 2 (tm T) := by
    intro j hj hle
    refine MemLp.of_bound ((StronglyMeasurable.of_discrete (f := y)).comp_measurable
      hj).aestronglyMeasurable (∑ k ∈ Finset.range (⌈T / τ⌉₊ + 1), ‖y k‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    refine Finset.single_le_sum (f := fun k => ‖y k‖) (fun k _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((hle t).trans (Nat.ceil_mono ?_))))
    exact div_le_div_of_nonneg_right ht.2.le hτ.le
  exact ⟨hb _ hm fun _ => le_rfl,
    hb _ ((measurable_from_top (f := fun n : ℕ => n - 1)).comp hm) fun _ => Nat.sub_le _ _⟩

end

/-! ### The discrete entropy inequality -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- Lower bound for the logarithm of a sum. -/
private theorem den_lg {a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    Real.log a + b / (a + b) ≤ Real.log (a + b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hab)
  rw [Real.log_div ha.ne' hab.ne'] at h
  have e : a / (a + b) - 1 = -(b / (a + b)) := by
    field_simp
    ring
  linarith

/-- The truncated heat source is nonnegative. -/
private theorem den_fe {ε : ℝ} (hε : 0 < ε) (μ : VV Ω) :
    ∀ᵐ x ∂𝓛 Ω, 0 ≤ fe Ω ε μ x := by
  by_cases h : MemLp (fun x => (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2)) 2
      (𝓛 Ω)
  · filter_upwards [mk_ae h] with x hx
    rw [fe, hx]
    have : 0 ≤ ∑ i, gr Ω μ i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  · rw [fe, mk, dite_eq_right h]
    filter_upwards [Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x hx
    rw [hx]
    rfl

/-- The logarithm of the new temperature. -/
private theorem den_ae {R : HH Ω →L[ℝ] HH Ω} {M τ : ℝ}
    (hR : ∀ u : HH Ω, ∀ᵐ x ∂𝓛 Ω, |R u x| ≤ M * ‖u‖) {θ l φ φm f Θ : HH Ω}
    (hθ : Pb Ω θ) (hΘ : Pb Ω Θ) (hl : ∀ᵐ x ∂𝓛 Ω, l x = Real.log (θ x))
    (e : Θ = mk Ω (fun x => θ x * Real.exp (-(R (φ - φm) x))) + τ • f) :
    ∀ᵐ x ∂𝓛 Ω,
      l x + R φm x + τ * (f x / Θ x) ≤ Real.log (Θ x) + R φ x := by
  have h5 : R (φ - φm) = R φ - R φm := map_sub R _ _
  have h7 := hR (φ - φm)
  rw [h5] at e h7
  generalize R φ = r at *
  generalize R φm = rm at *
  generalize M * ‖φ - φm‖ = C at *
  have m1 : MemLp (fun x => θ x * Real.exp (-((r - rm : HH Ω) x))) 2 (𝓛 Ω) := by
    refine MemLp.mul (q := ⊤) (Lp.memLp θ) (memLp_top_of_bound ?_ (Real.exp C) ?_)
    · exact Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _).neg
    · filter_upwards [h7] with x hx
      change |Real.exp (-((r - rm : HH Ω) x))| ≤ _
      rw [Real.abs_exp, Real.exp_le_exp]
      linarith [(abs_le.1 hx).1]
  obtain ⟨m, K, hm, h1⟩ := hθ
  obtain ⟨m', K', hm', h2⟩ := hΘ
  have h3 := Lp.coeFn_add (mk Ω fun x => θ x * Real.exp (-((r - rm : HH Ω) x))) (τ • f)
  rw [← e] at h3
  filter_upwards [h1, h2, h3, Lp.coeFn_smul τ f, Lp.coeFn_sub r rm, hl, mk_ae m1] with
    x k1 k2 k3 k4 k6 kl k7
  have k8 : Θ x = θ x * Real.exp (-((r - rm : HH Ω) x)) + τ * f x := by
    rw [k3, Pi.add_apply, k4, k7]
    rfl
  have p1 : 0 < θ x := hm.trans_le k1.1
  have p2 : 0 < Θ x := hm'.trans_le k2.1
  have p3 := mul_pos p1 (Real.exp_pos (-((r - rm : HH Ω) x)))
  rw [k8] at p2
  have h := den_lg p3 p2
  rw [← k8, Real.log_mul p1.ne' (Real.exp_pos _).ne', Real.log_exp, ← kl, k6, Pi.sub_apply,
    mul_div_assoc] at h
  linarith

/-- Integrability of the terms of the entropy balance. -/
private theorem den_int (hΩ : Dm Ω) {Θ : HH Ω} (hΘ : Pb Ω Θ) (r f : HH Ω) {ξ : HH Ω} {C : ℝ}
    (hξ : ∀ᵐ x ∂𝓛 Ω, |ξ x| ≤ C) :
    Integrable (fun x => Real.log (Θ x) * ξ x) (𝓛 Ω) ∧
    Integrable (fun x => r x * ξ x) (𝓛 Ω) ∧
    Integrable (fun x => f x / Θ x * ξ x) (𝓛 Ω) := by
  have := phv_fin hΩ
  obtain ⟨m, K, hm, h1⟩ := hΘ
  have hx := Lp.memLp ξ
  refine ⟨?_, (Lp.memLp r).integrable_mul hx, ?_⟩
  · refine Integrable.bdd_mul (hx.integrable (by norm_num))
      (Real.measurable_log.comp_aemeasurable
        (Lp.aestronglyMeasurable Θ).aemeasurable).aestronglyMeasurable
      (c := |Real.log m| + |Real.log K|) ?_
    filter_upwards [h1] with a ha using ths_lb hm ha
  · refine Integrable.mul_bdd ?_ hx.aestronglyMeasurable hξ
    refine Integrable.mul_bdd (g := fun x => (Θ x)⁻¹) (c := m⁻¹)
      ((Lp.memLp f).integrable (by norm_num))
      (Lp.aestronglyMeasurable Θ).aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [h1] with a ha
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hm.trans_le ha.1))]
    exact inv_anti₀ hm ha.1

/-- The heat conduction step, with an additional function `r`. -/
private theorem den_A (hΩ : Dm Ω) {τ : ℝ} {g : HH Ω} (hg : Pb Ω g) {θ l z : VV Ω}
    (h : ThS p Ω τ g θ l z) (r : HH Ω) {ξ : VV Ω} (hξ : Bd Ω ξ)
    (hξ0 : ∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω ξ x) :
    (∫ x in Ω, (Real.log (g x) + r x) * inc Ω ξ x) + τ * PP Ω p.q l z (inc Ω ξ) ≤
      (∫ x in Ω, (inc Ω l x + r x) * inc Ω ξ x) + τ * JJ Ω p.q l z fun i => gr Ω ξ i := by
  have h1 := h.ent ξ hξ hξ0
  obtain ⟨C, c1, -⟩ := hξ
  obtain ⟨i1, i2, -⟩ := den_int hΩ hg r r c1
  obtain ⟨-, i3, -⟩ := den_int hΩ hg (inc Ω l) r c1
  simp only [add_mul]
  rw [integral_add i1 i2, integral_add i3 i2]
  linarith

/-- The change of the entropy in the step of the phase field. -/
private theorem den_B (hΩ : Dm Ω) {R : HH Ω →L[ℝ] HH Ω} {M τ : ℝ}
    (hR : ∀ u : HH Ω, ∀ᵐ x ∂𝓛 Ω, |R u x| ≤ M * ‖u‖) {θ l φ φm f Θ : HH Ω}
    (hθ : Pb Ω θ) (hΘ : Pb Ω Θ) (hl : ∀ᵐ x ∂𝓛 Ω, l x = Real.log (θ x))
    (e : Θ = mk Ω (fun x => θ x * Real.exp (-(R (φ - φm) x))) + τ • f) {ξ : HH Ω} {C : ℝ}
    (hξ : ∀ᵐ x ∂𝓛 Ω, |ξ x| ≤ C) (hξ0 : ∀ᵐ x ∂𝓛 Ω, 0 ≤ ξ x) :
    (∫ x in Ω, (l x + R φm x) * ξ x) + τ * ∫ x in Ω, f x / Θ x * ξ x ≤
      ∫ x in Ω, (Real.log (Θ x) + R φ x) * ξ x := by
  have h0 := den_ae hR hθ hΘ hl e
  obtain ⟨i1, i2, i3⟩ := den_int hΩ hΘ (R φ) f hξ
  obtain ⟨-, i4, -⟩ := den_int hΩ hΘ l f hξ
  obtain ⟨-, i5, -⟩ := den_int hΩ hΘ (R φm) f hξ
  have i6 : Integrable (fun x => (l x + R φm x) * ξ x) (𝓛 Ω) :=
    (i4.add i5).congr (.of_forall fun x => (add_mul _ _ _).symm)
  have i7 : Integrable (fun x => (Real.log (Θ x) + R φ x) * ξ x) (𝓛 Ω) :=
    (i1.add i2).congr (.of_forall fun x => (add_mul _ _ _).symm)
  rw [← integral_const_mul, ← integral_add i6 (i3.const_mul τ)]
  refine integral_mono_ae (i6.add (i3.const_mul τ)) i7 ?_
  filter_upwards [h0, hξ0] with x h1 h2
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h1 h2)
  ring

/-- Integration in time against a smooth function. -/
private theorem den_fub (hΩ : Dm Ω) {V : Sp 3 → ℝ} (hV : Integrable V (𝓛 Ω))
    {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (a b : ℝ) :
    IntervalIntegrable (fun t => ∫ x in Ω, V x * dT ξ t x) volume a b ∧
    ∫ t in a..b, ∫ x in Ω, V x * dT ξ t x = ∫ x in Ω, V x * (ξ (b, x) - ξ (a, x)) := by
  have := phv_fin hΩ
  have : IsFiniteMeasure (𝓛 (uIoc a b)) :=
    isFiniteMeasure_restrict.2 (Real.volume_uIoc ▸ ENNReal.ofReal_ne_top)
  have hc : Continuous fun y : ℝ × Sp 3 => dT ξ y.1 y.2 :=
    (hξ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).prod hΩ.2.1.isCompact_closure
    |>.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (Function.uncurry fun t x => V x * dT ξ t x)
      ((𝓛 (uIoc a b)).prod (𝓛 Ω)) := by
    refine Integrable.mul_bdd (c := C) (hV.comp_snd _) hc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod hΩ.1.measurableSet)] with y hy
    exact hC y ⟨uIoc_subset_uIcc hy.1, subset_closure hy.2⟩
  constructor
  · rw [intervalIntegrable_iff]
    exact hi.integral_prod_left
  · rw [intervalIntegral_integral_swap hi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∫ t in a..b, V x * dT ξ t x = _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ξ (t, x)) (fun t _ => ?_)
      ((hc.comp (Continuous.prodMk_left x)).intervalIntegrable a b)
    exact ((hξ.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Replacement of a test function in an integral. -/
private theorem den_cg {w : HH Ω} {f : Sp 3 → ℝ} (h : ∀ᵐ x ∂𝓛 Ω, w x = f x)
    (V : Sp 3 → ℝ) : ∫ x in Ω, V x * w x = ∫ x in Ω, V x * f x :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

private theorem den_ig {w : HH Ω} {f V : Sp 3 → ℝ} (h : ∀ᵐ x ∂𝓛 Ω, w x = f x)
    (hi : Integrable (fun x => V x * w x) (𝓛 Ω)) :
    Integrable (fun x => V x * f x) (𝓛 Ω) :=
  hi.congr (h.mono fun x hx => by simp only [hx])

private theorem den_PP {w : HH Ω} {f : Sp 3 → ℝ} (h : ∀ᵐ x ∂𝓛 Ω, w x = f x)
    {q : ℝ} {l z : VV Ω} : PP Ω q l z w = PP Ω q l z f :=
  den_cg h _

private theorem den_JJ {w : VV Ω} {f : Fin 3 → Sp 3 → ℝ}
    (h : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω w i x = f i x) {q : ℝ} {l z : VV Ω} :
    JJ Ω q l z (fun i => gr Ω w i) = JJ Ω q l z f :=
  integral_congr_ae ((ae_all_iff.2 h).mono fun x hx => by simp only [hx])

private theorem den_ic {F : ℝ → ℝ} {a b : ℝ} (c : ℝ) (h : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun t => -F t + c) volume a b ∧
    ∫ t in a..b, (-F t + c) = -(∫ t in a..b, F t) + (b - a) * c := by
  refine ⟨h.neg.add intervalIntegrable_const, ?_⟩
  rw [← intervalIntegral.integral_neg, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_add h.neg intervalIntegrable_const

set_option maxHeartbeats 1000000 in
-- many coercions of classes in `L²(Ω)`
/-- One step of the entropy balance for a test function that depends on time. -/
private theorem den_st (hΩ : Dm Ω) {b : ℝ → ℝ} {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω}
    {M ε τ T Sx : ℝ} (hR : Sm Ω R Rv M) (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T)
    {φ0 : VV Ω} {Θ0 σ0 : HH Ω} {φ μ θ l z σ : ℕ → VV Ω} {s Θ : ℕ → HH Ω}
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) {ξ : ℝ × Sp 3 → ℝ} (hξ : Tn Ω T ξ)
    {k : ℕ} (hk : k < N) {J : ℝ → ℝ}
    (hJ : ∀ t, J t = -(∫ x in Ω, (inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) * dT ξ t x) +
        JJ Ω p.q (l (k + 1)) (z (k + 1)) (dX ξ (k * τ)) -
        PP Ω p.q (l (k + 1)) (z (k + 1)) (fun x => ξ (k * τ, x)) -
        ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x * ξ ((k + 1 : ℕ) * τ, x)) :
    IntervalIntegrable J volume (k * τ) ((k + 1 : ℕ) * τ) ∧
    (∫ x in Ω, (Real.log (Θ k x) + R (inc Ω (φ k)) x) * ξ (k * τ, x)) -
      (∫ x in Ω, (Real.log (Θ (k + 1) x) + R (inc Ω (φ (k + 1))) x) * ξ ((k + 1 : ℕ) * τ, x)) ≤
      ∫ t in k * τ..(k + 1 : ℕ) * τ, J t := by
  obtain ⟨⟨hs, -⟩, hn⟩ := hξ
  have h0 : ∀ j ≤ N, ∀ᵐ x ∂𝓛 Ω, 0 ≤ ξ (j * τ, x) := fun j hj => by
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    refine hn _ ⟨⟨by positivity, ?_⟩, subset_closure hx⟩
    rw [← hN]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hτ.le
  obtain ⟨w, w1, w2, w3⟩ := tst_vv hΩ hs (k * τ)
  obtain ⟨w', w1', w2', -⟩ := tst_vv hΩ hs ((k + 1 : ℕ) * τ)
  have hA := den_A hΩ (hS.Θb k hk.le) (hS.th k hk) (R (inc Ω (φ k))) w1
    (by filter_upwards [w2, h0 k hk.le] with x h1 h2 using h1 ▸ h2)
  obtain ⟨C, c1, -⟩ := w1
  obtain ⟨C', c1', -⟩ := w1'
  have hB := den_B hΩ hR.sup (hS.th k hk).rng (hS.Θb (k + 1) hk) (hS.th k hk).lg (hS.Θeq k hk) c1'
    (by filter_upwards [w2', h0 (k + 1) hk] with x h1 h2 using h1 ▸ h2)
  have := phv_fin hΩ
  have hV : Integrable (fun x => inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) (𝓛 Ω) :=
    ((Lp.memLp (inc Ω (l (k + 1)))).integrable (by norm_num)).add
      ((Lp.memLp (R (inc Ω (φ k)))).integrable (by norm_num))
  obtain ⟨f1, f2⟩ := den_fub hΩ hV hs (k * τ) ((k + 1 : ℕ) * τ)
  have e1 := den_cg w2
  have e2 := den_cg w2'
  have g1 := den_ig w2 (hV.mul_bdd (Lp.aestronglyMeasurable (inc Ω w)) c1)
  have g2 := den_ig w2' (hV.mul_bdd (Lp.aestronglyMeasurable (inc Ω w')) c1')
  rw [e1, e1, den_PP w2, den_JJ w3] at hA
  rw [e2, e2, e2] at hB
  have e3 : J = fun t => -(∫ x in Ω, (inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) * dT ξ t x) +
      (JJ Ω p.q (l (k + 1)) (z (k + 1)) (dX ξ (k * τ)) -
        PP Ω p.q (l (k + 1)) (z (k + 1)) (fun x => ξ (k * τ, x)) -
        ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x * ξ ((k + 1 : ℕ) * τ, x)) := by
    funext t
    rw [hJ]
    ring
  have e4 : ∫ x in Ω, (inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) *
      (ξ ((k + 1 : ℕ) * τ, x) - ξ (k * τ, x)) =
      (∫ x in Ω, (inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) * ξ ((k + 1 : ℕ) * τ, x)) -
        ∫ x in Ω, (inc Ω (l (k + 1)) x + R (inc Ω (φ k)) x) * ξ (k * τ, x) := by
    rw [← integral_sub g2 g1]
    simp only [mul_sub]
  have e5 : ((k + 1 : ℕ) : ℝ) * τ - k * τ = τ := by
    push_cast
    ring
  rw [e3]
  refine ⟨(den_ic _ f1).1, ?_⟩
  rw [(den_ic _ f1).2, f2, e4, e5]
  linarith

/-- Summation of the steps. -/
private theorem den_sum {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) {W : ℕ → ℝ} {I : ℝ → ℝ}
    {J : ℕ → ℝ → ℝ} (h : ∀ k < N, IntervalIntegrable (J k) volume (k * τ) ((k + 1 : ℕ) * τ) ∧
      W k - W (k + 1) ≤ ∫ t in k * τ..(k + 1 : ℕ) * τ, J k t)
    (hI : ∀ k t, ⌈t / τ⌉₊ = k + 1 → I t = J k t) (hW : W N = 0) : W 0 ≤ ∫ t, I t ∂tm T := by
  have hT : 0 ≤ T := by
    rw [← hN]
    positivity
  have hc : ∀ k : ℕ, EqOn (J k) I (uIoc (k * τ) ((k + 1 : ℕ) * τ)) := fun k t ht => by
    rw [uIoc_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k.le_succ) hτ.le)] at ht
    refine (hI k t ((Nat.ceil_eq_iff k.succ_ne_zero).2 ⟨?_, ?_⟩)).symm
    · rw [lt_div_iff₀ hτ]
      exact ht.1
    · rw [div_le_iff₀ hτ]
      exact ht.2
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * τ)
    (n := N) (f := I) (μ := volume) fun k hk =>
      (intervalIntegrable_congr (hc k)).1 (h k hk).1
  rw [Nat.cast_zero, zero_mul, hN, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo] at h1
  rw [← h1]
  have h2 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) => (h k (Finset.mem_range.1 hk)).2
  rw [Finset.sum_range_sub', hW, sub_zero] at h2
  refine h2.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  exact intervalIntegral.integral_congr_ae (.of_forall fun t ht => hc k ht)

private theorem den (hΩ : Dm Ω) (hp : Asm p) {b : ℝ → ℝ} {R : HH Ω →L[ℝ] HH Ω}
    {Rv : VV Ω →L[ℝ] VV Ω}
    {M ε τ T Sx : ℝ} (hR : Sm Ω R Rv M) (hε : 0 < ε) (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T)
    {φ0 : VV Ω} {Θ0 σ0 : HH Ω} {φ μ θ l z σ : ℕ → VV Ω} {s Θ : ℕ → HH Ω}
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) {ξ : ℝ × Sp 3 → ℝ} (hξ : Tn Ω T ξ) :
    ∫ x in Ω, (Real.log (Θ0 x) + R (inc Ω φ0) x) * ξ (0, x) ≤
      ∫ t, (-(∫ x in Ω, (inc Ω (stp τ l t) x + R (inc Ω (stm τ φ t)) x) * dT ξ t x) +
        JJ Ω p.q (stp τ l t) (stp τ z t) (dX ξ ((⌈t / τ⌉₊ - 1 : ℕ) * τ)) -
        PP Ω p.q (stp τ l t) (stp τ z t) (fun x => ξ ((⌈t / τ⌉₊ - 1 : ℕ) * τ, x)) -
        ∫ x in Ω, fe Ω ε (stp τ μ t) x / stp τ Θ t x * ξ (⌈t / τ⌉₊ * τ, x)) ∂tm T := by
  have _ := hp
  have _ := hε
  refine le_of_eq_of_le ?_ (den_sum (W := fun k => ∫ x in Ω, (Real.log (Θ k x) +
    R (inc Ω (φ k)) x) * ξ (k * τ, x)) hτ hN (fun k hk => den_st hΩ hR hτ hN hS hξ hk
      fun t => rfl) (fun k t ht => ?_) ?_)
  · simp only [hS.Θi, hS.φi, Nat.cast_zero, zero_mul]
  · simp only [stp, stm, ht, Nat.add_sub_cancel]
  · rw [hN]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    rw [hξ.1.2 x (subset_closure hx), mul_zero]
    rfl

private theorem den_mon (hΩ : Dm Ω) (hp : Asm p) {b : ℝ → ℝ} {R : HH Ω →L[ℝ] HH Ω}
    {Rv : VV Ω →L[ℝ] VV Ω}
    {M ε τ Sx : ℝ} (hR : Sm Ω R Rv M) (hε : 0 < ε) (hτ : 0 < τ) {N : ℕ}
    {φ0 : VV Ω} {Θ0 σ0 : HH Ω} {φ μ θ l z σ : ℕ → VV Ω} {s Θ : ℕ → HH Ω}
    (hS : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ) {k : ℕ} (hk : k + 1 < N) (ξ : VV Ω)
    (hξ : Bd Ω ξ) (hξ0 : ∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω ξ x) :
    ⟪inc Ω (l (k + 1)) + R (inc Ω (φ k)), inc Ω ξ⟫ ≤
      ⟪inc Ω (l (k + 2)) + R (inc Ω (φ (k + 1))), inc Ω ξ⟫ +
        τ * JJ Ω p.q (l (k + 2)) (z (k + 2)) fun i => gr Ω ξ i := by
  have _ := hp
  have hk' : k < N := by lia
  have hA := den_A hΩ (hS.Θb (k + 1) hk.le) (hS.th (k + 1) hk) (R (inc Ω (φ (k + 1)))) hξ hξ0
  obtain ⟨C, c1, -⟩ := hξ
  have hB := den_B hΩ hR.sup (hS.th k hk').rng (hS.Θb (k + 1) hk') (hS.th k hk').lg
    (hS.Θeq k hk') c1 hξ0
  have h1 : 0 ≤ ∫ x in Ω, fe Ω ε (μ (k + 1)) x / Θ (k + 1) x * inc Ω ξ x := by
    refine integral_nonneg_of_ae ?_
    obtain ⟨m, K, hm, hb⟩ := hS.Θb (k + 1) hk'
    filter_upwards [den_fe hε (μ (k + 1)), hb, hξ0] with x x1 x2 x3
    exact mul_nonneg (div_nonneg x1 (hm.trans_le x2.1).le) x3
  have h2 : 0 ≤ PP Ω p.q (l (k + 2)) (z (k + 2)) (inc Ω ξ) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hξ0] with x x3
    exact mul_nonneg (by positivity) x3
  have h3 : ∀ u v : HH Ω, ⟪u + v, inc Ω ξ⟫ = ∫ x in Ω, (u x + v x) * inc Ω ξ x := fun u v => by
    rw [hh_inner]
    exact integral_congr_ae ((Lp.coeFn_add u v).mono fun x hx => by
      simp only [hx, Pi.add_apply])
  rw [h3, h3]
  have h4 := mul_nonneg hτ.le h1
  have h5 := mul_nonneg hτ.le h2
  linarith

end

/-! ### Approximate solutions as trajectories -/

section

variable {Ω : Set (Sp 3)} {p : Par}

/-- Rounding of the time to the grid. -/
private theorem apx_rd {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ⌈t / τ⌉₊ ≤ N ∧ (⌈t / τ⌉₊ : ℝ) * τ ∈ Icc 0 T ∧
      |(⌈t / τ⌉₊ : ℝ) * τ - t| ≤ τ ∧ ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ ∈ Icc 0 T ∧
      |((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ - t| ≤ τ := by
  have h1 : ⌈t / τ⌉₊ ≤ N := Nat.ceil_le.2 ((div_le_iff₀ hτ).2 (hN ▸ ht.2))
  have h2 : (⌈t / τ⌉₊ : ℝ) * τ ≤ T := hN ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) hτ.le
  have h3 : t ≤ (⌈t / τ⌉₊ : ℝ) * τ := (div_le_iff₀ hτ).1 (Nat.le_ceil _)
  have h4 : (⌈t / τ⌉₊ : ℝ) * τ < t + τ := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht.1 hτ.le)) hτ
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hτ.ne'] at h
  have h5 : (0 : ℝ) ≤ ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ := by positivity
  have h6 : (⌈t / τ⌉₊ : ℝ) * τ - τ ≤ ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ ∧
      ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ ≤ t := by
    rcases Nat.eq_zero_or_pos ⌈t / τ⌉₊ with h | h
    · rw [h] at h3 ⊢
      norm_num at h3 ⊢
      exact ⟨hτ.le, ht.1⟩
    · rw [Nat.cast_sub h]
      constructor <;> push_cast <;> linarith
  exact ⟨h1, ⟨ht.1.trans h3, h2⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    ⟨h5, h6.2.trans ht.2⟩, abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩⟩

private theorem apx_ix {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ∃ k < N, ⌈t / τ⌉₊ = k + 1 := by
  have h1 := (apx_rd hτ hN (Ioo_subset_Icc_self ht)).1
  have h2 : 0 < ⌈t / τ⌉₊ := Nat.ceil_pos.2 (div_pos ht.1 hτ)
  exact ⟨⌈t / τ⌉₊ - 1, by omega, by omega⟩

private theorem apx_int {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) (g : ℕ → ℕ → ℝ) :
    (∫ t, g ⌈t / τ⌉₊ (⌈t / τ⌉₊ - 1) ∂tm T = τ * ∑ k ∈ Finset.range N, g (k + 1) k) ∧
    ∀ n ≤ N, ∫ t in (0 : ℝ)..n * τ, g ⌈t / τ⌉₊ (⌈t / τ⌉₊ - 1) =
      τ * ∑ k ∈ Finset.range n, g (k + 1) k :=
  stp_int hτ hN (fun n => n) (fun n => n) g

private theorem apx_sq {E : Type*} [NormedAddCommGroup E] {τ T K : ℝ} (hτ : 0 < τ) {N : ℕ}
    (hN : N * τ = T) (y : ℕ → E) (h : τ * ∑ k ∈ Finset.range N, ‖y (k + 1)‖ ^ 2 ≤ K)
    (hK : K ≤ K ^ 2) : ∫ t, ‖stp τ y t‖ ^ 2 ∂tm T ≤ K ^ 2 :=
  ((apx_int hτ hN fun a _ => ‖y a‖ ^ 2).1.trans_le h).trans hK

/-- Telescoping of the discrete balance equations. -/
private theorem apx_tel {τ T : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : N * τ = T) {y : ℕ → HH Ω}
    {g : ℕ → VV Ω} {S : ℕ → ℕ → HH Ω} (h : ∀ k < N, ∀ v : VV Ω, ⟪y (k + 1) - y k, inc Ω v⟫ +
      τ * ⟪gr Ω (g (k + 1)), gr Ω v⟫ = τ * ⟪S (k + 1) k, inc Ω v⟫) (v : VV Ω) {n : ℕ}
    (hn : n ≤ N) : ⟪y n - y 0, inc Ω v⟫ = ∫ r in (0 : ℝ)..n * τ,
      (-⟪gr Ω (g ⌈r / τ⌉₊), gr Ω v⟫ + ⟪S ⌈r / τ⌉₊ (⌈r / τ⌉₊ - 1), inc Ω v⟫) := by
  rw [(apx_int hτ hN fun a b => -⟪gr Ω (g a), gr Ω v⟫ + ⟪S a b, inc Ω v⟫).2 n hn]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h n (by omega) v
    rw [Finset.sum_range_succ, mul_add, ← h1, ← sub_add_sub_cancel (y (n + 1)) (y n) (y 0),
      inner_add_left]
    linarith

/-- The change of temperature in one step of the phase field. -/
private theorem apx_ts {R : HH Ω →L[ℝ] HH Ω} {η : ℝ} (hη : 0 < η) {θ φm φ : VV Ω}
    (hr : ∀ᵐ x ∂𝓛 Ω, |R (inc Ω φ - inc Ω φm) x| ≤ min 1 (η / 4)) :
    (∀ᵐ x ∂𝓛 Ω, |tsn Ω R θ φm φ x - inc Ω θ x| ≤ η / 2 * |inc Ω θ x|) ∧
      ‖tsn Ω R θ φm φ - inc Ω θ‖ ≤ η * ‖inc Ω θ‖ := by
  have hm : MemLp (fun x => inc Ω θ x * Real.exp (-(R (inc Ω φ - inc Ω φm) x))) 2
      (𝓛 Ω) := by
    refine (Lp.memLp (inc Ω θ)).of_le_mul (c := Real.exp 1) ((Lp.aestronglyMeasurable _).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _).neg)) ?_
    filter_upwards [hr] with x hx
    rw [norm_mul, mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [neg_abs_le (R (inc Ω φ - inc Ω φm) x), hx.trans (min_le_left _ _)]
  have h1 : ∀ᵐ x ∂𝓛 Ω, |tsn Ω R θ φm φ x - inc Ω θ x| ≤ η / 2 * |inc Ω θ x| := by
    filter_upwards [hr, mk_ae hm] with x hx h
    have h2 := Real.abs_exp_sub_one_le (x := -(R (inc Ω φ - inc Ω φm) x))
      ((abs_neg _).trans_le (hx.trans (min_le_left _ _)))
    rw [abs_neg] at h2
    have h3 := hx.trans (min_le_right _ _)
    rw [tsn, h, show ∀ a b : ℝ, a * b - a = (b - 1) * a by intros; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine ⟨h1, (Lp.norm_le_mul_norm_of_ae_le_mul (c := η / 2) ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  filter_upwards [h1, Lp.coeFn_sub (tsn Ω R θ φm φ) (inc Ω θ)] with x hx h
  rw [h]
  exact hx

/-- The quotient of the heat source and the temperature is integrable. -/
private theorem apx_qt (hΩ : Dm Ω) {ε : ℝ} (hε : 0 < ε) (μ : VV Ω) {Θ : HH Ω} (hΘ : Pb Ω Θ) :
    Integrable (fun x => fe Ω ε μ x / Θ x) (𝓛 Ω) := by
  have : IsFiniteMeasure (𝓛 Ω) := ⟨by simpa using hΩ.2.1.measure_lt_top⟩
  obtain ⟨m, M, hm, h⟩ := hΘ
  refine Integrable.of_bound (C := 1 / ε / m) ((Lp.aestronglyMeasurable _).aemeasurable.div
    (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable ?_
  filter_upwards [h, sch_fe hΩ hε μ] with x h1 h2
  rw [Real.norm_of_nonneg (div_nonneg h2.1 (hm.le.trans h1.1))]
  exact div_le_div₀ (by positivity) h2.2 hm h1.1

/-- Hypotheses on a discrete solution with small steps. -/
private structure apx_H (p : Par) (Ω : Set (Sp 3)) (T K c η ε : ℝ) (b Bh : ℝ → ℝ)
    (R : HH Ω →L[ℝ] HH Ω) (φ0 : VV Ω) (Θ0 σ0 : HH Ω) (τ : ℝ) (N : ℕ) (K₁ Sx : ℝ)
    (φ μ θ l z σ : ℕ → VV Ω) (s Θ : ℕ → HH Ω) : Prop where
  S : Sch p Ω b R ε τ N Sx φ0 Θ0 σ0 φ μ θ l z σ s Θ
  B : Bds p Ω c Bh ε τ N K₁ φ μ θ l z σ s Θ
  t0 : 0 < τ
  N1 : N * τ = T
  e0 : 0 < ε
  n0 : 0 < η
  r1 : ∀ k < N, ∀ᵐ x ∂𝓛 Ω, |R (inc Ω (φ (k + 1)) - inc Ω (φ k)) x| ≤ min 1 (η / 4)
  d1 : K₁ * √τ ≤ η ^ 2
  d2 : τ * K₁ ≤ η
  d3 : τ / ε ≤ η / 2
  d4 : τ ≤ η
  k1 : 1 ≤ K
  k2 : K₁ ≤ K
  k3 : Sx ≤ K
  bb : τ * ∑ k ∈ Finset.range N, ‖mk Ω fun x => b (inc Ω (φ (k + 1)) x)‖ ^ 2 ≤ K

variable {T K c η ε : ℝ} {b Bh : ℝ → ℝ} {R : HH Ω →L[ℝ] HH Ω} {φ0 : VV Ω} {Θ0 σ0 : HH Ω} {τ : ℝ}
  {N : ℕ} {K₁ Sx : ℝ} {φ μ θ l z σ : ℕ → VV Ω} {s Θ : ℕ → HH Ω}

private theorem apx_φ (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) {n : ℕ}
    (hn : n ≤ N) : ‖φ n‖ ≤ K ∧ ‖φ (n - 1)‖ ≤ K ∧ ‖inc Ω (φ n) - inc Ω (φ (n - 1))‖ ≤ η := by
  refine ⟨(h.B.φb n hn).trans h.k2, (h.B.φb _ (by omega)).trans h.k2, ?_⟩
  rcases n with _ | k
  · simpa using h.n0.le
  · exact (le_abs_self _).trans (abs_le_of_sq_le_sq ((h.B.dφ k (by omega)).trans h.d1) h.n0.le)

private theorem apx_lz (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) {k : ℕ}
    (hk : k < N) : ∀ᵐ x ∂𝓛 Ω, inc Ω (θ (k + 1)) x = Real.exp (inc Ω (l (k + 1)) x) ∧
      inc Ω (z (k + 1)) x = Real.exp (p.q / 2 * inc Ω (l (k + 1)) x) := by
  obtain ⟨m, M, hm, h1⟩ := (h.S.th k hk).rng
  filter_upwards [h1, (h.S.th k hk).lg, (h.S.th k hk).zz] with x h1 h2 h3
  have h4 := hm.trans_le h1.1
  rw [h2, h3, Real.exp_log h4, Real.rpow_def_of_pos h4, mul_comm]
  exact ⟨rfl, rfl⟩

private theorem apx_Θ (hΩ : Dm Ω)
    (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) {k : ℕ}
    (hk : k < N) : ∀ᵐ x ∂𝓛 Ω, 0 < Θ (k + 1) x ∧
      |Θ (k + 1) x - inc Ω (θ (k + 1)) x| ≤ η * (1 + inc Ω (θ (k + 1)) x) := by
  obtain ⟨m, M, hm, h1⟩ := (h.S.th k hk).rng
  obtain ⟨m', M', hm', h2⟩ := h.S.Θb (k + 1) hk
  have h3 := (apx_ts (θ := θ (k + 1)) h.n0 (h.r1 k hk)).1
  have h4 := Lp.coeFn_add (tsn Ω R (θ (k + 1)) (φ k) (φ (k + 1))) (τ • fe Ω ε (μ (k + 1)))
  have h5 := Lp.coeFn_smul τ (fe Ω ε (μ (k + 1)))
  have h7 := h.n0
  filter_upwards [h1, h2, h3, h4, h5, sch_fe hΩ h.e0 (μ (k + 1))] with x h1 h2 h3 h4 h5 h6
  refine ⟨hm'.trans_le h2.1, ?_⟩
  rw [h.S.Θeq k hk, h4, Pi.add_apply, h5, Pi.smul_apply, smul_eq_mul, add_sub_right_comm]
  have h8 := mul_le_mul_of_nonneg_left h6.2 h.t0.le
  have h9 := h.d3
  have h10 := hm.trans_le h1.1
  have h11 := mul_pos h7 h10
  rw [mul_one_div] at h8
  rw [abs_of_pos h10] at h3
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg h.t0.le h6.1)]
  linarith

private theorem apx_pr (hΩ : Dm Ω)
    (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) :
    Integrable (fun t => ∫ x in Ω, fe Ω ε (stp τ μ t) x / stp τ Θ t x) (tm T) ∧
    (∀ t ∈ Ioo 0 T, Integrable (fun x => fe Ω ε (stp τ μ t) x / stp τ Θ t x)
      (𝓛 Ω)) ∧
    ∫ t, (∫ x in Ω, fe Ω ε (stp τ μ t) x / stp τ Θ t x) ∂tm T ≤ K := by
  refine ⟨(stp_memLp (T := T) h.t0 fun k => ∫ x in Ω, fe Ω ε (μ k) x / Θ k x).1.integrable
    one_le_two, fun t ht => ?_, ?_⟩
  · obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
    exact apx_qt hΩ h.e0 _ (h.S.Θb _ (e.trans_le hk))
  · exact ((apx_int h.t0 h.N1 fun a _ => ∫ x in Ω, fe Ω ε (μ a) x / Θ a x).1.trans_le
      h.B.pr).trans h.k2

private theorem apx_ar {a b s j τ : ℝ} (h : a ≤ b + τ * j) : a + τ * s ≤ b + τ * (s + j) := by
  linarith

/-- Monotone step functions. -/
private theorem apx_mst (hτ : 0 < τ) (hN : N * τ = T) {F : ℝ → ℝ} {G : ℕ → ℝ}
    (hF : ∀ t ∈ Ioo 0 T, ∀ k < N, ⌈t / τ⌉₊ = k + 1 → F t = G k)
    (hG : ∀ k, k + 1 < N → G k ≤ G (k + 1)) : MonotoneOn F (Ioo 0 T) := by
  have hG' : ∀ a d, a ≤ d → d < N → G a ≤ G d := by
    intro a d had
    induction d, had using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ d hd ih => exact fun h => (ih (by omega)).trans (hG d h)
  intro t₁ h₁ t₂ h₂ h12
  obtain ⟨a, ha, ea⟩ := apx_ix hτ hN h₁
  obtain ⟨d, hd, ed⟩ := apx_ix hτ hN h₂
  have h1 : ⌈t₁ / τ⌉₊ ≤ ⌈t₂ / τ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right h12 hτ.le)
  rw [hF t₁ h₁ a ha ea, hF t₂ h₂ d hd ed]
  exact hG' a d (by omega) hd

private theorem apx_mon (hΩ : Dm Ω) (hp : Asm p) {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M)
    (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) (ξ : VV Ω) (hξ : Bd Ω ξ)
    (h0 : ∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω ξ x) :
    MonotoneOn (fun t => ⟪inc Ω (stp τ l t) + R (inc Ω (stm τ φ t)), inc Ω ξ⟫ +
      ∫ r in (0 : ℝ)..⌈t / τ⌉₊ * τ, JJ Ω p.q (stp τ l r) (stp τ z r) fun i => gr Ω ξ i)
      (Ioo 0 T) := by
  refine apx_mst h.t0 h.N1 (G := fun k => ⟪inc Ω (l (k + 1)) + R (inc Ω (φ k)), inc Ω ξ⟫ +
    τ * ∑ j ∈ Finset.range (k + 1), JJ Ω p.q (l (j + 1)) (z (j + 1)) fun i => gr Ω ξ i) ?_ ?_
  · intro t _ k hk e
    have h1 := (apx_int h.t0 h.N1 fun a _ => JJ Ω p.q (l a) (z a) fun i => gr Ω ξ i).2 (k + 1) hk
    simp only [stp, stm, e, Nat.add_sub_cancel]
    rw [h1]
  · intro k hk
    have h1 := den_mon hΩ hp hR h.e0 h.t0 h.S hk ξ hξ h0
    beta_reduce
    rw [Finset.sum_range_succ _ (k + 1)]
    exact apx_ar h1

set_option maxHeartbeats 1000000 in
-- the structure has many fields, each checked up to unfolding of the step functions
private theorem apx_ap (hΩ : Dm Ω) (hp : Asm p) {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (hR : Sm Ω R Rv M)
    (h : apx_H p Ω T K c η ε b Bh R φ0 Θ0 σ0 τ N K₁ Sx φ μ θ l z σ s Θ) :
    Ap p Ω T K c η ε b Bh R φ0 Θ0 σ0 (fun t => ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) * τ)
      (fun t => (⌈t / τ⌉₊ : ℝ) * τ) (stp τ φ) (stm τ φ) (stp τ μ) (stp τ θ) (stp τ l) (stp τ z)
      (stp τ σ) (stp τ s) (stm τ s) (stp τ Θ)
      (stp τ fun k => tsn Ω R (θ k) (φ (k - 1)) (φ k)) := by
  have hK : K ≤ K ^ 2 := by nlinarith [h.k1]
  have hm : ∀ {E : Type _} [NormedAddCommGroup E] (y : ℕ → E), MemLp (stp τ y) 2 (tm T) ∧
    MemLp (stm τ y) 2 (tm T) := fun y => stp_memLp h.t0 y
  have hc : Monotone fun t : ℝ => ⌈t / τ⌉₊ := fun a d had =>
    Nat.ceil_mono (div_le_div_of_nonneg_right had h.t0.le)
  have h00 : ⌈(0 : ℝ) / τ⌉₊ = 0 := by simp
  exact
  { ρm1 := fun t ht => ⟨(apx_rd h.t0 h.N1 ht).2.2.2.1, (apx_rd h.t0 h.N1 ht).2.2.2.2.trans h.d4⟩
    ρ1 := fun t ht => ⟨(apx_rd h.t0 h.N1 ht).2.1, (apx_rd h.t0 h.N1 ht).2.2.1.trans h.d4⟩
    ρmon := ⟨fun a d had => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hc had)) h.t0.le,
      fun a d had => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le_sub_right (hc had) 1))
        h.t0.le⟩
    mφ := hm φ
    mμ := (hm μ).1
    mθ := (hm θ).1
    ml := (hm l).1
    mz := (hm z).1
    mσ := (hm σ).1
    ms := hm s
    mΘ := ⟨(hm Θ).1, (hm _).1⟩
    φb := fun t ht => apx_φ h (apx_rd h.t0 h.N1 ht).1
    Wb := fun t ht => (h.B.Wb _ (apx_rd h.t0 h.N1 ht).1).trans h.k2
    μb := apx_sq h.t0 h.N1 μ (h.B.μ2.trans h.k2) hK
    θb := apx_sq h.t0 h.N1 θ (h.B.θ2.trans h.k2) hK
    lb := apx_sq h.t0 h.N1 l (h.B.l2.trans h.k2) hK
    zb := apx_sq h.t0 h.N1 z (h.B.z2.trans h.k2) hK
    σb := apx_sq h.t0 h.N1 σ (h.B.σ2.trans h.k2) hK
    bb := ⟨(hm fun k => mk Ω fun x => b (inc Ω (φ k) x)).1,
      apx_sq h.t0 h.N1 (fun k => mk Ω fun x => b (inc Ω (φ k) x)) h.bb hK⟩
    sb := by
      intro t ht
      have h1 := (apx_rd h.t0 h.N1 ht).1
      filter_upwards [h.S.srng _ h1, h.S.srng (⌈t / τ⌉₊ - 1) (by omega)] with x h2 h3
      exact ⟨⟨h2.1, h2.2.trans h.k3⟩, h3.1, h3.2.trans h.k3⟩
    si := (congrArg s h00).trans h.S.si
    sσ := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      rw [stp, stp, e, h.S.sσ]
    sd := ((apx_int h.t0 h.N1 fun a d => ‖s a - s d‖ ^ 2).1.trans_le
      (mul_le_mul_of_nonneg_left h.B.ds h.t0.le)).trans h.d2
    φi := (congrArg φ h00).trans h.S.φi
    φe := by
      intro t ht v
      have h1 := apx_tel h.t0 h.N1 (y := fun k => inc Ω (φ k)) (g := μ)
        (S := fun _ k => Sf p Ω (s k) (inc Ω (φ k))) h.S.e1 v (apx_rd h.t0 h.N1 ht).1
      rw [h.S.φi] at h1
      exact h1
    σe := by
      intro t ht v
      have h1 := apx_tel h.t0 h.N1 (y := s) (g := σ)
        (S := fun a k => Ss p Ω (s a) (inc Ω (φ k))) h.S.seq v (apx_rd h.t0 h.N1 ht).1
      rw [h.S.si] at h1
      exact h1
    μe := by
      intro t ht v
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, stm, e, Nat.add_sub_cancel]
      exact h.S.e2 k hk v
    ϑθ := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, e, Nat.add_sub_cancel]
      exact (apx_ts h.n0 (h.r1 k hk)).2
    θl := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, e]
      exact apx_lz h hk
    θ1 := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, e]
      exact (h.B.θ1 k hk).trans h.k2
    l1 := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, e]
      exact (h.B.l1 k hk).trans h.k2
    Θθ := by
      intro t ht
      obtain ⟨k, hk, e⟩ := apx_ix h.t0 h.N1 ht
      simp only [stp, e]
      exact apx_Θ hΩ h hk
    pr := apx_pr hΩ h
    mon := apx_mon hΩ hp hR h
    ent := fun ξ hξ => den hΩ hp hR h.e0 h.t0 h.N1 h.S hξ }

/-- A small step that divides the time interval. -/
private theorem apx_sm {T K₁ M τ₀ τ₁ ε η : ℝ} (hT : 0 < T) (h0 : 0 < τ₀) (h1 : 0 < τ₁)
    (hη : 0 < η) : ∃ (N : ℕ) (τ : ℝ), 0 < τ ∧ N * τ = T ∧ τ ≤ τ₀ ∧ τ ≤ τ₁ ∧ τ ≤ η ∧
      M * √(K₁ * √τ) ≤ min 1 (η / 4) ∧ K₁ * √τ ≤ η ^ 2 ∧ τ * K₁ ≤ η ∧ τ / ε ≤ η / 2 := by
  have ht : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have key : ∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → f 0 = 0 → 0 < a →
      ∀ᶠ N : ℕ in atTop, f (T / N) ≤ a := by
    intro f a hf hf0 ha
    have h2 := (hf.tendsto 0).comp ht
    rw [hf0] at h2
    exact h2.eventually_le_const ha
  obtain ⟨N, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ((key id τ₀ continuous_id rfl h0).and
    ((key id τ₁ continuous_id rfl h1).and ((key id η continuous_id rfl hη).and
    ((key (fun τ => M * √(K₁ * √τ)) (min 1 (η / 4)) (by fun_prop) (by simp)
      (lt_min one_pos (by positivity))).and
    ((key (fun τ => K₁ * √τ) (η ^ 2) (by fun_prop) (by simp) (by positivity)).and
    ((key (fun τ => τ * K₁) η (by fun_prop) (by simp) hη).and
    ((key (fun τ => τ / ε) (η / 2) (by fun_prop) (by simp) (by positivity)).and
    (eventually_gt_atTop 0)))))))).exists
  have h10 : (0 : ℝ) < N := Nat.cast_pos.2 h9
  exact ⟨N, T / N, div_pos hT h10, mul_div_cancel₀ _ h10.ne', h2, h3, h4, h5, h6, h7, h8⟩

/-- Approximate solutions with an arbitrarily small error, for data truncated at level `ε`. -/
private theorem apx (hΩ : Dm Ω) (hp : Asm p) {c : ℝ} (hc : 1 ≤ c) {T : ℝ} (hT : 0 < T) (E0 : ℝ) :
    ∃ K ≥ 1, ∀ (b Bh : ℝ → ℝ) (R : HH Ω →L[ℝ] HH Ω) (Rv : VV Ω →L[ℝ] VV Ω) (M ε η : ℝ),
      Rg p c b Bh → Sm Ω R Rv M → 0 < ε → 0 < η → ∀ (φ0 : VV Ω) (Θ0 σ0 : HH Ω), Pb Ω Θ0 →
        (∀ᵐ x ∂𝓛 Ω, 0 ≤ σ0 x ∧ σ0 x ≤ 1) → Eph p Ω c Bh φ0 + ∫ x in Ω, Θ0 x ≤ E0 →
        -E0 ≤ ∫ x in Ω, Real.log (Θ0 x) → ∃ ρm ρ φ φm μ θ l z σ s sm Θ ϑ,
          Ap p Ω T K c η ε b Bh R φ0 Θ0 σ0 ρm ρ φ φm μ θ l z σ s sm Θ ϑ := by
  obtain ⟨τ₀, h0, Sx, hSx, hs⟩ := sch_ex hΩ hp hc hT
  obtain ⟨τ₁, h1, K₁, hK₁, he⟩ := est hΩ hp hc hT E0 Sx
  obtain ⟨K', hb⟩ := est_b hΩ hp hc hT K₁
  have ha := abs_nonneg K'
  have ha' := le_abs_self K'
  refine ⟨K₁ + |K'| + Sx, by linarith, fun b Bh R Rv M ε η hB hR hε hη φ0 Θ0 σ0 hΘ hσ hE hL => ?_⟩
  obtain ⟨N, τ, ht, hN, h2, h3, h4, h5, h6, h7, h8⟩ :=
    apx_sm (K₁ := K₁) (M := M) (ε := ε) hT h0 h1 hη
  obtain ⟨φ, μ, θ, l, z, σ, s, Θ, hS⟩ := hs τ ht h2 N hN.le b Bh R Rv M ε hB hR hε φ0 Θ0 σ0 hΘ hσ
  have hBd := he τ ht h3 N hN.le b Bh R Rv M ε hB hR hε φ0 Θ0 σ0 φ μ θ l z σ s Θ hE hL hS
  have hr : ∀ k < N, ∀ᵐ x ∂𝓛 Ω,
      |R (inc Ω (φ (k + 1)) - inc Ω (φ k)) x| ≤ min 1 (η / 4) := by
    intro k hk
    filter_upwards [hR.sup (inc Ω (φ (k + 1)) - inc Ω (φ k))] with x hx
    exact hx.trans ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hBd.dφ k hk)) hR.M0).trans
      h5)
  have hbb := hb τ ht N hN.le b Bh R Rv M ε Sx hB hR hε φ0 Θ0 σ0 φ μ θ l z σ s Θ hS hBd
    fun k hk => (hr k hk).mono fun x hx => hx.trans (min_le_left _ _)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, apx_ap hΩ hp hR ⟨hS, hBd, ht, hN, hε, hη, hr, h6,
    h7, h8, h4, by linarith, by linarith, by linarith, by linarith⟩⟩

end

/-! ### Pointwise weak compactness -/

section

/-- Diagonal argument on a countable index set. -/
private theorem wkp_diag {α : Type*} [Countable α] {F : ℕ → α → ℝ} {B : α → ℝ}
    (h : ∀ n a, |F n a| ≤ B a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a, ∃ c, Tendsto (fun n => F (φ n) a) atTop (𝓝 c) := by
  have hx : ∀ n, F n ∈ Set.pi univ fun a : α => Icc (-B a) (B a) :=
    fun n a _ => mem_Icc.2 (abs_le.1 (h n a))
  obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_univ_pi fun a : α =>
    (isCompact_Icc : IsCompact (Icc (-B a) (B a)))).tendsto_subseq hx
  exact ⟨φ, hφ, fun a => ⟨c a, (tendsto_pi_nhds.1 hc) a⟩⟩

/-- A bounded sequence that converges when tested on a dense set converges weakly. -/
private theorem wkp_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : ℝ} {y : ℕ → H} (hb : ∀ n, ‖y n‖ ≤ K) {D : Set H} (hD : Dense D)
    (h : ∀ e ∈ D, ∃ c, Tendsto (fun n => ⟪y n, e⟫) atTop (𝓝 c)) :
    ∃ z : H, ‖z‖ ≤ K ∧ ∀ w, Tendsto (fun n => ⟪y n, w⟫) atTop (𝓝 ⟪z, w⟫) := by
  obtain ⟨φ, hφ, z, hz, hw⟩ := cpt_weak hb
  refine ⟨z, hz, fun w => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨ψ, hψ, z', -, hw'⟩ := cpt_weak fun n => hb (ns n)
  have e1 : ∀ e ∈ D, ⟪z', e⟫ = ⟪z, e⟫ := by
    intro e he
    obtain ⟨c, hc⟩ := h e he
    rw [tendsto_nhds_unique (hw e) (hc.comp hφ.tendsto_atTop)]
    exact tendsto_nhds_unique (hw' e) (hc.comp (hns.comp hψ.tendsto_atTop))
  have e2 : (fun x : H => ⟪z', x⟫) = fun x => ⟪z, x⟫ :=
    Continuous.ext_on hD (by fun_prop) (by fun_prop) e1
  refine ⟨ψ, ?_⟩
  rw [← congrFun e2 w]
  exact hw' w

/-- The modulus of continuity is small. -/
private theorem wkp_mod (C t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s x : ℝ, |t - s| < δ →
    |x| < δ → C * √(|t - s| + x) < ε := by
  have hc : Continuous fun p : ℝ × ℝ => C * √(|t - p.1| + p.2) := by fun_prop
  have h0 : Tendsto (fun p : ℝ × ℝ => C * √(|t - p.1| + p.2)) (𝓝 (t, 0)) (𝓝 0) := by
    simpa using hc.tendsto (t, 0)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h0.eventually_lt_const hε)
  refine ⟨δ, hδ, fun s x hs hx => h (y := (s, x)) ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_sub_comm]
  exact ⟨hs, hx⟩

private theorem wkp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {T K : ℝ} (hT : 0 < T) {y : ℕ → ℝ → H}
    (hb : ∀ n, ∀ t ∈ Icc 0 T, ‖y n t‖ ≤ K) {D : Set H} (hD : Dense D)
    (hc : ∀ e ∈ D, ∃ C : ℝ, ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |⟪y n t - y n s, e⟫| ≤ C * √(|t - s| + 1 / (n + 1))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ z : ℝ → H, (∀ t ∈ Icc 0 T, ‖z t‖ ≤ K) ∧
      ∀ t ∈ Icc 0 T, ∀ w : H, Tendsto (fun n => ⟪y (κ n) t, w⟫) atTop (𝓝 ⟪z t, w⟫) := by
  classical
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨D', hsub, hcount, hD'⟩ := hD.exists_countable_dense_subset
  have := hcount.to_subtype
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨κ, hκ, hl⟩ := wkp_diag (α := ℚ × D') (B := fun p => K * ‖(p.2 : H)‖)
    (F := fun n p => if (p.1 : ℝ) ∈ Icc 0 T then ⟪y n p.1, (p.2 : H)⟫ else 0) (fun n p => by
      by_cases hp : (p.1 : ℝ) ∈ Icc 0 T
      · rw [ite_eq_left hp]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hb n _ hp) (norm_nonneg _))
      · rw [ite_eq_right hp, abs_zero]
        positivity)
  have key : ∀ t ∈ Icc 0 T, ∃ z : H, ‖z‖ ≤ K ∧
      ∀ w, Tendsto (fun n => ⟪y (κ n) t, w⟫) atTop (𝓝 ⟪z, w⟫) := by
    intro t ht
    refine wkp_weak (fun n => hb _ t ht) hD' fun e he => ?_
    obtain ⟨C, hC⟩ := hc e (hsub he)
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hs⟩ := wkp_mod C t (show (0 : ℝ) < ε / 3 by positivity)
    have hlt : max 0 (t - δ) < min T (t + δ) := max_lt (lt_min hT (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 := max_lt_iff.1 hq1
    have h2 := lt_min_iff.1 hq2
    have hq : (q : ℝ) ∈ Icc 0 T := ⟨h1.1.le, h2.1.le⟩
    have hqt : |t - q| < δ := by rw [abs_lt]; constructor <;> linarith
    obtain ⟨c, hcq⟩ := hl (q, ⟨e, he⟩)
    simp only [ite_eq_left hq] at hcq
    obtain ⟨N', hN'⟩ := Metric.cauchySeq_iff.1 hcq.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hsm : ∀ n ≥ N, |⟪y (κ n) t - y (κ n) q, e⟫| < ε / 3 := by
      intro n hn
      refine (hC (κ n) q hq t ht).trans_lt (hs _ _ hqt ?_)
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.one_div_le_one_div (hn.trans (hκ.id_le n))).trans_lt hN
    refine ⟨max N N', fun m hm n hn => ?_⟩
    have a1 := hsm m (le_of_max_le_left hm)
    have a2 := hsm n (le_of_max_le_left hn)
    have a3 := hN' m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [inner_sub_left] at a1 a2
    rw [Real.dist_eq, abs_lt] at a3 ⊢
    rw [abs_lt] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  choose! z hz hzl using key
  exact ⟨κ, hκ, z, hz, hzl⟩

end

/-! ### Compactness from monotonicity in time -/

section

/-- Monotone functions that converge at the rational points converge off a countable set. -/
private theorem hel_mono {T C : ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) (Ioo 0 T))
    (hb : ∀ n, ∀ t ∈ Ioo 0 T, |f n t| ≤ C) (hq : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 T →
      ∃ c, Tendsto (fun n => f n q) atTop (𝓝 c)) :
    ∀ᵐ t ∂tm T, ∃ c, Tendsto (fun n => f n t) atTop (𝓝 c) := by
  set L : ℝ → ℝ := fun t => liminf (fun n => f n t) atTop with hL
  have b1 : ∀ t ∈ Ioo 0 T, IsBoundedUnder (· ≤ ·) atTop fun n => f n t := fun t ht =>
    isBoundedUnder_of ⟨C, fun n => (abs_le.1 (hb n t ht)).2⟩
  have b2 : ∀ t ∈ Ioo 0 T, IsBoundedUnder (· ≥ ·) atTop fun n => f n t := fun t ht =>
    isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (hb n t ht)).1⟩
  have hm : MonotoneOn L (Ioo 0 T) := fun s hs t ht hst =>
    liminf_le_liminf (.of_forall fun n => hf n hs ht hst) (b2 s hs)
      (b1 t ht).isCoboundedUnder_ge
  have hS := hm.countable_not_continuousWithinAt
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hS.ae_notMem volume] with t ht1 ht
  have hc : ContinuousWithinAt L (Ioo 0 T) t := by
    by_contra h
    exact ht1 ⟨ht, h⟩
  refine ⟨L t, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ (b1 t ht) (b2 t ht)⟩
  by_contra! hlt
  have h1 := hc.eventually_lt_const hlt
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min T (t + δ) from
    lt_min ht.2 (by linarith))
  have h3 := lt_min_iff.1 hq2
  have hqm : (q : ℝ) ∈ Ioo 0 T := ⟨ht.1.trans hq1, h3.1⟩
  have h4 : L q < limsup (fun n => f n t) atTop := h2 ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hqm⟩
  obtain ⟨c, hc⟩ := hq q hqm
  have h5 : limsup (fun n => f n t) atTop ≤ limsup (fun n => f n q) atTop :=
    limsup_le_limsup (.of_forall fun n => hf n ht hqm hq1.le) (b2 t ht).isCoboundedUnder_le
      (b1 q hqm)
  rw [hc.limsup_eq, ← hc.liminf_eq] at h5
  exact absurd h4 (not_lt.2 h5)

/-- Ehrling's inequality with finitely many functionals. -/
private theorem hel_ehr {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : V →L[ℝ] H} (hι : IsCompactOperator ι)
    {e : ℕ → H} (he : Dense (Submodule.span ℝ (range e) : Set H)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ v : V, ‖ι v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 + m * ∑ k ∈ Finset.range m, ⟪ι v, e k⟫ ^ 2 := by
  by_contra! h
  choose v hv using h
  have hv0 : ∀ m, 0 < ‖v m‖ := by
    intro m
    rw [norm_pos_iff]
    rintro h0
    have := hv m
    simp [h0] at this
  set w : ℕ → V := fun m => ‖v m‖⁻¹ • v m with hw
  have hw1 : ∀ m, ‖w m‖ = 1 := fun m => by
    rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hv0 m).ne']
  have hwm : ∀ m : ℕ, δ + m * ∑ k ∈ Finset.range m, ⟪ι (w m), e k⟫ ^ 2 < ‖ι (w m)‖ ^ 2 := by
    intro m
    have h1 := mul_lt_mul_of_pos_left (hv m) (pow_pos (inv_pos.2 (hv0 m)) 2)
    simp only [hw, map_smul, norm_smul, norm_inv, norm_norm, real_inner_smul_left, mul_pow,
      ← Finset.mul_sum]
    refine lt_of_eq_of_lt ?_ h1
    have := (hv0 m).ne'
    field_simp
  have hK : IsCompact (closure (ι '' closedBall 0 1)) :=
    hι.isCompact_closure_image_closedBall _
  have ht : Tendsto (fun m => ι (w m)) atTop (𝓝 0) := by
    refine cpt_seq hK he (.of_forall fun m => subset_closure ⟨w m, by simp [hw1], rfl⟩)
      fun k => ?_
    rw [inner_zero_left]
    have h2 : Tendsto (fun m : ℕ => ‖ι‖ ^ 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h3 : Tendsto (fun m : ℕ => ⟪ι (w m), e k⟫ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun m => sq_nonneg _) ?_ h2
      filter_upwards [eventually_gt_atTop k] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le k).trans_lt hm
      rw [le_div_iff₀ hm0, mul_comm]
      have h4 := Finset.single_le_sum (f := fun k => ⟪ι (w m), e k⟫ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.2 hm)
      have h5 : ‖ι (w m)‖ ≤ ‖ι‖ := by simpa [hw1] using ι.le_opNorm (w m)
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      have h7 := mul_le_mul_of_nonneg_left h4 hm0.le
      linarith [hwm m]
    have h4 := h3.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h4
  have h1 := (ht.norm).pow 2
  rw [norm_zero, zero_pow two_ne_zero] at h1
  refine absurd hδ (not_lt.2 (ge_of_tendsto h1 (.of_forall fun m => ?_)))
  have : (0 : ℝ) ≤ m * ∑ k ∈ Finset.range m, ⟪ι (w m), e k⟫ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith [hwm m]

/-- Weakly convergent bounded functions that converge almost everywhere converge in `L²`. -/
private theorem hel_dct {T C : ℝ} {a : ℕ → ℝ → ℝ} {a0 : ℝ → ℝ}
    (ha : ∀ n, MemLp (a n) 2 (tm T)) (ha0 : MemLp a0 2 (tm T)) (hw : WL T a a0)
    (hb : ∀ n, ∀ᵐ t ∂tm T, |a n t| ≤ C)
    (hc : ∀ᵐ t ∂tm T, ∃ c, Tendsto (fun n => a n t) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ t, (a n t - a0 t) ^ 2 ∂tm T) atTop (𝓝 0) := by
  obtain ⟨b, hbm, hbl⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (ha n).aestronglyMeasurable.aemeasurable) hc
  have hall := ae_all_iff.2 hb
  have hbb : ∀ᵐ t ∂tm T, |b t| ≤ C := by
    filter_upwards [hall, hbl] with t h1 h2
    exact le_of_tendsto h2.abs (.of_forall h1)
  have hbL : MemLp b 2 (tm T) := MemLp.of_bound hbm.aestronglyMeasurable C hbb
  have h1 : Tendsto (fun n => ∫ t, (a n t - b t) ^ 2 ∂tm T) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := tm T)
      (F := fun n t => (a n t - b t) ^ 2) (f := fun _ => 0) (fun _ => (2 * C) ^ 2)
      (fun n => (((ha n).sub hbL).aestronglyMeasurable.pow 2)) (integrable_const _)
      (fun n => by
        filter_upwards [hb n, hbb] with t h1 h2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith))
      (by
        filter_upwards [hbl] with t ht
        simpa using (ht.sub_const (b t)).pow 2)
    simpa using this
  have h2 : WL T a b := strong_wl ha hbL (by simpa using h1)
  have h3 := wl_unique ha0 hbL hw h2
  refine h1.congr fun n => integral_congr_ae ?_
  filter_upwards [h3] with t ht
  rw [ht]

private theorem hel {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {ι : V →L[ℝ] H}
    (hι : IsCompactOperator ι) (hi : Function.Injective ι) {T K : ℝ} (hT : 0 < T)
    {u : ℕ → ℝ → V} (hu : ∀ n, MemLp (u n) 2 (tm T)) (hb : ∀ n, ∫ t, ‖u n t‖ ^ 2 ∂tm T ≤ K ^ 2)
    {e : ℕ → H} (he : Dense (Submodule.span ℝ (range e) : Set H))
    (hm : ∀ k, ∃ C : ℝ, ∀ n, ∃ g h : ℝ → ℝ, MonotoneOn g (Ioo 0 T) ∧ MonotoneOn h (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, |g t| ≤ C ∧ |h t| ≤ C) ∧ ∀ t ∈ Ioo 0 T, ⟪ι (u n t), e k⟫ = g t - h t) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ U : ℝ → V, MemLp U 2 (tm T) ∧
      Tendsto (fun n => ∫ t, ‖ι (u (κ n) t) - ι (U t)‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  classical
  have _ := hi
  choose C g h hg hh hbd heq using hm
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hC : ∀ k, 0 ≤ C k := fun k => (abs_nonneg _).trans (hbd k 0 _ hmid).1
  obtain ⟨φ, hφ, hl⟩ := wkp_diag (α := (ℚ × ℕ) × Bool) (B := fun p => C p.1.2)
    (F := fun n p => if (p.1.1 : ℝ) ∈ Ioo 0 T then
      (if p.2 then g p.1.2 n p.1.1 else h p.1.2 n p.1.1) else 0) (fun n p => by
      by_cases hp : (p.1.1 : ℝ) ∈ Ioo 0 T
      · rw [ite_eq_left hp]
        split
        · exact (hbd _ n _ hp).1
        · exact (hbd _ n _ hp).2
      · rw [ite_eq_right hp, abs_zero]
        exact hC _)
  obtain ⟨ψ, hψ, U, hU, hUb, hw⟩ := wl_exists (fun n => hu (φ n)) (fun n => hb (φ n))
  have hcv : ∀ k, ∀ᵐ t ∂tm T, ∃ c, Tendsto (fun n => ⟪ι (u (φ (ψ n)) t), e k⟫) atTop (𝓝 c) := by
    intro k
    have h1 := hel_mono (f := fun n => g k (φ n)) (fun n => hg k _)
      (fun n t ht => (hbd k _ t ht).1) fun q hq => by
        simpa only [ite_eq_left hq, ite_true] using hl ((q, k), true)
    have h2 := hel_mono (f := fun n => h k (φ n)) (fun n => hh k _)
      (fun n t ht => (hbd k _ t ht).2) fun q hq => by
        simpa only [ite_eq_left hq, Bool.false_eq_true, ite_false] using hl ((q, k), false)
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t ⟨c, hc⟩ ⟨d, hd⟩ ht
    refine ⟨c - d, ((hc.sub hd).comp hψ.tendsto_atTop).congr fun n => ?_⟩
    exact (heq k _ t ht).symm
  set y : ℕ → ℝ → V := fun n t => u (φ (ψ n)) t - U t with hy
  have hyL : ∀ n, MemLp (y n) 2 (tm T) := fun n => (hu _).sub hU
  have hz : ∀ k, Tendsto (fun n => ∫ t, ⟪ι (y n t), e k⟫ ^ 2 ∂tm T) atTop (𝓝 0) := by
    intro k
    set L : V →L[ℝ] ℝ := (innerSL ℝ (e k)).comp ι with hL
    have hLe : ∀ v, L v = ⟪ι v, e k⟫ := fun v => real_inner_comm _ _
    have h1 := hel_dct (C := 2 * C k) (a := fun n t => L (u (φ (ψ n)) t)) (a0 := fun t => L (U t))
      (fun n => L.comp_memLp' (hu _)) (L.comp_memLp' hU) (wl_clm hw L) (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [hLe, heq k _ t ht]
        have := hbd k (φ (ψ n)) t ht
        exact (abs_sub _ _).trans (by linarith)) (by simpa only [hLe] using hcv k)
    refine h1.congr fun n => integral_congr_ae (.of_forall fun t => ?_)
    simp only [hy]
    rw [← hLe, map_sub]
  have hyb : ∀ n, ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ 4 * K ^ 2 := by
    intro n
    have i1 := wlb_sqi (hu (φ (ψ n)))
    have i2 := wlb_sqi hU
    calc ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ ∫ t, (2 * ‖u (φ (ψ n)) t‖ ^ 2 + 2 * ‖U t‖ ^ 2) ∂tm T := by
          refine integral_mono (wlb_sqi (hyL n)) ((i1.const_mul 2).add (i2.const_mul 2))
            fun t => ?_
          have h1 := parallelogram_law_with_norm ℝ (u (φ (ψ n)) t) (U t)
          have h2 := mul_self_nonneg ‖u (φ (ψ n)) t + U t‖
          simp only [hy]
          linarith [sq ‖u (φ (ψ n)) t - U t‖, sq ‖u (φ (ψ n)) t‖, sq ‖U t‖]
      _ = 2 * ∫ t, ‖u (φ (ψ n)) t‖ ^ 2 ∂tm T + 2 * ∫ t, ‖U t‖ ^ 2 ∂tm T := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * K ^ 2 := by linarith [hb (φ (ψ n))]
  refine ⟨φ ∘ ψ, hφ.comp hψ, U, hU, ?_⟩
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (integral_nonneg fun t => sq_nonneg _), fun ε hε => ?_⟩
  have hδ : 0 < ε / (2 * (4 * K ^ 2 + 1)) := by positivity
  obtain ⟨m, hm⟩ := hel_ehr hι he hδ
  have h1 : Tendsto (fun n => (m : ℝ) * ∑ k ∈ Finset.range m, ∫ t, ⟪ι (y n t), e k⟫ ^ 2 ∂tm T)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.range m) fun k _ => hz k).const_mul (m : ℝ)
  filter_upwards [h1.eventually_lt_const (half_pos hε)] with n hn
  have ie : ∀ k, Integrable (fun t => ⟪ι (y n t), e k⟫ ^ 2) (tm T) := by
    intro k
    have := wlb_sqi (((innerSL ℝ (e k)).comp ι).comp_memLp' (hyL n))
    refine this.congr (.of_forall fun t => ?_)
    simp [real_inner_comm]
  have i0 := (wlb_sqi (hyL n)).const_mul (ε / (2 * (4 * K ^ 2 + 1)))
  have i1 := (integrable_finsetSum (Finset.range m) fun k _ => ie k).const_mul (m : ℝ)
  have h2 : ∫ t, ‖ι (y n t)‖ ^ 2 ∂tm T ≤ ε / (2 * (4 * K ^ 2 + 1)) * ∫ t, ‖y n t‖ ^ 2 ∂tm T +
      m * ∑ k ∈ Finset.range m, ∫ t, ⟪ι (y n t), e k⟫ ^ 2 ∂tm T := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun k _ => ie k, ← integral_const_mul,
      ← integral_add i0 i1]
    exact integral_mono (wlb_sqi (ι.comp_memLp' (hyL n))) (i0.add i1) fun t => hm (y n t)
  have h3 : ε / (2 * (4 * K ^ 2 + 1)) * ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ((hyb n).trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq ?_
    have : 4 * K ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  simp only [hy, map_sub] at h2 h3 hn
  exact h2.trans_lt (by linarith)

end

/-! ### Extraction of a convergent subsequence -/

section

private theorem cpa_sep (Ω : Set (Sp 3)) :
    TopologicalSpace.SeparableSpace (HH Ω) ∧ TopologicalSpace.SeparableSpace (VV Ω) := by
  have := msc_fact
  have h1 : SecondCountableTopology (HH Ω) := Lp.SecondCountableTopology
  have h2 : SecondCountableTopology (KK Ω) := PiLp.secondCountableTopology 2 _
  have h3 : SecondCountableTopology (WithLp 2 (HH Ω × KK Ω)) :=
    WithLp.secondCountableTopology 2 _ _
  have h4 : SecondCountableTopology (VV Ω) := TopologicalSpace.Subtype.secondCountableTopology _
  exact ⟨inferInstance, inferInstance⟩

section Abs
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A bounded sequence whose image under a compact operator converges weakly. -/
private theorem cpa_lim {ι : V →L[ℝ] H} (hι : IsCompactOperator ι) {K : ℝ} {y : ℕ → V}
    (hb : ∀ n, ‖y n‖ ≤ K) {a : H}
    (h : ∀ w, Tendsto (fun n => ⟪ι (y n), w⟫) atTop (𝓝 ⟪a, w⟫)) :
    ∃ v, ‖v‖ ≤ K ∧ Tendsto (fun n => ι (y n)) atTop (𝓝 (ι v)) := by
  obtain ⟨φ, hφ, v, hv, h1⟩ := cpt_weak hb
  have h2 : ι v = a := ext_inner_right ℝ fun w =>
    tendsto_nhds_unique (cpr_wk ι h1 w) ((h w).comp hφ.tendsto_atTop)
  refine ⟨v, hv, h2 ▸ tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨S, hS, hS'⟩ := hι.image_closedBall_subset_compact K
  obtain ⟨b, -, ψ, hψ, h3⟩ := hS.tendsto_subseq (x := fun n => ι (y (ns n)))
    fun n => hS' ⟨_, mem_closedBall_zero_iff.2 (hb _), rfl⟩
  have h4 : b = a := ext_inner_right ℝ fun w =>
    tendsto_nhds_unique (h3.inner tendsto_const_nhds)
      ((h w).comp (hns.comp hψ.tendsto_atTop))
  exact ⟨ψ, h4 ▸ h3⟩

/-- Cauchy-Schwarz in time. -/
private theorem cpa_cs {T M : ℝ} (hM : 0 ≤ M) {G : ℝ → ℝ} (hG : MemLp G 2 (tm T))
    (hb : ∫ t, ‖G t‖ ^ 2 ∂tm T ≤ M ^ 2) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) :
    |∫ r in a..b, G r| ≤ M * √|b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm]
    exact this hb' ha (le_of_not_ge hab)
  have h1 : 𝓛 (Ioc a b) ≤ tm T :=
    (Measure.restrict_mono (Ioc_subset_Ioc_left ha.1) le_rfl).trans (pea_le hb')
  have h2 := wlb_cs hM (hG.mono_measure h1) (memLp_const (1 : ℝ))
    ((integral_mono_measure h1 (.of_forall fun t => sq_nonneg _) (wlb_sqi hG)).trans hb)
  rw [intervalIntegral.integral_of_le hab]
  simpa [abs_of_nonneg (sub_nonneg.2 hab), measureReal_def, hab] using h2

private theorem cpa_I {T : ℝ} : ∀ᵐ t ∂tm T, t ∈ Icc 0 T :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht

private theorem cpa_sq {E : Type*} [NormedAddCommGroup E] {K : ℝ} (a : E) {b : E}
    (h : ‖b‖ ≤ K) : ‖a + b‖ ^ 2 ≤ 1 * (‖a‖ ^ 2 + ‖a‖ ^ 2) + 2 * K ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Bound for the integral of a function dominated by squares of norms. -/
private theorem cpa_ib {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {T c B K L : ℝ} (hT : 0 < T) (hc : 0 ≤ c) {u : ℝ → E} {w : ℝ → F} (hu : MemLp u 2 (tm T))
    (hw : MemLp w 2 (tm T)) (h1 : ∫ t, ‖u t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (h2 : ∫ t, ‖w t‖ ^ 2 ∂tm T ≤ L ^ 2) {f : ℝ → ℝ}
    (h : ∀ᵐ t ∂tm T, 0 ≤ f t ∧ f t ≤ c * (‖u t‖ ^ 2 + ‖w t‖ ^ 2) + B) :
    ∫ t, f t ∂tm T ≤ c * (K ^ 2 + L ^ 2) + T * B := by
  have i1 := (wlb_sqi hu).add (wlb_sqi hw)
  refine (integral_mono_of_nonneg (h.mono fun t ht => ht.1) ((i1.const_mul c).add
    (integrable_const B)) (h.mono fun t ht => ht.2)).trans ?_
  refine (integral_add (i1.const_mul c) (integrable_const B)).trans_le (add_le_add
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((integral_add (wlb_sqi hu) (wlb_sqi hw)).trans_le (add_le_add h1 h2)) hc)) (le_of_eq ?_))
  simp [measureReal_def, hT.le]

/-- Weak limits of measurable functions are measurable. -/
private theorem cpa_pet [TopologicalSpace.SeparableSpace H] {T : ℝ} {y : ℕ → ℝ → H} {z : ℝ → H}
    (hy : ∀ n, AEStronglyMeasurable (y n) (tm T))
    (h : ∀ᵐ t ∂tm T, ∀ w, Tendsto (fun n => ⟪y n t, w⟫) atTop (𝓝 ⟪z t, w⟫)) :
    AEStronglyMeasurable z (tm T) := by
  borelize H
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let F : H → ℕ → ℝ := fun x k => ⟪x, TopologicalSpace.denseSeq H k⟫
  have hF : Continuous F := continuous_pi fun k => by fun_prop
  have hi : Function.Injective F := fun a b hab =>
    (TopologicalSpace.denseRange_denseSeq H).eq_of_inner_left (𝕜 := ℝ) (congrFun hab)
  have me := hF.measurableEmbedding hi
  refine (me.aemeasurable_comp_iff.1 (aemeasurable_pi_iff.2 fun k => ?_)).aestronglyMeasurable
  exact aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => ((hy n).inner aestronglyMeasurable_const).aemeasurable)
    (h.mono fun t ht => ht (TopologicalSpace.denseSeq H k))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Dominated convergence in `L²(0,T;H)`. -/
private theorem cpa_dct {T B : ℝ} {f : ℕ → ℝ → H} (hf : ∀ n, AEStronglyMeasurable (f n) (tm T))
    (hb : ∀ n, ∀ᵐ t ∂tm T, ‖f n t‖ ≤ B)
    (h : ∀ᵐ t ∂tm T, Tendsto (fun n => f n t) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖f n t‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := tm T) (fun _ => B ^ 2)
    (F := fun n t => ‖f n t‖ ^ 2) (f := fun _ => 0) (fun n => (hf n).norm.pow 2)
    (integrable_const _) (fun n => (hb n).mono fun t ht => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (h.mono fun t ht => by simpa using ht.norm.pow 2)
  simpa using h1

omit [CompleteSpace H] in
/-- Pointwise weak convergence with a uniform bound implies weak convergence. -/
private theorem cpa_wl {T B : ℝ} {y : ℕ → ℝ → H} {z : ℝ → H}
    (hy : ∀ n, AEStronglyMeasurable (y n) (tm T))
    (hb : ∀ n, ∀ᵐ t ∂tm T, ‖y n t‖ ≤ B)
    (h : ∀ᵐ t ∂tm T, ∀ w, Tendsto (fun n => ⟪y n t, w⟫) atTop (𝓝 ⟪z t, w⟫)) : WL T y z := by
  intro w hw
  refine tendsto_integral_of_dominated_convergence (fun t => B * ‖w t‖)
    (fun n => (hy n).inner hw.aestronglyMeasurable) ((hw.integrable one_le_two).norm.const_mul B)
    (fun n => (hb n).mono fun t ht => ?_) (h.mono fun t ht => ht _)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

omit [CompleteSpace H] in
private theorem cpa_sb {T : ℝ} {y : ℕ → ℝ → H} {z : ℝ → H} (h : WL T y z) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) : WL T (fun n => y (κ n)) z :=
  fun w hw => (h w hw).comp hκ.tendsto_atTop

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Almost everywhere convergent subsequence. -/
private theorem cpa_ae {T : ℝ} {f : ℕ → ℝ → H} (hf : ∀ n, MemLp (f n) 2 (tm T))
    (h : Tendsto (fun n => ∫ t, ‖f n t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ t ∂tm T, Tendsto (fun n => f (κ n) t) atTop (𝓝 0) := by
  have h1 := (conv_tendsto_iff hf).1 h
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (g := fun _ => 0)
    two_ne_zero ?_).exists_seq_tendsto_ae
  exact h1.congr fun n => congrArg (eLpNorm · 2 (tm T)) (sub_zero (f n)).symm

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem cpa_add {T : ℝ} {f g : ℕ → ℝ → H} (hf : ∀ n, MemLp (f n) 2 (tm T))
    (hg : ∀ n, MemLp (g n) 2 (tm T))
    (h1 : Tendsto (fun n => ∫ t, ‖f n t‖ ^ 2 ∂tm T) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ t, ‖g n t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖f n t + g n t‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  have h3 := ((conv_tendsto_iff hf).1 h1).add ((conv_tendsto_iff hg).1 h2)
  rw [add_zero] at h3
  exact (conv_tendsto_iff fun n => (hf n).add (hg n)).2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h3 (fun _ => zero_le) fun n => eLpNorm_add_le one_le_two)

omit [CompleteSpace H] in
/-- Increment bound `2 * M * √(|t - s| + δ)` for an integral up to a rounded time. -/
private theorem cpa_eqc {T M : ℝ} (hM : 0 ≤ M) {G ρ : ℝ → ℝ} (hG : MemLp G 2 (tm T))
    (hb : ∫ t, ‖G t‖ ^ 2 ∂tm T ≤ M ^ 2) {δ : ℝ}
    (hρ : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T ∧ |ρ t - t| ≤ δ) {y : ℝ → H} {y0 e : H}
    (h : ∀ t ∈ Icc 0 T, ⟪y t - y0, e⟫ = ∫ r in (0 : ℝ)..ρ t, G r) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : |⟪y t - y s, e⟫| ≤ (2 * M) * √(|t - s| + δ) := by
  have e1 : ⟪y t - y s, e⟫ = ∫ r in ρ s..ρ t, G r := by
    rw [← intervalIntegral.integral_interval_sub_left (ii_memLp hG (hρ t ht).1)
      (ii_memLp hG (hρ s hs).1), ← h t ht, ← h s hs, ← inner_sub_left, sub_sub_sub_cancel_right]
  rw [e1, mul_assoc, mul_left_comm]
  refine (cpa_cs hM hG hb (hρ s hs).1 (hρ t ht).1).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have h1 := abs_le.1 (hρ s hs).2
  have h2 := abs_le.1 (hρ t ht).2
  have h3 : |ρ t - ρ s| ≤ 2 ^ 2 * (|t - s| + δ) := abs_le.2 (by
    constructor <;> linarith [abs_nonneg (t - s), neg_abs_le (t - s), le_abs_self (t - s)])
  refine (Real.sqrt_le_sqrt h3).trans ?_
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end Abs

variable {Ω : Set (Sp 3)} {p : Par}

/-- Bound for the norm of a function with values in `[0, K]`. -/
private theorem cpa_lp (hΩ : Dm Ω) (K : ℝ) : ∃ B, ∀ u : HH Ω,
    (∀ᵐ x ∂𝓛 Ω, 0 ≤ u x ∧ u x ≤ K) → ‖u‖ ≤ B := by
  have := conv_finite hΩ.2.1
  refine ⟨_, fun u hu => Lp.norm_le_of_ae_bound (abs_nonneg K) (hu.mono fun x hx => ?_)⟩
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2.trans (le_abs_self K)

/-- The source terms are bounded along trajectories. -/
private theorem cpa_src (hΩ : Dm Ω) (hp : Asm p) {F : ℝ → ℝ → ℝ} {α β γ δ : ℝ}
    (hF : ∀ a b, F a b = (α * a + β) * p.h b + (γ * a + δ)) (K : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ B, ∀ (s : ℝ → HH Ω) (f : ℝ → VV Ω), MemLp s 2 (tm T) → MemLp f 2 (tm T) →
      (∀ t ∈ Icc 0 T, (∀ᵐ x ∂𝓛 Ω, 0 ≤ s t x ∧ s t x ≤ K) ∧ ‖f t‖ ≤ K) →
      MemLp (fun t => mk Ω fun x => F (s t x) (inc Ω (f t) x)) 2 (tm T) ∧
        ∫ t, ‖mk Ω fun x => F (s t x) (inc Ω (f t) x)‖ ^ 2 ∂tm T ≤ B ^ 2 := by
  obtain ⟨H, hH0, hH⟩ := hp.hb
  obtain ⟨B0, hB0⟩ := cpa_lp hΩ K
  have hG : Continuous fun z : Fin 2 → ℝ => F (z 0) (z 1) := by
    have := hp.hc
    simp only [hF]
    fun_prop
  have hC : ∀ z : Fin 2 → ℝ,
      |F (z 0) (z 1)| ≤ ((|α| + |β|) * H + (|γ| + |δ|)) * (1 + ‖z‖) := fun z => by
    have h1 : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
    have h2 : ∀ a b : ℝ, |a * z 0 + b| ≤ (|a| + |b|) * (1 + ‖z‖) := fun a b => by
      refine (abs_add_le _ _).trans ((abs_mul a (z 0)).symm ▸ ?_)
      nlinarith [abs_nonneg a, mul_le_mul_of_nonneg_left h1 (abs_nonneg a),
        mul_nonneg (abs_nonneg b) (norm_nonneg z)]
    rw [hF]
    refine ((abs_add_le _ _).trans (add_le_add ?_ (h2 _ _))).trans_eq
      (b := (|α| + |β|) * (1 + ‖z‖) * H + (|γ| + |δ|) * (1 + ‖z‖)) (by ring)
    rw [abs_mul]
    exact mul_le_mul (h2 _ _) (hH _) (abs_nonneg _) (by positivity)
  obtain ⟨C', h0, h1⟩ := nem_norm (m := 2) hΩ.2.1
    (by positivity : 0 ≤ (|α| + |β|) * H + (|γ| + |δ|))
  refine ⟨√(T * (C' * (1 + (B0 + K))) ^ 2), fun s f hs hf hb => ?_⟩
  have h3 : ∀ᵐ t ∂tm T, ‖mk Ω fun x => F (s t x) (inc Ω (f t) x)‖ ≤ C' * (1 + (B0 + K)) :=
    cpa_I.mono fun t ht => by
      refine (h1 (fun z => F (z 0) (z 1)) hG hC ![s t, inc Ω (f t)]).trans
        (mul_le_mul_of_nonneg_left ?_ h0)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hB0 _ (hb t ht).1, cal_inc_le (f t), (hb t ht).2]
  refine ⟨MemLp.of_bound (nem_meas (m := 2) hΩ.2.1 hG hC (y := ![s, fun t => inc Ω (f t)])
    (Fin.forall_fin_two.2 ⟨hs.aestronglyMeasurable,
      ((inc Ω).comp_memLp' hf).aestronglyMeasurable⟩)) _ h3, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  refine (cpa_ib (u := fun _ => (0 : ℝ)) (w := fun _ => (0 : ℝ)) (c := 0) (K := 0) (L := 0)
    (B := (C' * (1 + (B0 + K))) ^ 2) hT le_rfl MemLp.zero' MemLp.zero' (by simp) (by simp)
    (h3.mono fun t ht => ⟨sq_nonneg _, ?_⟩)).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by simp)

/-- The entropy flux through inner products. -/
private theorem cpa_jje {q C : ℝ} (l z ξ : VV Ω)
    (hξ : ∀ i, ∀ᵐ x ∂𝓛 Ω, |gr Ω ξ i x| ≤ C) :
    (JJ Ω q l z fun i => gr Ω ξ i) = ∑ i, (⟪gr Ω l i, gr Ω ξ i⟫ +
      2 / q * ⟪gr Ω z i, mk Ω fun x => inc Ω z x * gr Ω ξ i x⟫) ∧
    ∀ i, ‖mk Ω fun x => inc Ω z x * gr Ω ξ i x‖ ≤ |C| * ‖z‖ := by
  have h1 : ∀ i, MemLp (fun x => inc Ω z x * gr Ω ξ i x) 2 (𝓛 Ω) ∧
      ‖mk Ω fun x => inc Ω z x * gr Ω ξ i x‖ ≤ |C| * ‖inc Ω z‖ := fun i =>
    mk_mono ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))
      ((hξ i).mono fun x hx => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  refine ⟨?_, fun i => (h1 i).2.trans
    (mul_le_mul_of_nonneg_left (cal_inc_le _) (abs_nonneg _))⟩
  have h2 := fun i => cal_ii (gr Ω l i) (gr Ω ξ i)
  have h3 := fun i => (cal_ii (gr Ω z i) (mk Ω fun x => inc Ω z x * gr Ω ξ i x)).const_mul (2 / q)
  simp only [hh_inner, ← integral_const_mul]
  refine .symm ((Finset.sum_congr rfl fun i _ => (integral_add (h2 i) (h3 i)).symm).trans
    ((integral_finsetSum _ fun i _ => (h2 i).add (h3 i)).symm.trans (integral_congr_ae ?_)))
  filter_upwards [ae_all_iff.2 fun i => mk_ae (h1 i).1] with x hx
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, hx i]
  ring

/-- Integrability of the entropy flux tested with a fixed function. -/
private theorem cpa_jj (hΩ : Dm Ω) (q : ℝ) {ξ : VV Ω} (hξ : Bd Ω ξ) : ∃ C, 0 ≤ C ∧
    ∀ (T : ℝ) (l z : ℝ → VV Ω), MemLp l 2 (tm T) → MemLp z 2 (tm T) →
      Integrable (fun r => JJ Ω q (l r) (z r) fun i => gr Ω ξ i) (tm T) ∧
      ∀ r, |JJ Ω q (l r) (z r) fun i => gr Ω ξ i| ≤ C * (‖l r‖ ^ 2 + ‖z r‖ ^ 2) + C := by
  obtain ⟨C, -, hC⟩ := hξ
  refine ⟨3 * (‖ξ‖ + |2 / q| * |C|), by positivity, fun T l z hl hz => ?_⟩
  have key := fun r => cpa_jje (q := q) (l r) (z r) ξ hC
  refine (and_iff_right_of_imp fun hb => Integrable.mono' ((((wlb_sqi hl).add
    (wlb_sqi hz)).const_mul _).add (integrable_const _)) ?_ (.of_forall hb)).2 fun r => ?_
  · simp only [(key _).1]
    have hc : ∀ i, Continuous fun v : VV Ω => gr Ω v i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp (gr Ω).continuous
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (((hc i).comp_aestronglyMeasurable hl.aestronglyMeasurable).inner
      aestronglyMeasurable_const).add ((((hc i).comp_aestronglyMeasurable
        hz.aestronglyMeasurable).inner (mul_meas hΩ.2.1 hΩ.1.measurableSet
          ((inc Ω).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
          aestronglyMeasurable_const)).const_mul _)
  · rw [(key r).1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      ((‖ξ‖ + |2 / q| * |C|) * (‖l r‖ ^ 2 + ‖z r‖ ^ 2) + (‖ξ‖ + |2 / q| * |C|))
      fun i _ => ?_).trans_eq (by simp; ring))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a1 : |⟪gr Ω (l r) i, gr Ω ξ i⟫| ≤ ‖l r‖ * ‖ξ‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (cal_gr_le _ _) (cal_gr_le _ _) (norm_nonneg _) (norm_nonneg _))
    have a2 := mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul
      (cal_gr_le (z r) i) ((key r).2 i) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg (2 / q))
    refine (add_le_add a1 a2).trans ?_
    have a3 := mul_nonneg (norm_nonneg ξ) (by nlinarith [sq_nonneg (‖l r‖ - 1)] :
      0 ≤ 1 + (‖l r‖ ^ 2 + ‖z r‖ ^ 2) - ‖l r‖)
    have a4 : 0 ≤ |2 / q| * |C| * (1 + ‖l r‖ ^ 2) := by positivity
    nlinarith

/-- A sequence of bounded functions with bounded gradients and dense span in `L²(Ω)`. -/
private theorem cpa_fam (hΩ : Dm Ω) [TopologicalSpace.SeparableSpace (HH Ω)] :
    ∃ ξ : ℕ → VV Ω, (∀ k, Bd Ω (ξ k)) ∧
      Dense (Submodule.span ℝ (range fun k => inc Ω (ξ k)) : Set (HH Ω)) := by
  have h1 : Dense {v : VV Ω | Bd Ω v} := fun v => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨ζ, w, hw, h⟩ := density hΩ v hε
    exact ⟨w, res_bd hw, by rwa [dist_comm, dist_eq_norm]⟩
  have h2 : Dense (inc Ω '' {v : VV Ω | Bd Ω v}) :=
    (gel hΩ.1).dense.dense_image (inc Ω).continuous h1
  have : SecondCountableTopology (HH Ω) := UniformSpace.secondCountable_of_separable _
  obtain ⟨S, hS, hS', hd⟩ := h2.exists_countable_dense_subset
  obtain ⟨e, he⟩ := hS'.exists_eq_range hd.nonempty
  have h3 : ∀ k, ∃ ξ : VV Ω, Bd Ω ξ ∧ inc Ω ξ = e k := fun k => hS (he ▸ mem_range_self k)
  choose ξ h4 h5 using h3
  refine ⟨ξ, h4, hd.mono ?_⟩
  simp only [h5, ← he]
  exact Submodule.subset_span

private theorem cpa_nl {x a b v : ℝ} (hx : 0 ≤ x) (h : x ≤ (a + b) * v) :
    x ^ 2 ≤ 2 * v ^ 2 * (a ^ 2 + b ^ 2) + 0 := by
  nlinarith [pow_le_pow_left₀ hx h 2, mul_nonneg (sq_nonneg v) (sq_nonneg (a - b))]

/-- Integrands of the tested equations. -/
private theorem cpa_tst {T K B : ℝ} (hT : 0 < T) {μ : ℝ → VV Ω} {S : ℝ → HH Ω}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) (h1 : ∫ t, ‖μ t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (h2 : ∫ t, ‖S t‖ ^ 2 ∂tm T ≤ B ^ 2) (v : VV Ω) :
    MemLp (fun r => -⟪gr Ω (μ r), gr Ω v⟫ + ⟪S r, inc Ω v⟫) 2 (tm T) ∧
      ∫ r, ‖-⟪gr Ω (μ r), gr Ω v⟫ + ⟪S r, inc Ω v⟫‖ ^ 2 ∂tm T ≤
        √(2 * ‖v‖ ^ 2 * (K ^ 2 + B ^ 2)) ^ 2 := by
  have h3 : MemLp (fun r => ⟪gr Ω (μ r), gr Ω v⟫) 2 (tm T) :=
    ((gr Ω).comp_memLp' hμ).inner_const (gr Ω v)
  refine ⟨h3.neg.add (hS.inner_const (inc Ω v)), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have h3 : ∀ r, ‖-⟪gr Ω (μ r), gr Ω v⟫ + ⟪S r, inc Ω v⟫‖ ≤ (‖μ r‖ + ‖S r‖) * ‖v‖ := fun r => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, add_mul]
    exact add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul (est_grle _) (est_grle _)
      (norm_nonneg _) (norm_nonneg _))) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (cal_inc_le _) (norm_nonneg _)))
  have h4 := cpa_ib (c := 2 * ‖v‖ ^ 2) (B := 0) hT (by positivity) hμ hS h1 h2
    (.of_forall fun r => ⟨sq_nonneg _, cpa_nl (norm_nonneg _) (h3 r)⟩)
  rwa [mul_zero, add_zero] at h4

/-- Weak compactness of trajectories that solve an evolution equation. -/
private theorem cpa_wk (hΩ : Dm Ω) {T K K1 B : ℝ} (hT : 0 < T) {η : ℕ → ℝ}
    (hη : ∀ n, η n ≤ 1 / (n + 1)) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) {y : ℕ → ℝ → HH Ω}
    {y0 : HH Ω} (hb : ∀ n, ∀ t ∈ Icc 0 T, ‖y n t‖ ≤ K) {μ : ℕ → ℝ → VV Ω} {S : ℕ → ℝ → HH Ω}
    (hμ : ∀ n, MemLp (μ n) 2 (tm T)) (hS : ∀ n, MemLp (S n) 2 (tm T))
    (h1 : ∀ n, ∫ t, ‖μ n t‖ ^ 2 ∂tm T ≤ K1 ^ 2) (h2 : ∀ n, ∫ t, ‖S n t‖ ^ 2 ∂tm T ≤ B ^ 2)
    (he : ∀ n, ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪y n t - y0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..ρ n t, (-⟪gr Ω (μ n r), gr Ω v⟫ + ⟪S n r, inc Ω v⟫)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ z : ℝ → HH Ω, (∀ t ∈ Icc 0 T, ‖z t‖ ≤ K) ∧
      ∀ t ∈ Icc 0 T, ∀ w : HH Ω, Tendsto (fun n => ⟪y (κ n) t, w⟫) atTop (𝓝 ⟪z t, w⟫) := by
  have := (cpa_sep Ω).1
  refine wkp hT hb (gel hΩ.1).dense ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨2 * √(2 * ‖v‖ ^ 2 * (K1 ^ 2 + B ^ 2)), fun n s hs t ht => ?_⟩
  obtain ⟨h3, h4⟩ := cpa_tst hT (hμ n) (hS n) (h1 n) (h2 n) v
  exact cpa_eqc (Real.sqrt_nonneg _) h3 h4 (fun t ht => ⟨(hρ n t ht).1,
    (hρ n t ht).2.trans (hη n)⟩) (fun t ht => he n t ht v) hs ht

/-- Bound for the tested entropy. -/
private theorem cpa_bl (hΩ : Dm Ω) {K D : ℝ} {l ζ : VV Ω} {w : HH Ω} (hD : 0 ≤ D)
    (h1 : ∫ x in Ω, |inc Ω l x| ≤ K) (h2 : ‖w‖ ≤ K)
    (h3 : ∀ᵐ x ∂𝓛 Ω, |inc Ω ζ x| ≤ D) :
    |⟪inc Ω l + w, inc Ω ζ⟫| ≤ D * K + K * ‖inc Ω ζ‖ := by
  have := conv_finite hΩ.2.1
  rw [inner_add_left]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))))
  rw [hh_inner]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hD))
  rw [← integral_const_mul]
  refine integral_mono_ae (cal_ii _ _).abs
    ((((Lp.memLp (inc Ω l)).integrable one_le_two).abs).const_mul D) (h3.mono fun x hx => ?_)
  change |inc Ω l x * inc Ω ζ x| ≤ D * |inc Ω l x|
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Shift of a bounded function by a constant. -/
private theorem cpa_sh (hΩ : Dm Ω) (q : ℝ) {ξ : VV Ω} (hξ : Bd Ω ξ) :
    ∃ (D : ℝ) (o : VV Ω), 0 ≤ D ∧ (∀ᵐ x ∂𝓛 Ω, |inc Ω ξ x| ≤ D) ∧
      (∀ᵐ x ∂𝓛 Ω, |inc Ω o x| ≤ D) ∧ (Bd Ω o ∧ Bd Ω (ξ + o)) ∧
      (∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω o x) ∧
      (∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω (ξ + o) x) ∧
      (∀ i, gr Ω (ξ + o) i = gr Ω ξ i) ∧
      ∀ l z : VV Ω, (JJ Ω q l z fun i => gr Ω o i) = 0 := by
  obtain ⟨D, h1, h2⟩ := hξ
  obtain ⟨o, ho, ho'⟩ := cst_ex hΩ |D|
  have hD := abs_nonneg D
  have hD' := le_abs_self D
  have hz : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω o i x = 0 := fun i => by
    rw [ho']
    exact Lp.coeFn_zero ℝ 2 (𝓛 Ω)
  have hgs : ∀ i, gr Ω (ξ + o) i = gr Ω ξ i := fun i => by rw [map_add, ho', add_zero]
  have hco : ∀ᵐ x ∂𝓛 Ω, 0 ≤ inc Ω (ξ + o) x ∧ inc Ω (ξ + o) x ≤ 2 * |D| := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (inc Ω ξ) (inc Ω o), ho, h1] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2]
    constructor <;> linarith [abs_le.1 h3]
  have ho1 : ∀ᵐ x ∂𝓛 Ω, |inc Ω o x| ≤ |D| := ho.mono fun x hx => by
    rw [hx, abs_abs]
  refine ⟨|D|, o, hD, h1.mono fun x hx => hx.trans hD', ho1,
    ⟨⟨|D|, ho1, fun i => (hz i).mono fun x hx => by rwa [hx, abs_zero]⟩, ⟨2 * |D|,
      hco.mono fun x hx => abs_le.2 ⟨by linarith, hx.2⟩, fun i => ?_⟩⟩,
    ho.mono fun x hx => hD.trans_eq hx.symm, hco.mono fun x hx => hx.1, hgs, fun l z => ?_⟩
  · rw [hgs i]
    exact (h2 i).mono fun x hx => by linarith
  · refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_all_iff.2 hz] with x hx
    simp only [hx, mul_zero, Finset.sum_const_zero]

/-- Splitting an integral up to a monotone time into its positive and negative parts. -/
private theorem cpa_abs {T A B D : ℝ} {a b j ρ : ℝ → ℝ} (hj : Integrable j (tm T))
    (hD : ∫ t, |j t| ∂tm T ≤ D) (hρ : Monotone ρ) (hρ' : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T)
    (m1 : MonotoneOn (fun t => a t + b t + ∫ r in (0 : ℝ)..ρ t, j r) (Ioo 0 T))
    (m2 : MonotoneOn b (Ioo 0 T)) (h1 : ∀ t ∈ Ioo 0 T, |a t| ≤ A)
    (h2 : ∀ t ∈ Ioo 0 T, |b t| ≤ B) :
    ∃ g h : ℝ → ℝ, MonotoneOn g (Ioo 0 T) ∧ MonotoneOn h (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, |g t| ≤ A + B + D ∧ |h t| ≤ A + B + D) ∧
      ∀ t ∈ Ioo 0 T, a t = g t - h t := by
  have key : ∀ f : ℝ → ℝ, Integrable f (tm T) → (∀ r, 0 ≤ f r ∧ f r ≤ |j r|) →
      MonotoneOn (fun t => ∫ r in (0 : ℝ)..ρ t, f r) (Ioo 0 T) ∧
      ∀ t ∈ Ioo 0 T, |∫ r in (0 : ℝ)..ρ t, f r| ≤ D := by
    intro f hf h0
    have hm : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
        ∫ r in (0 : ℝ)..a, f r ≤ ∫ r in (0 : ℝ)..b, f r := fun a ha b hb hab =>
      intervalIntegral.integral_mono_interval le_rfl ha.1 hab (.of_forall fun r => (h0 r).1)
        (pea_ii hf hb)
    refine ⟨fun s hs t ht hst => hm _ (hρ' s (Ioo_subset_Icc_self hs)) _
      (hρ' t (Ioo_subset_Icc_self ht)) (hρ hst), fun t ht => ?_⟩
    have h1 := hρ' t (Ioo_subset_Icc_self ht)
    have hT : 0 ≤ T := ht.1.le.trans ht.2.le
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg h1.1 fun r _ => (h0 r).1)]
    refine (hm _ h1 T ⟨hT, le_rfl⟩ h1.2).trans (le_trans ?_ hD)
    rw [← tm_int hT]
    exact integral_mono hf hj.abs fun r => (h0 r).2
  obtain ⟨a1, a2⟩ := key _ hj.pos_part fun r =>
    ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  obtain ⟨b1, -⟩ := key _ hj.neg_part fun r =>
    ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  have hJ : ∀ t ∈ Ioo 0 T, ∫ r in (0 : ℝ)..ρ t, j r =
      (∫ r in (0 : ℝ)..ρ t, max (j r) 0) - ∫ r in (0 : ℝ)..ρ t, max (-j r) 0 := fun t ht => by
    have h1 := hρ' t (Ioo_subset_Icc_self ht)
    rw [← intervalIntegral.integral_sub (pea_ii hj.pos_part h1) (pea_ii hj.neg_part h1)]
    exact intervalIntegral.integral_congr fun r _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  refine ⟨_, _, m1.add b1, m2.add a1, fun t ht => ?_, fun t ht => by linarith [hJ t ht]⟩
  have c1 := h1 t ht
  have c2 := h2 t ht
  have c3 := a2 t ht
  have c4 := hJ t ht
  have c5 := (abs_nonneg _).trans c1
  rw [abs_le] at c1 c2 c3
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem cpa_rv {R : HH Ω →L[ℝ] HH Ω} {Rv : VV Ω →L[ℝ] VV Ω} {M : ℝ} (h : Sm Ω R Rv M)
    (v : VV Ω) : ‖Rv v‖ ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
  rw [vv_nsq, vv_nsq v, h.lift]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.nrm _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h.grd _) 2)

private theorem cpa_alg {G : Type*} [AddCommGroup G] {a b c d e f : G} (h1 : a = b + c)
    (h2 : d = e - f) : b - d = a - e + (f - c) := by
  rw [h1, h2]
  abel

section Main
variable {T K c : ℝ}
    {b Bh : ℕ → ℝ → ℝ} {R : ℕ → HH Ω →L[ℝ] HH Ω}
    {η ε : ℕ → ℝ} {φ0 : VV Ω} {Θ0 : ℕ → HH Ω} {σ0 : HH Ω}
    {ρm ρ : ℕ → ℝ → ℝ} {φ φm μ θ l z σ : ℕ → ℝ → VV Ω} {s sm Θ ϑ : ℕ → ℝ → HH Ω}
    (hA : ∀ n, Ap p Ω T K c (η n) (ε n) (b n) (Bh n) (R n) φ0 (Θ0 n) σ0 (ρm n) (ρ n) (φ n) (φm n)
      (μ n) (θ n) (l n) (z n) (σ n) (s n) (sm n) (Θ n) (ϑ n))
include hA

/-- The tested entropy is a difference of two bounded monotone functions. -/
private theorem cpa_dec (hΩ : Dm Ω) (hT : 0 < T)
    (hw : ∀ n, ∀ t ∈ Icc 0 T, ‖R n (inc Ω (φm n t))‖ ≤ K) {ξ : VV Ω} (hξ : Bd Ω ξ) :
    ∃ C : ℝ, ∀ n, ∃ g h : ℝ → ℝ, MonotoneOn g (Ioo 0 T) ∧ MonotoneOn h (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, |g t| ≤ C ∧ |h t| ≤ C) ∧ ∀ t ∈ Ioo 0 T,
        ⟪inc Ω (l n t) + R n (inc Ω (φm n t)), inc Ω ξ⟫ = g t - h t := by
  obtain ⟨Cj, hCj, hjj⟩ := cpa_jj hΩ p.q hξ
  obtain ⟨D, o, hD, hξD, hoD, ⟨hBo, hBs⟩, ho0, hs0, hgs, hJo⟩ := cpa_sh hΩ p.q hξ
  refine ⟨(D * K + K * ‖inc Ω ξ‖) + (D * K + K * ‖inc Ω o‖) + (Cj * (K ^ 2 + K ^ 2) + T * Cj),
    fun n => ?_⟩
  obtain ⟨hj, hjb⟩ := hjj T (l n) (z n) (hA n).ml (hA n).mz
  have m1 := (hA n).mon (ξ + o) hBs hs0
  have m2 := (hA n).mon o hBo ho0
  have e1 : ∀ w : HH Ω, ⟪w, inc Ω (ξ + o)⟫ = ⟪w, inc Ω ξ⟫ + ⟪w, inc Ω o⟫ := fun w => by
    rw [map_add, inner_add_right]
  simp only [hgs, e1] at m1
  simp only [hJo, intervalIntegral.integral_zero, add_zero] at m2
  have hb := fun t (ht : t ∈ Ioo 0 T) => hw n t (Ioo_subset_Icc_self ht)
  exact cpa_abs hj (cpa_ib hT hCj (hA n).ml (hA n).mz (hA n).lb (hA n).zb
    (.of_forall fun r => ⟨abs_nonneg _, hjb r⟩)) (hA n).ρmon.1 (fun t ht => ((hA n).ρ1 t ht).1)
    m1 m2 (fun t ht => cpa_bl hΩ hD ((hA n).l1 t ht) (hb t ht) hξD)
    fun t ht => cpa_bl hΩ hD ((hA n).l1 t ht) (hb t ht) hoD

set_option maxHeartbeats 300000 in
-- unification in the spaces `VV Ω` and `HH Ω` is slow
/-- Convergence of the phase field. -/
private theorem cpa_phi (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (hη : ∀ n, 0 < η n ∧ η n ≤ 1 / (n + 1)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ φ' : ℝ → VV Ω, (∀ t ∈ Icc 0 T, ‖φ' t‖ ≤ K) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (φ (κ n) t)) atTop (𝓝 (inc Ω (φ' t)))) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (φm (κ n) t)) atTop (𝓝 (inc Ω (φ' t)))) ∧
      MemLp φ' 2 (tm T) := by
  obtain ⟨B, hB⟩ := cpa_src hΩ hp (F := fun a b => (p.P * a - p.A) * p.h b) (α := p.P)
    (β := -p.A) (γ := 0) (δ := 0) (fun a b => by ring) K hT
  have hS := fun n => hB (sm n) (φm n) (hA n).ms.2 (hA n).mφ.2 fun t ht =>
    ⟨((hA n).sb t ht).mono fun x hx => hx.2, ((hA n).φb t ht).2.1⟩
  obtain ⟨κ, hκ, y, -, hy⟩ := cpa_wk hΩ hT (fun n => (hη n).2) (fun n => (hA n).ρ1)
    (y := fun n t => inc Ω (φ n t)) (y0 := inc Ω φ0)
    (fun n t ht => (cal_inc_le _).trans ((hA n).φb t ht).1) (fun n => (hA n).mμ)
    (S := fun n t => Sf p Ω (sm n t) (inc Ω (φm n t))) (fun n => (hS n).1) (fun n => (hA n).μb)
    (fun n => (hS n).2) fun n => (hA n).φe
  have key := @cpa_lim (HH Ω) (VV Ω) _ _ _ _ _ _ (inc Ω) (rellich hΩ) K
  have h3 : ∀ t, ∃ v : VV Ω, t ∈ Icc 0 T → ‖v‖ ≤ K ∧
      Tendsto (fun n => inc Ω (φ (κ n) t)) atTop (𝓝 (inc Ω v)) := fun t => by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨v, hv⟩ := key (fun n => ((hA (κ n)).φb t ht).1) (hy t ht)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose φ' h4 using h3
  have key := @meas_lift (HH Ω) (VV Ω) _ _ _ _ _ (cpa_sep Ω).2 (cpa_sep Ω).1 (inc Ω)
    (inc_inj hΩ.1) T φ'
  refine ⟨κ, hκ, φ', fun t ht => (h4 t ht).1, fun t ht => (h4 t ht).2, fun t ht => ?_, ?_⟩
  · have h5 : Tendsto (fun n => inc Ω (φ (κ n) t) - inc Ω (φm (κ n) t)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => ((hA (κ n)).φb t ht).2.2.trans (hη (κ n)).2)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ.tendsto_atTop)
    simpa using (h4 t ht).2.sub h5
  · refine MemLp.of_bound (key (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((inc Ω).comp_memLp' (hA (κ n)).mφ.1).aestronglyMeasurable)
      (cpa_I.mono fun t ht => (h4 t ht).2))) K (cpa_I.mono fun t ht => (h4 t ht).1)

/-- Convergence of the nutrient. -/
private theorem cpa_s (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (hη : ∀ n, 0 < η n ∧ η n ≤ 1 / (n + 1)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s' : ℝ → HH Ω,
      (∀ t ∈ Icc 0 T, ∀ w : HH Ω, Tendsto (fun n => ⟪s (κ n) t, w⟫) atTop (𝓝 ⟪s' t, w⟫)) ∧
      MemLp s' 2 (tm T) ∧ WL T (fun n => s (κ n)) s' := by
  have hKH := (cpa_sep Ω).1
  obtain ⟨B0, hB0⟩ := cpa_lp hΩ K
  obtain ⟨B, hB⟩ := cpa_src hΩ hp (F := fun a b => -p.C * a * p.h b + p.B * (p.sB - a))
    (α := -p.C) (β := 0) (γ := -p.B) (δ := p.B * p.sB) (fun a b => by ring) K hT
  have hb : ∀ n, ∀ t ∈ Icc 0 T, ‖s n t‖ ≤ B0 := fun n t ht =>
    hB0 _ (((hA n).sb t ht).mono fun x hx => hx.1)
  have hS := fun n => hB (s n) (φm n) (hA n).ms.1 (hA n).mφ.2 fun t ht =>
    ⟨((hA n).sb t ht).mono fun x hx => hx.1, ((hA n).φb t ht).2.1⟩
  obtain ⟨κ, hκ, y, hy', hy⟩ := cpa_wk hΩ hT (fun n => (hη n).2) (fun n => (hA n).ρ1)
    hb (fun n => (hA n).mσ)
    (S := fun n t => Ss p Ω (s n t) (inc Ω (φm n t))) (fun n => (hS n).1) (fun n => (hA n).σb)
    (fun n => (hS n).2) fun n => (hA n).σe
  have h4 : ∀ n, AEStronglyMeasurable (s (κ n)) (tm T) := fun n =>
    (hA (κ n)).ms.1.aestronglyMeasurable
  exact ⟨κ, hκ, y, hy, MemLp.of_bound (cpa_pet h4 (cpa_I.mono hy)) _ (cpa_I.mono hy'),
    cpa_wl h4 (fun n => cpa_I.mono (hb (κ n))) (cpa_I.mono hy)⟩

set_option maxHeartbeats 400000 in
-- unification in the spaces `VV Ω` and `HH Ω` is slow
/-- Strong convergence of the logarithm of the temperature. -/
private theorem cpa_l (hΩ : Dm Ω) (hT : 0 < T) {Rv : ℕ → VV Ω →L[ℝ] VV Ω} {M : ℕ → ℝ}
    (hR : ∀ n, Sm Ω (R n) (Rv n) (M n)) (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    {φ' l' : ℝ → VV Ω} (hφb : ∀ t ∈ Icc 0 T, ‖φ' t‖ ≤ K) (mφ : MemLp φ' 2 (tm T))
    (hφ : ∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (φm n t)) atTop (𝓝 (inc Ω (φ' t))))
    (ml : MemLp l' 2 (tm T)) (wl : WL T l l') : ∃ κ : ℕ → ℕ, StrictMono κ ∧
      Tendsto (fun n => ∫ t, ‖inc Ω (l (κ n) t) - inc Ω (l' t)‖ ^ 2 ∂tm T) atTop (𝓝 0) ∧
      ∀ᵐ t ∂tm T, Tendsto (fun n => inc Ω (l (κ n) t)) atTop (𝓝 (inc Ω (l' t))) := by
  have hKH := (cpa_sep Ω).1
  have hb : ∀ n, ∀ t ∈ Icc 0 T, ‖φm n t‖ ≤ K := fun n t ht => ((hA n).φb t ht).2.1
  have hRb : ∀ n, ∀ t ∈ Icc 0 T, ‖R n (inc Ω (φm n t))‖ ≤ K := fun n t ht =>
    ((hR n).nrm _).trans ((cal_inc_le _).trans (hb n t ht))
  have mu : ∀ n, MemLp (fun t => l n t + Rv n (φm n t)) 2 (tm T) := fun n =>
    (hA n).ml.add ((Rv n).comp_memLp' (hA n).mφ.2)
  have hu : ∀ n, ∫ t, ‖l n t + Rv n (φm n t)‖ ^ 2 ∂tm T ≤
      √(1 * (K ^ 2 + K ^ 2) + T * (2 * K ^ 2)) ^ 2 := fun n => by
    rw [Real.sq_sqrt (by positivity)]
    exact cpa_ib hT zero_le_one (hA n).ml (hA n).ml (hA n).lb (hA n).lb (cpa_I.mono fun t ht =>
      ⟨sq_nonneg _, cpa_sq _ ((cpa_rv (hR n) _).trans (hb n t ht))⟩)
  obtain ⟨ξ, hξ, hd⟩ := cpa_fam hΩ
  have e1 : ∀ n t, inc Ω (l n t + Rv n (φm n t)) = inc Ω (l n t) + R n (inc Ω (φm n t)) :=
    fun n t => by rw [map_add, (hR n).lift]
  obtain ⟨κ, hκ, U, mU, hU⟩ := @hel (HH Ω) (VV Ω) _ _ _ _ _ _ (inc Ω) (rellich hΩ)
    (inc_inj hΩ.1) T _ hT _ mu hu _ hd fun k => by
      simpa only [e1] using cpa_dec hA hΩ hT hRb (hξ k)
  have mr : ∀ n, MemLp (fun t => inc Ω (φ' t) - R n (inc Ω (φm n t))) 2 (tm T) := fun n =>
    ((inc Ω).comp_memLp' mφ).sub ((R n).comp_memLp' ((inc Ω).comp_memLp' (hA n).mφ.2))
  have hr : Tendsto (fun n => ∫ t, ‖inc Ω (φ' t) - R n (inc Ω (φm n t))‖ ^ 2 ∂tm T) atTop
      (𝓝 0) := by
    refine cpa_dct (B := K + K) (fun n => (mr n).aestronglyMeasurable)
      (fun n => cpa_I.mono fun t ht => (norm_sub_le _ _).trans (add_le_add
        ((cal_inc_le _).trans (hφb t ht)) (hRb n t ht))) (cpa_I.mono fun t ht => ?_)
    have a1 := squeeze_zero_norm (fun n => (hR n).nrm _)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hφ t ht))
    have a2 := (tendsto_const_nhds (x := inc Ω (φ' t))).sub (a1.add (hRl (inc Ω (φ' t))))
    simpa only [map_sub, sub_add_cancel, zero_add, sub_self] using a2
  have mv : MemLp (fun t => U t - φ' t) 2 (tm T) := mU.sub mφ
  have ml1 : ∀ n, MemLp (fun t => inc Ω (l (κ n) t)) 2 (tm T) := fun n =>
    (inc Ω).comp_memLp' (hA (κ n)).ml
  have hs : Tendsto (fun n => ∫ t, ‖inc Ω (l (κ n) t) - inc Ω (U t - φ' t)‖ ^ 2 ∂tm T) atTop
      (𝓝 0) := by
    refine (cpa_add (fun n => ((inc Ω).comp_memLp' (mu (κ n))).sub ((inc Ω).comp_memLp' mU))
      (fun n => mr (κ n)) hU (hr.comp hκ.tendsto_atTop)).congr fun n =>
        integral_congr_ae (.of_forall fun t => ?_)
    exact congrArg (‖·‖ ^ 2) (cpa_alg (e1 (κ n) t) (map_sub (inc Ω) (U t) (φ' t))).symm
  have h2 := wl_unique ((inc Ω).comp_memLp' mv) ((inc Ω).comp_memLp' ml)
    (strong_wl ml1 ((inc Ω).comp_memLp' mv) hs)
    (wl_clm (cpa_sb wl hκ) (inc Ω))
  have hs' := hs.congr fun n => integral_congr_ae (h2.mono fun t ht =>
    congrArg (fun y => ‖inc Ω (l (κ n) t) - y‖ ^ 2) ht)
  obtain ⟨ψ, hψ, h3⟩ := cpa_ae (fun n => (ml1 n).sub ((inc Ω).comp_memLp' ml)) hs'
  exact ⟨fun n => κ (ψ n), hκ.comp hψ, hs'.comp hψ.tendsto_atTop, h3.mono fun t ht =>
    tendsto_sub_nhds_zero_iff.1 ht⟩

end Main

private theorem cpa (hΩ : Dm Ω) (hp : Asm p) {T K c : ℝ} (hT : 0 < T) (hc : 1 ≤ c)
    {b Bh : ℕ → ℝ → ℝ} {R : ℕ → HH Ω →L[ℝ] HH Ω} {Rv : ℕ → VV Ω →L[ℝ] VV Ω} {M : ℕ → ℝ}
    (hR : ∀ n, Sm Ω (R n) (Rv n) (M n)) (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    {η ε : ℕ → ℝ} (hη : ∀ n, 0 < η n ∧ η n ≤ 1 / (n + 1)) {φ0 : VV Ω} {Θ0 : ℕ → HH Ω} {σ0 : HH Ω}
    {ρm ρ : ℕ → ℝ → ℝ} {φ φm μ θ l z σ : ℕ → ℝ → VV Ω} {s sm Θ ϑ : ℕ → ℝ → HH Ω}
    (hA : ∀ n, Ap p Ω T K c (η n) (ε n) (b n) (Bh n) (R n) φ0 (Θ0 n) σ0 (ρm n) (ρ n) (φ n) (φm n)
      (μ n) (θ n) (l n) (z n) (σ n) (s n) (sm n) (Θ n) (ϑ n)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ φ' μ' θ' l' z' σ' s', Cv Ω T K (fun n => φ (κ n))
      (fun n => φm (κ n)) (fun n => μ (κ n)) (fun n => θ (κ n)) (fun n => l (κ n))
      (fun n => z (κ n)) (fun n => σ (κ n)) (fun n => s (κ n)) φ' μ' θ' l' z' σ' s' := by
  have _ := hc
  obtain ⟨κ1, h1, φ', b1, c1, d1, m1⟩ := cpa_phi hA hΩ hp hT hη
  have hη1 : ∀ n, 0 < η (κ1 n) ∧ η (κ1 n) ≤ 1 / (n + 1) := fun n =>
    ⟨(hη _).1, (hη _).2.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.2 (h1.id_le n)) le_rfl))⟩
  obtain ⟨κ2, h2, s', c2, m2, w2⟩ := cpa_s (fun n => hA (κ1 n)) hΩ hp hT hη1
  obtain ⟨a, ha, μ', mμ, -, wμ⟩ := wl_exists (fun n => (hA (κ1 (κ2 n))).mμ)
    fun n => (hA _).μb
  obtain ⟨b, hb, θ', mθ, -, wθ⟩ := wl_exists (fun n => (hA (κ1 (κ2 (a n)))).mθ)
    fun n => (hA _).θb
  obtain ⟨d, hd, l', ml, -, wl⟩ := wl_exists (fun n => (hA (κ1 (κ2 (a (b n))))).ml)
    fun n => (hA _).lb
  obtain ⟨e, he, z', mz, -, wz⟩ := wl_exists (fun n => (hA (κ1 (κ2 (a (b (d n)))))).mz)
    fun n => (hA _).zb
  obtain ⟨f, hf, σ', mσ, -, wσ⟩ := wl_exists (fun n => (hA (κ1 (κ2 (a (b (d (e n))))))).mσ)
    fun n => (hA _).σb
  have h3 := ha.comp (hb.comp (hd.comp (he.comp hf)))
  have h23 := h2.comp h3
  have h123 := h1.comp h23
  obtain ⟨κ4, h4, lc, lt⟩ := cpa_l (fun n => hA (κ1 (κ2 (a (b (d (e (f n)))))))) hΩ hT
    (fun n => hR _) (fun u => (hRl u).comp h123.tendsto_atTop) b1 m1
    (fun t ht => (d1 t ht).comp h23.tendsto_atTop) ml (cpa_sb wl (he.comp hf))
  have h234 := (h23.comp h4).tendsto_atTop
  have h34 := (h3.comp h4).tendsto_atTop
  have w5 : WL T (fun n => s (κ1 (κ2 (a (b (d (e (f n)))))))) fun t => inc Ω (σ' t) :=
    fun w hw => by
      refine (wl_clm wσ (inc Ω) w hw).congr fun n => integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [(hA _).sσ t ht]
  have t5 := hf.comp h4
  have t4 := he.comp t5
  have t3 := hd.comp t4
  exact ⟨fun n => κ1 (κ2 (a (b (d (e (f (κ4 n))))))), h123.comp h4, φ', μ', θ', l', z', σ', s',
    { φb := b1
      φc := fun t ht => (c1 t ht).comp h234
      φmc := fun t ht => (d1 t ht).comp h234
      mφ := m1
      sc := fun t ht w => (c2 t ht w).comp h34
      ms := m2
      sσ := wl_unique m2 ((inc Ω).comp_memLp' mσ) (cpa_sb w2 h3) w5
      mμ, mθ, ml, mz, mσ, lc, lt
      wμ := cpa_sb wμ (hb.comp t3)
      wθ := cpa_sb wθ t3
      wl := cpa_sb wl t4
      wz := cpa_sb wz t5
      wσ := cpa_sb wσ h4 }⟩

end

/-! ### Identification of nonlinear limits -/

section

variable {Ω : Set (Sp 3)}

private lemma idn_c_cont (k : ℝ) : Continuous (phs_cl k) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma idn_c_le {k : ℝ} (hk : 0 ≤ k) (r : ℝ) : |phs_cl k r| ≤ k :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma idn_c_eq {k r : ℝ} (h : |r| ≤ k) : phs_cl k r = r := by
  rw [phs_cl, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

private lemma idn_c_sgn (r : ℝ) : 0 ≤ r * phs_cl 1 r ∧ (r * phs_cl 1 r = 0 → r = 0) := by
  rcases le_or_gt |r| 1 with h | h
  · rw [idn_c_eq h]
    exact ⟨mul_self_nonneg r, mul_self_eq_zero.1⟩
  · rcases lt_abs.1 h with h | h
    · rw [phs_cl, min_eq_left h.le, max_eq_right (by norm_num)]
      exact ⟨by linarith, fun h' => by linarith⟩
    · rw [phs_cl, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith, fun h' => by linarith⟩

/-- Cut-off factors allow to replace `v` by its truncation. -/
private lemma idn_cut (k v s : ℝ) :
    v * (s * max 0 (k - |v|)) = phs_cl k v * (s * max 0 (k - |v|)) := by
  rcases le_or_gt |v| k with h | h
  · rw [idn_c_eq h]
  · rw [max_eq_left (by linarith), mul_zero, mul_zero, mul_zero]

private lemma idn_pos (k a v : ℝ) :
    0 ≤ (a - phs_cl k v) * (phs_cl 1 (a - v) * max 0 (k - |v|)) ∧
      ((a - phs_cl k v) * (phs_cl 1 (a - v) * max 0 (k - |v|)) = 0 → |v| < k → a = v) := by
  rw [sub_mul, ← idn_cut, ← sub_mul, ← mul_assoc]
  refine ⟨mul_nonneg (idn_c_sgn _).1 (le_max_left _ _), fun h hv => ?_⟩
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 ((idn_c_sgn _).2 h)
  · rw [max_eq_right (by linarith)] at h
    linarith

private theorem idn_mk_bd (hb : Bornology.IsBounded Ω) {f : Sp 3 → ℝ} {C : ℝ}
    (hf : MemLp f 2 (𝓛 Ω)) (hC : ∀ x, |f x| ≤ C) :
    ‖mk Ω f‖ ≤ |C| * ‖mk Ω fun _ => (1 : ℝ)‖ := by
  have := conv_finite hb
  refine (mk_mono hf.aestronglyMeasurable ?_).2
  filter_upwards [mk_ae (Ω := Ω) (f := fun _ => (1 : ℝ)) (memLp_const 1)] with x hx
  rw [hx, abs_one, mul_one]
  exact hC x

/-- Superposition operators with uniformly bounded functions, along sequences that converge for
almost every time. -/
private theorem idn_lim (hb : Bornology.IsBounded Ω) {m : ℕ} {T C : ℝ} (hC0 : 0 ≤ C)
    {F : ℕ → (Fin m → ℝ) → ℝ} {F0 : (Fin m → ℝ) → ℝ} (hF : ∀ n, Continuous (F n))
    (hF0 : Continuous F0) (hC : ∀ n z, |F n z| ≤ C) (hC' : ∀ z, |F0 z| ≤ C)
    (hl : ∀ (z : Fin m → ℝ) (zn : ℕ → Fin m → ℝ), Tendsto zn atTop (𝓝 z) →
      Tendsto (fun n => F n (zn n)) atTop (𝓝 (F0 z)))
    {y : ℕ → Fin m → ℝ → HH Ω} {y0 : Fin m → ℝ → HH Ω} (hy : ∀ n i, MemLp (y n i) 2 (tm T))
    (hy0 : ∀ i, MemLp (y0 i) 2 (tm T))
    (hc : ∀ᵐ t ∂tm T, ∀ i, Tendsto (fun n => y n i t) atTop (𝓝 (y0 i t))) :
    (∀ n, MemLp (fun t => mk Ω fun x => F n fun i => y n i t x) 2 (tm T)) ∧
      MemLp (fun t => mk Ω fun x => F0 fun i => y0 i t x) 2 (tm T) ∧
      (∃ M : ℝ, ∀ n, ∫ t, ‖mk Ω fun x => F n fun i => y n i t x‖ ^ 2 ∂tm T ≤ M ^ 2) ∧
      Tendsto (fun n => ∫ t, ‖(mk Ω fun x => F n fun i => y n i t x) -
        mk Ω fun x => F0 fun i => y0 i t x‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  have g1 : ∀ z : Fin m → ℝ, C ≤ C * (1 + ‖z‖) := fun z =>
    le_mul_of_one_le_right hC0 (by linarith [norm_nonneg z])
  have a1 := fun n z => (hC n z).trans (g1 z)
  have a2 := fun z => (hC' z).trans (g1 z)
  set B : ℝ := |C| * ‖mk Ω fun _ => (1 : ℝ)‖
  have b1 : ∀ n t, ‖mk Ω fun x => F n fun i => y n i t x‖ ≤ B := fun n t =>
    idn_mk_bd hb (nem_memLp hb (hF n) (a1 n) _) fun x => hC n _
  have b2 : ∀ t, ‖mk Ω fun x => F0 fun i => y0 i t x‖ ≤ B := fun t =>
    idn_mk_bd hb (nem_memLp hb hF0 a2 _) fun x => hC' _
  have m1 : ∀ n, MemLp (fun t => mk Ω fun x => F n fun i => y n i t x) 2 (tm T) := fun n =>
    MemLp.of_bound (nem_meas hb (hF n) (a1 n) fun i => (hy n i).aestronglyMeasurable) B
      (.of_forall (b1 n))
  have m2 : MemLp (fun t => mk Ω fun x => F0 fun i => y0 i t x) 2 (tm T) :=
    MemLp.of_bound (nem_meas hb hF0 a2 fun i => (hy0 i).aestronglyMeasurable) B (.of_forall b2)
  refine ⟨m1, m2, ⟨√(∫ _t, B ^ 2 ∂tm T), fun n => ?_⟩, ?_⟩
  · rw [Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)]
    exact integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _) (integrable_const _)
      (.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (b1 n t) 2)
  · rw [← integral_zero ℝ ℝ (μ := tm T)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
      (fun n => ((m1 n).sub m2).norm.integrable_sq.1) (integrable_const _)
      (fun n => .of_forall fun t => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (b1 n t) (b2 t))) 2
    · filter_upwards [hc] with t ht
      have h1 := conv_nem_hl hb hF hF0 a1 a2 hl (fun i => y0 i t) (fun n i => y n i t)
        (tendsto_pi_nhds.2 ht)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).pow 2
      rwa [zero_pow two_ne_zero] at h2

/-- Trajectories with a nonnegative product that has integral zero. -/
private lemma idn_zero {T : ℝ} {D W : ℝ → HH Ω} (hD : MemLp D 2 (tm T)) (hW : MemLp W 2 (tm T))
    (h0 : ∀ t, 0 ≤ᵐ[𝓛 Ω] fun x => D t x * W t x) (h : ∫ t, ⟪D t, W t⟫ ∂tm T = 0) :
    ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, D t x * W t x = 0 := by
  have h1 : ∀ t, 0 ≤ ⟪D t, W t⟫ := fun t => by
    rw [hh_inner]
    exact integral_nonneg_of_ae (h0 t)
  have h2 : Integrable (fun t => ⟪D t, W t⟫) (tm T) := wlb_int hD hW
  have h3 := (integral_eq_zero_iff_of_nonneg h1 h2).1 h
  filter_upwards [h3] with t ht
  have h4 : ∫ x in Ω, D t x * W t x = 0 := (hh_inner _ _).symm.trans ht
  have h5 : Integrable (fun x => D t x * W t x) (𝓛 Ω) :=
    (Lp.memLp (D t)).integrable_mul (Lp.memLp (W t))
  exact (integral_eq_zero_iff_of_nonneg_ae (h0 t) h5).1 h4

/-- Weak limits of nonlinear functions of strongly convergent sequences. -/
private theorem idn (hΩ : Dm Ω) {T K : ℝ} {g : ℕ → ℝ → ℝ} {g0 : ℝ → ℝ}
    (hg : ∀ n, Continuous (g n)) (hg0 : Continuous g0)
    (hl : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => g n (x n)) atTop (𝓝 (g0 y))) {u : ℕ → ℝ → HH Ω} {u0 : ℝ → HH Ω}
    (hu : ∀ n, MemLp (u n) 2 (tm T)) (hu0 : MemLp u0 2 (tm T))
    (hc : ∀ᵐ t ∂tm T, Tendsto (fun n => u n t) atTop (𝓝 (u0 t))) {y : ℕ → ℝ → HH Ω}
    {y0 : ℝ → HH Ω} (hy : ∀ n, MemLp (y n) 2 (tm T)) (hy0 : MemLp y0 2 (tm T))
    (hb : ∀ n, ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ K ^ 2) (hw : WL T y y0)
    (he : ∀ n, ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, y n t x = g n (u n t x)) :
    ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, y0 t x = g0 (u0 t x) := by
  have hB := hΩ.2.1
  suffices h : ∀ k : ℕ, ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω,
      |g0 (u0 t x)| < k → y0 t x = g0 (u0 t x) by
    filter_upwards [ae_all_iff.2 h] with t ht
    filter_upwards [ae_all_iff.2 ht] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt |g0 (u0 t x)|
    exact hx k hk
  intro k
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have c0 : ∀ f : ℝ → ℝ, Continuous f → Continuous fun z : Fin 2 → ℝ => f (z 1) := fun f hf =>
    hf.comp (continuous_apply 1)
  have cG : ∀ f : ℝ → ℝ, Continuous f → Continuous fun z : Fin 2 → ℝ => phs_cl k (f (z 1)) :=
    fun f hf => (idn_c_cont k).comp (c0 f hf)
  have cW : ∀ f : ℝ → ℝ, Continuous f → Continuous fun z : Fin 2 → ℝ =>
      phs_cl 1 (z 0 - f (z 1)) * max 0 (k - |f (z 1)|) := fun f hf =>
    ((idn_c_cont 1).comp ((continuous_apply 0).sub (c0 f hf))).mul
      (continuous_const.max (continuous_const.sub (c0 f hf).abs))
  have bW : ∀ a v : ℝ, |phs_cl 1 (a - v) * max 0 (k - |v|)| ≤ k := fun a v => by
    rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    exact (mul_le_of_le_one_left (le_max_left _ _) (idn_c_le zero_le_one _)).trans
      (max_le k0 (by linarith [abs_nonneg v]))
  have hY : ∀ n i, MemLp ((![y0, u n] : Fin 2 → ℝ → HH Ω) i) 2 (tm T) := fun n i => by
    fin_cases i
    exacts [hy0, hu n]
  have hY0 : ∀ i, MemLp ((![y0, u0] : Fin 2 → ℝ → HH Ω) i) 2 (tm T) := fun i => by
    fin_cases i
    exacts [hy0, hu0]
  have hYc : ∀ᵐ t ∂tm T, ∀ i, Tendsto (fun n => (![y0, u n] : Fin 2 → ℝ → HH Ω) i t) atTop
      (𝓝 ((![y0, u0] : Fin 2 → ℝ → HH Ω) i t)) := by
    filter_upwards [hc] with t ht i
    fin_cases i
    exacts [tendsto_const_nhds, ht]
  obtain ⟨G1, G2, ⟨M, G3⟩, G4⟩ := idn_lim hB (T := T) k0 (fun n => cG _ (hg n)) (cG _ hg0)
    (fun n z => idn_c_le k0 _) (fun z => idn_c_le k0 _)
    (fun z zn h => ((idn_c_cont k).tendsto _).comp (hl _ _ (tendsto_pi_nhds.1 h 1))) hY hY0 hYc
  obtain ⟨W1, W2, -, W4⟩ := idn_lim hB (T := T) k0 (fun n => cW _ (hg n)) (cW _ hg0)
    (fun n z => bW _ _) (fun z => bW _ _)
    (fun z zn h => by
      have h1 := hl _ _ (tendsto_pi_nhds.1 h 1)
      exact (((idn_c_cont 1).tendsto _).comp ((tendsto_pi_nhds.1 h 0).sub h1)).mul
        (tendsto_const_nhds.max (tendsto_const_nhds.sub h1.abs))) hY hY0 hYc
  have mG : ∀ f : ℝ → ℝ, Continuous f → ∀ a v : HH Ω,
      (mk Ω fun x => phs_cl k (f (v x))) =ᵐ[𝓛 Ω] fun x => phs_cl k (f (v x)) :=
    fun f hf a v => mk_ae (nem_memLp hB (C := k) (cG f hf) (fun z => (idn_c_le k0 _).trans
      (le_mul_of_one_le_right k0 (by linarith [norm_nonneg z]))) ![a, v])
  have mW : ∀ f : ℝ → ℝ, Continuous f → ∀ a v : HH Ω,
      (mk Ω fun x => phs_cl 1 (a x - f (v x)) * max 0 (k - |f (v x)|)) =ᵐ[𝓛 Ω]
        fun x => phs_cl 1 (a x - f (v x)) * max 0 (k - |f (v x)|) :=
    fun f hf a v => mk_ae (nem_memLp hB (C := k) (cW f hf) (fun z => (bW _ _).trans
      (le_mul_of_one_le_right k0 (by linarith [norm_nonneg z]))) ![a, v])
  have e1 := wl_strong hy hb hw W1 W2 W4
  have e2 := wl_strong G1 G3 (strong_wl G1 G2 G4) W1 W2 W4
  have e3 := tendsto_nhds_unique (e2.congr fun n => integral_congr_ae (by
    filter_upwards [he n] with t ht
    rw [hh_inner, hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [ht, mG _ (hg n) (y0 t) (u n t), mW _ (hg n) (y0 t) (u n t)] with x h1 h2 h3
    change (mk Ω fun x => phs_cl k (g n (u n t x))) x * (mk Ω fun x => phs_cl 1 (y0 t x -
      g n (u n t x)) * max 0 (k - |g n (u n t x)|)) x = _ * (mk Ω fun x => phs_cl 1 (y0 t x -
      g n (u n t x)) * max 0 (k - |g n (u n t x)|)) x
    rw [h1, h2, h3, ← idn_cut])) e1
  have e4 := integral_sub (wlb_int hy0 W2) (wlb_int G2 W2)
  rw [← e3, sub_self] at e4
  simp_rw [← inner_sub_left] at e4
  have p1 : ∀ t, (fun x => (y0 t - mk Ω fun x => phs_cl k (g0 (u0 t x))) x *
      (mk Ω fun x => phs_cl 1 (y0 t x - g0 (u0 t x)) * max 0 (k - |g0 (u0 t x)|)) x)
        =ᵐ[𝓛 Ω] fun x => (y0 t x - phs_cl k (g0 (u0 t x))) *
          (phs_cl 1 (y0 t x - g0 (u0 t x)) * max 0 (k - |g0 (u0 t x)|)) := fun t => by
    filter_upwards [mG _ hg0 (y0 t) (u0 t), mW _ hg0 (y0 t) (u0 t), Lp.coeFn_sub (y0 t)
      (mk Ω fun x => phs_cl k (g0 (u0 t x)))] with x h1 h2 h3
    rw [h3, h2, Pi.sub_apply, h1]
  have p2 := fun t => EventuallyLE.trans_eq (f := (0 : Sp 3 → ℝ)) (.of_forall fun x =>
    (idn_pos k (y0 t x) (g0 (u0 t x))).1) (p1 t).symm
  filter_upwards [idn_zero (hy0.sub G2) W2 p2 e4] with t ht
  filter_upwards [ht, p1 t] with x h1 h2
  exact (idn_pos k (y0 t x) (g0 (u0 t x))).2 (h2.symm.trans h1)

private lemma idn_amgm {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 3 * X ^ 2 * Y ≤ 2 * X ^ 3 + Y ^ 3 := by
  have := mul_nonneg (sq_nonneg (X - Y)) (by positivity : 0 ≤ 2 * X + Y)
  linarith

/-- Pointwise bound of the tail. -/
private lemma idn_exp {q : ℝ} (hq : 0 < q) (N l s : ℝ) :
    3 * s ^ 4 * (Real.exp (q / 2 * l) - phs_cl (Real.exp (q / 2 * N)) (Real.exp (q / 2 * l))) ^ 2 ≤
      Real.exp (-(2 * N / 3)) * (2 * s ^ 6 * Real.exp l + Real.exp (q / 2 * l) ^ 6) := by
  rcases le_or_gt l N with h | h
  · rw [idn_c_eq, sub_self, zero_pow two_ne_zero, mul_zero]
    · positivity
    · rw [abs_of_pos (Real.exp_pos _)]
      gcongr
  · set z := Real.exp (q / 2 * l)
    have z0 : 0 < z := Real.exp_pos _
    have h1 : Real.exp (q / 2 * N) ≤ z :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le (by positivity))
    have h2 : phs_cl (Real.exp (q / 2 * N)) z = Real.exp (q / 2 * N) := by
      rw [phs_cl, min_eq_left h1, max_eq_right]
      linarith [Real.exp_pos (q / 2 * N)]
    have h3 : (z - Real.exp (q / 2 * N)) ^ 2 ≤ z ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.exp_pos (q / 2 * N)]) 2
    have h4 : 1 ≤ Real.exp (-(2 * N / 3)) * Real.exp (l / 3) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      push_cast
      linarith
    have h5 : Real.exp l = Real.exp (l / 3) ^ 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h6 := idn_amgm (X := Real.exp (l / 3) * s ^ 2) (Y := z ^ 2) (by positivity)
      (by positivity)
    rw [h2, h5]
    calc 3 * s ^ 4 * (z - Real.exp (q / 2 * N)) ^ 2 ≤ 3 * s ^ 4 * z ^ 2 := by gcongr
      _ ≤ 3 * s ^ 4 * z ^ 2 * (Real.exp (-(2 * N / 3)) * Real.exp (l / 3) ^ 2) :=
        le_mul_of_one_le_right (by positivity) h4
      _ = Real.exp (-(2 * N / 3)) * (3 * (Real.exp (l / 3) * s ^ 2) ^ 2 * z ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        exact h6.trans_eq (by ring)

private lemma idn_eps {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ N n, a n ≤ e N + b N n) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ N, Tendsto (b N) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => .of_forall fun n => hr.trans_le (ha n), fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := (he.eventually_lt_const (half_pos hr)).exists
  filter_upwards [(hb N).eventually_lt_const (half_pos hr)] with n hn
  linarith [h N n]

private lemma idn_tri {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ^ 2 ≤ 3 * ‖a - b‖ ^ 2 + 3 * ‖b - c‖ ^ 2 + 3 * ‖d - c‖ ^ 2 := by
  have h : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖d - c‖ := by
    rw [norm_sub_rev d c]
    calc ‖a - d‖ = ‖(a - b) + (b - c) + (c - d)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖a - b‖ - ‖d - c‖),
    sq_nonneg (‖b - c‖ - ‖d - c‖)]

/-- Integral form of the embedding of `H¹(Ω)` into `L⁶(Ω)`. -/
private theorem idn_s6 (hΩ : Dm Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VV Ω,
    Integrable (fun x => inc Ω u x ^ 6) (𝓛 Ω) ∧
      ∫ x in Ω, inc Ω u x ^ 6 ≤ C * ‖u‖ ^ 6 := by
  obtain ⟨C, hC, h⟩ := sob6 (Or.inr rfl) hΩ
  refine ⟨C ^ 6, by positivity, fun u => ?_⟩
  have e0 : ∀ x, ‖inc Ω u x‖ ^ (6 : ℝ≥0∞).toReal = inc Ω u x ^ 6 := fun x => by
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, Even.pow_abs (by decide)]
  have h1 := (h u).1.integrable_norm_rpow (by norm_num) (by norm_num)
  have h2 := (h u).2
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (h u).1,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  simp_rw [e0] at h1 h2
  have h0 : 0 ≤ ∫ x in Ω, inc Ω u x ^ 6 := integral_nonneg fun x => by positivity
  refine ⟨h1, ?_⟩
  have h3 := pow_le_pow_left₀ (by positivity) h2 6
  rw [ENNReal.toReal_ofNat, ← Real.rpow_mul_natCast h0, mul_pow] at h3
  norm_num at h3
  exact h3

private lemma idn_int {X : Type*} [MeasurableSpace X] {ν : Measure X} {a b c : X → ℝ}
    {A E B Kb Kc : ℝ} (ha : Integrable a ν) (hb : Integrable b ν) (hc : Integrable c ν)
    (h : ∀ᵐ x ∂ν, A * a x ≤ E * (B * b x + c x)) (h1 : ∫ x, b x ∂ν ≤ Kb) (h2 : ∫ x, c x ∂ν ≤ Kc)
    (hE : 0 ≤ E) (hB : 0 ≤ B) : A * ∫ x, a x ∂ν ≤ E * (B * Kb + Kc) := by
  have h3 := integral_mono_ae (ha.const_mul A) (((hb.const_mul B).add hc).const_mul E) h
  simp only [Pi.add_apply] at h3
  rw [integral_const_mul, integral_const_mul, integral_add (hb.const_mul B) hc,
    integral_const_mul] at h3
  exact h3.trans (by gcongr)

private lemma idn_div {E K C s d : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C) (hs : 0 < s)
    (h : 3 * s ^ 4 * d ≤ E * (2 * s ^ 6 * K + C * s ^ 6)) : d ≤ E * ((|K| + C) * s ^ 2) := by
  have h3 : 0 ≤ s ^ 6 := by positivity
  have h2 : 2 * s ^ 6 * K + C * s ^ 6 ≤ 3 * s ^ 4 * ((|K| + C) * s ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self K) h3, mul_nonneg h3 (abs_nonneg K),
      mul_nonneg h3 hC]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity : 0 < 3 * s ^ 4)
  exact (mul_le_mul_of_nonneg_left h2 hE).trans_eq (by ring)

/-- Tail of `z = exp (q / 2 * f)` in `L²(Ω)`. -/
private theorem idn_tail (hΩ : Dm Ω) {q : ℝ} (hq : 0 < q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N K : ℝ) (f : HH Ω) (z : VV Ω),
      (∀ᵐ x ∂𝓛 Ω, inc Ω z x = Real.exp (q / 2 * f x)) →
      Integrable (fun x => Real.exp (f x)) (𝓛 Ω) → ∫ x in Ω, Real.exp (f x) ≤ K →
      ‖inc Ω z - mk Ω fun x => phs_cl (Real.exp (q / 2 * N)) (Real.exp (q / 2 * f x))‖ ^ 2 ≤
        Real.exp (-(2 * N / 3)) * ((|K| + C) * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, h6⟩ := idn_s6 hΩ
  refine ⟨C, hC, fun N K f z hz hi hK => ?_⟩
  have := conv_finite hΩ.2.1
  set M := Real.exp (q / 2 * N)
  have M0 : 0 ≤ M := (Real.exp_pos _).le
  have hc : Continuous fun r => phs_cl M (Real.exp (q / 2 * r)) :=
    (idn_c_cont M).comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have m1 : MemLp (fun x => phs_cl M (Real.exp (q / 2 * f x))) 2 (𝓛 Ω) :=
    MemLp.of_bound (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) M
      (.of_forall fun x => idn_c_le M0 _)
  set G := mk Ω fun x => phs_cl M (Real.exp (q / 2 * f x))
  have i1 : Integrable (fun x => (inc Ω z - G) x ^ 2) (𝓛 Ω) :=
    (Lp.memLp _).integrable_sq
  have e1 : ‖inc Ω z - G‖ ^ 2 = ∫ x in Ω, (inc Ω z - G) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hh_inner]
    simp_rw [← sq]
  have h1 : 3 * ‖z‖ ^ 4 * ‖inc Ω z - G‖ ^ 2 ≤
      Real.exp (-(2 * N / 3)) * (2 * ‖z‖ ^ 6 * K + C * ‖z‖ ^ 6) := by
    rw [e1]
    refine idn_int i1 hi (h6 z).1 ?_ hK (h6 z).2 (Real.exp_pos _).le (by positivity)
    filter_upwards [hz, Lp.coeFn_sub (inc Ω z) G, mk_ae m1] with x h1 h2 h3
    rw [h2, Pi.sub_apply, h3, h1]
    exact idn_exp hq N (f x) ‖z‖
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · have z0 : z = 0 := norm_eq_zero.1 h0.symm
    have z1 : ∀ᵐ x ∂𝓛 Ω, False := by
      filter_upwards [hz, Lp.coeFn_zero ℝ 2 (𝓛 Ω)] with x h1 h2
      rw [z0, map_zero, h2] at h1
      exact (Real.exp_pos _).ne h1
    rw [e1, integral_eq_zero_of_ae (z1.mono fun x hx => hx.elim)]
    positivity
  · exact idn_div (Real.exp_pos _).le hC h0 h1

private lemma idn_c_dif {k : ℝ} (hk : 0 ≤ k) (r : ℝ) : |r - phs_cl k r| ≤ |r| := by
  rcases le_or_gt |r| k with h | h
  · rw [idn_c_eq h, sub_self, abs_zero]
    exact abs_nonneg r
  · rcases lt_abs.1 h with h | h
    · rw [phs_cl, min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [phs_cl, min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private lemma idn_e1 {q : ℝ} (hq : 2 ≤ q) (l : ℝ) : Real.exp l ≤ Real.exp (q / 2 * l) + 1 := by
  rcases le_total l 0 with h | h
  · linarith [Real.exp_le_one_iff.2 h, Real.exp_pos (q / 2 * l)]
  · linarith [Real.exp_le_exp.2 (le_mul_of_one_le_left h (by linarith : 1 ≤ q / 2))]

private lemma idn_dcy (D : ℝ) :
    Tendsto (fun N : ℕ => Real.exp (-(2 * (N : ℝ) / 3)) * D) atTop (𝓝 0) := by
  rw [← zero_mul D]
  refine Tendsto.mul_const D (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_div_const three_pos

private lemma idn_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ} {f g : ℝ → E}
    (hf : MemLp f 2 (tm T)) (hg : MemLp g 2 (tm T)) :
    Integrable (fun t => ‖f t - g t‖ ^ 2) (tm T) := (hf.sub hg).norm.integrable_sq

/-- Strong convergence from strong convergence of truncations with uniformly small tails. -/
private theorem idn_str {E : Type*} [NormedAddCommGroup E] {T D : ℝ} {f : ℕ → ℝ → E} {f0 : ℝ → E}
    {G : ℕ → ℕ → ℝ → E} {G0 : ℕ → ℝ → E} (hf : ∀ n, MemLp (f n) 2 (tm T))
    (hf0 : MemLp f0 2 (tm T)) (hG : ∀ N n, MemLp (G N n) 2 (tm T))
    (hG0 : ∀ N, MemLp (G0 N) 2 (tm T))
    (h1 : ∀ N n : ℕ, ∫ t, ‖f n t - G N n t‖ ^ 2 ∂tm T ≤ Real.exp (-(2 * (N : ℝ) / 3)) * D)
    (h2 : ∀ N, Tendsto (fun n => ∫ t, ‖G N n t - G0 N t‖ ^ 2 ∂tm T) atTop (𝓝 0))
    (h3 : Tendsto (fun N => ∫ t, ‖f0 t - G0 N t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖f n t - f0 t‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  have e1 := ((idn_dcy D).const_mul 3).add (h3.const_mul 3)
  rw [mul_zero, add_zero] at e1
  refine idn_eps (fun n => integral_nonneg fun t => sq_nonneg _) (fun N n => ?_) e1
    (fun N => by simpa only [mul_zero] using (h2 N).const_mul 3)
  have i1 := (idn_sq (hf n) (hG N n)).const_mul 3
  have i2 := (idn_sq (hG N n) (hG0 N)).const_mul 3
  have i3 := (idn_sq hf0 (hG0 N)).const_mul 3
  have i4 : Integrable (fun t => 3 * ‖f n t - G N n t‖ ^ 2 + 3 * ‖G N n t - G0 N t‖ ^ 2) (tm T) :=
    i1.add i2
  have h4 := integral_mono (idn_sq (hf n) hf0) (i4.add i3) fun t =>
    idn_tri (f n t) (G N n t) (G0 N t) (f0 t)
  simp only [Pi.add_apply] at h4
  rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at h4
  linarith [h1 N n]

private lemma idn_trc (hb : Bornology.IsBounded Ω) {k : ℝ} (hk : 0 ≤ k) {g : ℝ → ℝ}
    (hg : Continuous g) (f : HH Ω) {z : HH Ω} (hz : ∀ᵐ x ∂𝓛 Ω, z x = g (f x)) :
    ‖z - mk Ω fun x => phs_cl k (g (f x))‖ ≤ ‖z‖ := by
  have := conv_finite hb
  have m1 : MemLp (fun x => phs_cl k (g (f x))) 2 (𝓛 Ω) :=
    MemLp.of_bound (((idn_c_cont k).comp hg).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)) k (.of_forall fun x => idn_c_le hk _)
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hz, mk_ae m1, Lp.coeFn_sub z (mk Ω fun x => phs_cl k (g (f x)))] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h2, ← h1, Real.norm_eq_abs, Real.norm_eq_abs]
  exact idn_c_dif hk _

private lemma idn_ex1 (hb : Bornology.IsBounded Ω) {q : ℝ} (hq : 2 ≤ q) (f : HH Ω) {z : HH Ω}
    (hz : ∀ᵐ x ∂𝓛 Ω, z x = Real.exp (q / 2 * f x)) :
    Integrable (fun x => Real.exp (f x)) (𝓛 Ω) := by
  have := conv_finite hb
  have h1 : Integrable (fun x => z x + 1) (𝓛 Ω) :=
    ((Lp.memLp z).integrable one_le_two).add (integrable_const 1)
  refine h1.mono' (Real.continuous_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hz] with x hx
  rw [hx, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact idn_e1 hq _

/-- Strong convergence of `z = θ ^ (q / 2)`. -/
private theorem zst (hΩ : Dm Ω) {q T K : ℝ} (hq : 2 ≤ q) (hT : 0 < T) {l z : ℕ → ℝ → VV Ω}
    {l0 z0 : ℝ → VV Ω} (hl : ∀ n, MemLp (l n) 2 (tm T)) (hl0 : MemLp l0 2 (tm T))
    (hz : ∀ n, MemLp (z n) 2 (tm T)) (hz0 : MemLp z0 2 (tm T))
    (hc : ∀ᵐ t ∂tm T, Tendsto (fun n => inc Ω (l n t)) atTop (𝓝 (inc Ω (l0 t))))
    (hb : ∀ n, ∫ t, ‖z n t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (he : ∀ n, ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, inc Ω (z n t) x =
      Real.exp (q / 2 * inc Ω (l n t) x))
    (he0 : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, inc Ω (z0 t) x =
      Real.exp (q / 2 * inc Ω (l0 t) x))
    (h1 : ∀ n, ∀ᵐ t ∂tm T, Integrable (fun x => Real.exp (inc Ω (l n t) x)) (𝓛 Ω) ∧
      ∫ x in Ω, Real.exp (inc Ω (l n t) x) ≤ K) :
    Tendsto (fun n => ∫ t, ‖inc Ω (z n t) - inc Ω (z0 t)‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
  have _ := hT
  have hB := hΩ.2.1
  have := conv_finite hB
  obtain ⟨C, hC, hD⟩ := idn_tail hΩ (q := q) (by linarith)
  have cE : Continuous fun r => Real.exp (q / 2 * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have cF : ∀ N : ℕ, Continuous fun w : Fin 1 → ℝ =>
      phs_cl (Real.exp (q / 2 * N)) (Real.exp (q / 2 * w 0)) := fun N =>
    (idn_c_cont _).comp (cE.comp (continuous_apply 0))
  have hL := fun N : ℕ => idn_lim hB (T := T) (Real.exp_pos (q / 2 * N)).le (fun _ => cF N) (cF N)
    (fun n w => idn_c_le (Real.exp_pos _).le _) (fun w => idn_c_le (Real.exp_pos _).le _)
    (fun w wn h => ((cF N).tendsto w).comp h) (y := fun n _ t => inc Ω (l n t))
    (y0 := fun _ t => inc Ω (l0 t)) (fun n _ => (inc Ω).comp_memLp' (hl n))
    (fun _ => (inc Ω).comp_memLp' hl0) (hc.mono fun t ht _ => ht)
  have hf0 : MemLp (fun t => inc Ω (z0 t)) 2 (tm T) := (inc Ω).comp_memLp' hz0
  have hf := fun n => (inc Ω).comp_memLp' (hz n)
  refine idn_str (D := (|K| + C) * K ^ 2) hf hf0 (fun N => (hL N).1) (fun N => (hL N).2.1)
    (fun N n => ?_) (fun N => (hL N).2.2.2) ?_
  · calc _ ≤ ∫ t, Real.exp (-(2 * (N : ℝ) / 3)) * ((|K| + C) * ‖z n t‖ ^ 2) ∂tm T := by
          refine integral_mono_ae (idn_sq (hf n) ((hL N).1 n))
            (((hz n).norm.integrable_sq.const_mul _).const_mul _) ?_
          filter_upwards [he n, h1 n] with t h2 h3
          exact hD N K (inc Ω (l n t)) (z n t) h2 h3.1 h3.2
      _ ≤ _ := by
          rw [integral_const_mul, integral_const_mul]
          gcongr
          exact hb n
  · rw [← integral_zero ℝ ℝ (μ := tm T)]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖inc Ω (z0 t)‖ ^ 2)
      (fun N => (idn_sq hf0 (hL N).2.1).1) hf0.norm.integrable_sq (fun N => ?_) ?_
    · filter_upwards [he0] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (idn_trc hB (Real.exp_pos _).le cE (inc Ω (l0 t)) ht) 2
    · filter_upwards [he0] with t ht
      have i1 := idn_ex1 hB hq (inc Ω (l0 t)) ht
      exact squeeze_zero (fun N => sq_nonneg _) (fun N => hD N _ (inc Ω (l0 t)) (z0 t) ht i1 le_rfl)
        (idn_dcy _)

end

/-! ### Limits of the equations -/

section

variable {Ω : Set (Sp 3)} {p : Par}

section Abs

variable {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace V] in
private theorem eql_wl_add {T : ℝ} {y y' : ℕ → ℝ → V} {z z' : ℝ → V}
    (hy : ∀ n, MemLp (y n) 2 (tm T)) (hy' : ∀ n, MemLp (y' n) 2 (tm T))
    (hz : MemLp z 2 (tm T)) (hz' : MemLp z' 2 (tm T)) (h : WL T y z) (h' : WL T y' z') :
    WL T (fun n t => y n t + y' n t) (fun t => z t + z' t) := by
  intro w hw
  have h1 := (h w hw).add (h' w hw)
  simp only [inner_add_left]
  rw [integral_add (wlb_int hz hw) (wlb_int hz' hw)]
  refine h1.congr fun n => ?_
  rw [integral_add (wlb_int (hy n) hw) (wlb_int (hy' n) hw)]

omit [CompleteSpace V] in
/-- Bounded sequences that converge weakly at every time. -/
private theorem eql_wl_pt {T M : ℝ} {y : ℕ → ℝ → V} {z : ℝ → V}
    (hy : ∀ n, MemLp (y n) 2 (tm T)) (hb : ∀ n, ∀ t ∈ Ioo 0 T, ‖y n t‖ ≤ M)
    (h : ∀ t ∈ Ioo 0 T, ∀ u : V, Tendsto (fun n => ⟪y n t, u⟫) atTop (𝓝 ⟪z t, u⟫)) :
    WL T y z := by
  intro w hw
  refine tendsto_integral_of_dominated_convergence (fun t => M * ‖w t‖)
    (fun n => (wlb_int (hy n) hw).aestronglyMeasurable) ?_ (fun n => ?_) ?_
  · exact (hw.integrable one_le_two).norm.const_mul M
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb n t ht) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h t ht (w t)

/-- Indicator function of `(0, a]`. -/
private noncomputable def eql_c (a s : ℝ) : ℝ := (Ioc 0 a).indicator (fun _ => 1) s

private theorem eql_c_le (a s : ℝ) : ‖eql_c a s‖ ≤ 1 := by
  rw [eql_c, indicator]
  split_ifs <;> simp

private theorem eql_c_meas (a : ℝ) : Measurable (eql_c a) :=
  measurable_const.indicator measurableSet_Ioc

private theorem eql_c_lim {r : ℕ → ℝ} {t s : ℝ} (hr : Tendsto r atTop (𝓝 t)) (hs : s ≠ t) :
    ∀ᶠ n in atTop, eql_c (r n) s = eql_c t s := by
  rcases lt_or_gt_of_ne hs with h | h
  · filter_upwards [hr.eventually_const_lt h] with n hn
    simp [eql_c, indicator, hn.le, h.le]
  · filter_upwards [hr.eventually_lt_const h] with n hn
    simp [eql_c, indicator, not_le.2 hn, not_le.2 h]

private theorem eql_c_int {T a : ℝ} (ha : a ∈ Icc 0 T) (g : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..a, g s = ∫ s, eql_c a s * g s ∂tm T := by
  have h1 : (fun s => eql_c a s * g s) = (Ioc 0 a).indicator g := by
    ext s
    simp only [eql_c, indicator]
    split_ifs <;> simp
  rw [h1, intervalIntegral.integral_of_le ha.1, tm, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_right ha.2]

/-- Limit of time integrals over `(0, r n)` with weakly, pointwise and strongly convergent parts. -/
private theorem eql_core {T M B t : ℝ} (ht : t ∈ Icc 0 T) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Icc 0 T) (hrt : Tendsto r atTop (𝓝 t)) {y : ℕ → ℝ → V} {z : ℝ → V}
    (hy : ∀ n, MemLp (y n) 2 (tm T)) (hyb : ∀ n, ∫ s, ‖y n s‖ ^ 2 ∂tm T ≤ B ^ 2)
    (hz : MemLp z 2 (tm T)) (h : WL T y z) (G : V →L[ℝ] K) (u : K) {f e : ℕ → ℝ → ℝ}
    {f0 : ℝ → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) (tm T))
    (hfb : ∀ n, ∀ s ∈ Ioo 0 T, |f n s| ≤ M)
    (hfl : ∀ s ∈ Ioo 0 T, Tendsto (fun n => f n s) atTop (𝓝 (f0 s)))
    (he : ∀ n, MemLp (e n) 2 (tm T))
    (hel : Tendsto (fun n => ∫ s, ‖e n s‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..r n, (-⟪G (y n s), u⟫ + (f n s + e n s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, (-⟪G (z s), u⟫ + f0 s))) := by
  set a : V := ContinuousLinearMap.adjoint G u with ha
  have hne : ∀ᵐ s ∂tm T, s ≠ t := ae_restrict_of_ae (Measure.ae_ne volume t)
  have hcm : ∀ b, AEStronglyMeasurable (eql_c b) (tm T) := fun b =>
    (eql_c_meas b).aestronglyMeasurable
  have hc2 : ∀ b, MemLp (eql_c b) 2 (tm T) := fun b =>
    MemLp.of_bound (hcm b) 1 (.of_forall (eql_c_le b))
  have hw : ∀ b, MemLp (fun s => eql_c b s • a) 2 (tm T) := fun b =>
    MemLp.of_bound ((hcm b).smul_const a) ‖a‖ (.of_forall fun s => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (eql_c_le b s))
  have hin : ∀ b (x : V) s, ⟪x, eql_c b s • a⟫ = eql_c b s * ⟪G x, u⟫ := fun b x s => by
    rw [real_inner_smul_right, ha, ContinuousLinearMap.adjoint_inner_right]
  -- weakly convergent part
  have h1 : Tendsto (fun n => ∫ s, eql_c (r n) s * ⟪G (y n s), u⟫ ∂tm T) atTop
      (𝓝 (∫ s, eql_c t s * ⟪G (z s), u⟫ ∂tm T)) := by
    have h2 : Tendsto (fun n => ∫ s, ‖eql_c (r n) s • a - eql_c t s • a‖ ^ 2 ∂tm T) atTop
        (𝓝 (∫ _, (0 : ℝ) ∂tm T)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * ‖a‖) ^ 2)
        (fun n => (((hw (r n)).sub (hw t)).aestronglyMeasurable.norm.pow 2)) (integrable_const _)
        (fun n => .of_forall fun s => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_smul, norm_smul]
        have h3 : ‖eql_c (r n) s - eql_c t s‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [eql_c_le (r n) s, eql_c_le t s])
        gcongr
      · filter_upwards [hne] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eql_c_lim hrt hs] with n hn
        simp [hn]
    rw [integral_zero] at h2
    simpa only [hin] using wl_strong hy hyb h (fun n => hw (r n)) (hw t) h2
  -- pointwise convergent part
  have h2 : Tendsto (fun n => ∫ s, eql_c (r n) s * f n s ∂tm T) atTop
      (𝓝 (∫ s, eql_c t s * f0 s ∂tm T)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hcm (r n)).mul (hf n)) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (eql_c_le _ _)).trans (hfb n s hs)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with s hs hs'
      refine ((hfl s hs).const_mul (eql_c t s)).congr' ?_
      filter_upwards [eql_c_lim hrt hs'] with n hn
      rw [hn]
  -- small part
  have h3 : Tendsto (fun n => ∫ s, eql_c (r n) s * e n s ∂tm T) atTop (𝓝 0) := by
    have h4 := wlb_small (M := √T) (fun n => hc2 (r n)) he (fun n => ?_) hel
    · refine h4.congr fun n => ?_
      simp [mul_comm]
    · have hT : 0 ≤ T := ht.1.trans ht.2
      rw [Real.sq_sqrt hT]
      calc ∫ s, ‖eql_c (r n) s‖ ^ 2 ∂tm T ≤ ∫ _, (1 : ℝ) ∂tm T :=
            integral_mono (wlb_sqi (hc2 (r n))) (integrable_const _)
              fun s => pow_le_one₀ (norm_nonneg _) (eql_c_le _ _)
        _ = T := by simp [hT]
  have i1 : ∀ b {x : ℝ → V}, MemLp x 2 (tm T) →
      Integrable (fun s => eql_c b s * ⟪G (x s), u⟫) (tm T) := fun b x hx => by
    simpa only [hin] using wlb_int hx (hw b)
  have i3 : ∀ b {x : ℝ → V}, MemLp x 2 (tm T) →
      Integrable (fun s => -(eql_c b s * ⟪G (x s), u⟫)) (tm T) := fun b x hx => (i1 b hx).neg
  have i2 : ∀ b {g : ℝ → ℝ}, MemLp g 2 (tm T) → Integrable (fun s => eql_c b s * g s) (tm T) :=
    fun b g hg => by simpa [mul_comm] using wlb_int (hc2 b) hg
  have hf2 : ∀ n, MemLp (f n) 2 (tm T) := fun n => MemLp.of_bound (hf n) M (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hfb n s hs)
  have hf0 : MemLp f0 2 (tm T) := by
    refine MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hf ?_) M ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hfl s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact le_of_tendsto (hfl s hs).norm (.of_forall fun n => hfb n s hs)
  have h5 := (h1.neg.add h2).add h3
  rw [add_zero] at h5
  have e0 : ∫ s in (0 : ℝ)..t, (-⟪G (z s), u⟫ + f0 s) =
      -(∫ s, eql_c t s * ⟪G (z s), u⟫ ∂tm T) + ∫ s, eql_c t s * f0 s ∂tm T := by
    rw [eql_c_int ht, ← integral_neg, ← integral_add (i3 t hz) (i2 t hf0)]
    exact integral_congr_ae (.of_forall fun s => by ring)
  rw [e0]
  refine h5.congr fun n => ?_
  have i4 : Integrable (fun s => -(eql_c (r n) s * ⟪G (y n s), u⟫) + eql_c (r n) s * f n s)
    (tm T) := (i3 _ (hy n)).add (i2 _ (hf2 n))
  rw [eql_c_int (hr n), ← integral_neg, ← integral_add (i3 _ (hy n)) (i2 _ (hf2 n)),
    ← integral_add i4 (i2 _ (he n))]
  exact integral_congr_ae (.of_forall fun s => by ring)

end Abs

/-- Product with the bounded function `h (f)`. -/
private noncomputable def eql_g (p : Par) (Ω : Set (Sp 3)) (f w : HH Ω) : HH Ω :=
  mk Ω fun x => p.h (f x) * w x

private theorem eql_g_mono (hp : Asm p) {H : ℝ} (hH : ∀ r, |p.h r| ≤ H) (f w : HH Ω) :
    MemLp (fun x => p.h (f x) * w x) 2 (𝓛 Ω) ∧
      ‖eql_g p Ω f w‖ ≤ |H| * ‖w‖ := by
  refine mk_mono ((hp.hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
    (Lp.aestronglyMeasurable w)) (.of_forall fun x => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hH _) (abs_nonneg _)

private theorem eql_g_ae (hp : Asm p) (f w : HH Ω) :
    eql_g p Ω f w =ᵐ[𝓛 Ω] fun x => p.h (f x) * w x := by
  obtain ⟨H, -, hH⟩ := hp.hb
  exact mk_ae (eql_g_mono hp hH f w).1

private theorem eql_g_nem (hp : Asm p) : ∃ C : ℝ, ∀ z : Fin 2 → ℝ,
    |p.h (z 0) * z 1| ≤ C * (1 + ‖z‖) := by
  obtain ⟨H, h0, hH⟩ := hp.hb
  refine ⟨H, fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hH _) ((norm_le_pi_norm z 1).trans (by linarith)) (abs_nonneg _) h0

private theorem eql_g_cont (hΩ : Dm Ω) (hp : Asm p) (w : HH Ω) :
    Continuous fun f : HH Ω => eql_g p Ω f w := by
  obtain ⟨C, hC⟩ := eql_g_nem hp
  have h1 := nem_cont hΩ.2.1 (F := fun z : Fin 2 → ℝ => p.h (z 0) * z 1)
    ((hp.hc.comp (continuous_apply 0)).mul (continuous_apply 1)) hC
  have h2 : Continuous fun f : HH Ω => (![f, w] : Fin 2 → HH Ω) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_const
  exact h1.comp h2

private theorem eql_g_sym (hp : Asm p) (f s w : HH Ω) :
    ⟪eql_g p Ω f s, w⟫ = ⟪s, eql_g p Ω f w⟫ := by
  rw [hh_inner, hh_inner]
  refine integral_congr_ae ?_
  filter_upwards [eql_g_ae hp f s, eql_g_ae hp f w] with x h1 h2
  rw [h1, h2]
  ring

private theorem eql_one (hΩ : Dm Ω) : one Ω =ᵐ[𝓛 Ω] fun _ => 1 := by
  have := conv_finite hΩ.2.1
  exact mk_ae (memLp_const 1)

private theorem eql_Sf (hΩ : Dm Ω) (hp : Asm p) (s f w : HH Ω) : ⟪Sf p Ω s f, w⟫ =
    p.P * ⟪s, eql_g p Ω f w⟫ - p.A * ⟪one Ω, eql_g p Ω f w⟫ := by
  have h : Sf p Ω s f = p.P • eql_g p Ω f s - p.A • eql_g p Ω f (one Ω) := by
    rw [← mk_coe (p.P • eql_g p Ω f s - p.A • eql_g p Ω f (one Ω))]
    refine mk_congr ?_
    filter_upwards [eql_g_ae hp f s, eql_g_ae hp f (one Ω), eql_one hΩ,
      Lp.coeFn_sub (p.P • eql_g p Ω f s) (p.A • eql_g p Ω f (one Ω)),
      Lp.coeFn_smul p.P (eql_g p Ω f s), Lp.coeFn_smul p.A (eql_g p Ω f (one Ω))]
      with x h1 h2 h3 h4 h5 h6
    rw [h4, Pi.sub_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, h3, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [h, inner_sub_left, real_inner_smul_left, real_inner_smul_left, eql_g_sym hp, eql_g_sym hp]

private theorem eql_Ss (hΩ : Dm Ω) (hp : Asm p) (s f w : HH Ω) : ⟪Ss p Ω s f, w⟫ =
    -p.C * ⟪s, eql_g p Ω f w⟫ + (p.B * p.sB * ⟪one Ω, w⟫ - p.B * ⟪s, w⟫) := by
  have h : Ss p Ω s f = -p.C • eql_g p Ω f s + ((p.B * p.sB) • one Ω - p.B • s) := by
    rw [← mk_coe (-p.C • eql_g p Ω f s + ((p.B * p.sB) • one Ω - p.B • s))]
    refine mk_congr ?_
    filter_upwards [eql_g_ae hp f s, eql_one hΩ,
      Lp.coeFn_add (-p.C • eql_g p Ω f s) ((p.B * p.sB) • one Ω - p.B • s),
      Lp.coeFn_sub ((p.B * p.sB) • one Ω) (p.B • s), Lp.coeFn_smul (-p.C) (eql_g p Ω f s),
      Lp.coeFn_smul (p.B * p.sB) (one Ω), Lp.coeFn_smul p.B s] with x h1 h2 h3 h4 h5 h6 h7
    rw [h3, Pi.add_apply, h4, Pi.sub_apply, h5, h6, h7, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, h1, h2]
    simp only [smul_eq_mul]
    ring
  rw [h, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, eql_g_sym hp]

private theorem eql_bd (hΩ : Dm Ω) {K : ℝ} {s : HH Ω}
    (h : ∀ᵐ x ∂𝓛 Ω, 0 ≤ s x ∧ s x ≤ K) : ‖s‖ ≤ |K| * ‖one Ω‖ := by
  have h1 := (mk_mono (f := s) (g := one Ω) (c := K) (Lp.aestronglyMeasurable s) (by
    filter_upwards [h, eql_one hΩ] with x hx h1
    rw [h1, abs_of_nonneg hx.1]
    simpa using hx.2)).2
  rwa [mk_coe] at h1

/-- Weakly convergent times strongly convergent. -/
private theorem eql_ws {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : ℝ}
    {y w : ℕ → H} {y0 w0 : H} (hb : ∀ n, ‖y n‖ ≤ B)
    (h : ∀ u, Tendsto (fun n => ⟪y n, u⟫) atTop (𝓝 ⟪y0, u⟫)) (hw : Tendsto w atTop (𝓝 w0)) :
    Tendsto (fun n => ⟪y n, w n⟫) atTop (𝓝 ⟪y0, w0⟫) := by
  have h1 : Tendsto (fun n => ⟪y n, w n - w0⟫) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => B * ‖w n - w0‖) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hw).const_mul B)
    exact squeeze_zero_norm (fun n => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))) h2
  have h3 := (h w0).add h1
  rw [add_zero] at h3
  exact h3.congr fun n => by rw [← inner_add_right, add_sub_cancel]

set_option maxHeartbeats 1000000 in
-- the statement has many trajectories
/-- Limits of the time-integrated equations. -/
private theorem eql_t (hΩ : Dm Ω) (hp : Asm p) {T K c : ℝ} (hT : 0 < T)
    {b Bh : ℕ → ℝ → ℝ} {R : ℕ → HH Ω →L[ℝ] HH Ω}
    {η ε : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {φ0 : VV Ω} {Θ0 : ℕ → HH Ω} {σ0 : HH Ω}
    {ρm ρ : ℕ → ℝ → ℝ} {φ φm μ θ l z σ : ℕ → ℝ → VV Ω} {s sm Θ ϑ : ℕ → ℝ → HH Ω}
    (hA : ∀ n, Ap p Ω T K c (η n) (ε n) (b n) (Bh n) (R n) φ0 (Θ0 n) σ0 (ρm n) (ρ n) (φ n) (φm n)
      (μ n) (θ n) (l n) (z n) (σ n) (s n) (sm n) (Θ n) (ϑ n))
    {φ' μ' θ' l' z' σ' : ℝ → VV Ω} {s' : ℝ → HH Ω}
    (hC : Cv Ω T K φ φm μ θ l z σ s φ' μ' θ' l' z' σ' s') :
    (∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪inc Ω (φ' t) - inc Ω φ0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪gr Ω (μ' r), gr Ω v⟫ + ⟪Sf p Ω (s' r) (inc Ω (φ' r)), inc Ω v⟫)) ∧
    ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪s' t - σ0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪gr Ω (σ' r), gr Ω v⟫ + ⟪Ss p Ω (s' r) (inc Ω (φ' r)), inc Ω v⟫) := by
  have _ := hT
  obtain ⟨H, hH0, hH⟩ := hp.hb
  have hsub : Ioo 0 T ⊆ Icc 0 T := Ioo_subset_Icc_self
  have hρ : ∀ t ∈ Icc 0 T, Tendsto (fun n => ρ n t) atTop (𝓝 t) := fun t ht => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => ((hA n).ρ1 t ht).2) hη
  have hsb : ∀ n, ∀ r ∈ Ioo 0 T, ‖s n r‖ ≤ |K| * ‖one Ω‖ := fun n r hr =>
    eql_bd hΩ (((hA n).sb r (hsub hr)).mono fun x hx => hx.1)
  have hgb : ∀ v f : HH Ω, ‖eql_g p Ω f v‖ ≤ |H| * ‖v‖ := fun v f => (eql_g_mono hp hH f v).2
  have hgm : ∀ n (v : HH Ω), AEStronglyMeasurable (fun r => eql_g p Ω (inc Ω (φm n r)) v)
      (tm T) := fun n v => (eql_g_cont hΩ hp v).comp_aestronglyMeasurable
    ((inc Ω).continuous.comp_aestronglyMeasurable (hA n).mφ.2.aestronglyMeasurable)
  have hgc : ∀ (v : HH Ω), ∀ r ∈ Ioo 0 T, Tendsto (fun n => eql_g p Ω (inc Ω (φm n r)) v) atTop
      (𝓝 (eql_g p Ω (inc Ω (φ' r)) v)) := fun v r hr =>
    ((eql_g_cont hΩ hp v).tendsto _).comp (hC.φmc r (hsub hr))
  have hsg : ∀ (v : HH Ω), ∀ r ∈ Ioo 0 T, Tendsto
      (fun n => ⟪s n r, eql_g p Ω (inc Ω (φm n r)) v⟫) atTop
      (𝓝 ⟪s' r, eql_g p Ω (inc Ω (φ' r)) v⟫) := fun v r hr =>
    eql_ws (fun n => hsb n r hr) (hC.sc r (hsub hr)) (hgc v r hr)
  have hsgb : ∀ (v : HH Ω) n, ∀ r ∈ Ioo 0 T, |⟪s n r, eql_g p Ω (inc Ω (φm n r)) v⟫| ≤
      |K| * ‖one Ω‖ * (|H| * ‖v‖) := fun v n r hr => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hsb n r hr) (hgb _ _) (norm_nonneg _) (by positivity))
  constructor <;> intro t ht v
  · set w : HH Ω := inc Ω v with hw
    have hem : ∀ n, AEStronglyMeasurable (fun r => p.P * ⟪sm n r - s n r,
        eql_g p Ω (inc Ω (φm n r)) w⟫) (tm T) := fun n =>
      (((hA n).ms.2.sub (hA n).ms.1).aestronglyMeasurable.inner (hgm n w)).const_mul p.P
    have heb : ∀ n r, ‖p.P * ⟪sm n r - s n r, eql_g p Ω (inc Ω (φm n r)) w⟫‖ ≤
        p.P * (|H| * ‖w‖) * ‖s n r - sm n r‖ := fun n r => by
      rw [norm_mul, Real.norm_of_nonneg hp.hP.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hp.hP.le
      rw [mul_comm, norm_sub_rev]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgb _ _) (norm_nonneg _))
    have he : ∀ n, MemLp (fun r => p.P * ⟪sm n r - s n r, eql_g p Ω (inc Ω (φm n r)) w⟫) 2
        (tm T) := fun n => ((hA n).ms.1.sub (hA n).ms.2).of_le_mul (hem n) (.of_forall (heb n))
    have hel : Tendsto (fun n => ∫ r, ‖p.P * ⟪sm n r - s n r,
        eql_g p Ω (inc Ω (φm n r)) w⟫‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
      have h1 := hη.const_mul ((p.P * (|H| * ‖w‖)) ^ 2)
      rw [mul_zero] at h1
      refine squeeze_zero (fun n => integral_nonneg fun r => sq_nonneg _) (fun n => ?_) h1
      refine (integral_mono (wlb_sqi (he n))
        ((wlb_sqi ((hA n).ms.1.sub (hA n).ms.2)).const_mul ((p.P * (|H| * ‖w‖)) ^ 2))
        fun r => ?_).trans ?_
      · simp only [Pi.sub_apply]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (heb n r) 2
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hA n).sd (sq_nonneg _)
    have key := @eql_core (VV Ω) (KK Ω) _ _ _ _ _ _ T
      (p.P * (|K| * ‖one Ω‖ * (|H| * ‖w‖)) + p.A * (‖one Ω‖ * (|H| * ‖w‖))) K t ht
      (fun n => ρ n t) (fun n => ((hA n).ρ1 t ht).1) (hρ t ht) μ μ' (fun n => (hA n).mμ)
      (fun n => (hA n).μb) hC.mμ hC.wμ (gr Ω) (gr Ω v)
      (fun n r => ⟪Sf p Ω (s n r) (inc Ω (φm n r)), w⟫) _
      (fun r => ⟪Sf p Ω (s' r) (inc Ω (φ' r)), w⟫) ?_ ?_ ?_ he hel
    · refine tendsto_nhds_unique (((hC.φc t ht).sub_const (inc Ω φ0)).inner
        (tendsto_const_nhds (x := w))) (key.congr fun n => ?_)
      rw [(hA n).φe t ht v]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [eql_Sf hΩ hp, inner_sub_left]
      ring
    · intro n
      simp only [eql_Sf hΩ hp]
      exact (((hA n).ms.1.aestronglyMeasurable.inner (hgm n w)).const_mul p.P).sub
        ((aestronglyMeasurable_const.inner (hgm n w)).const_mul p.A)
    · intro n r hr
      rw [eql_Sf hΩ hp]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hp.hP, abs_of_pos hp.hA]
      exact add_le_add (mul_le_mul_of_nonneg_left (hsgb w n r hr) hp.hP.le)
        (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgb _ _) (norm_nonneg _))) hp.hA.le)
    · intro r hr
      simp only [eql_Sf hΩ hp]
      exact ((hsg w r hr).const_mul p.P).sub
        ((tendsto_const_nhds.inner (hgc w r hr)).const_mul p.A)
  · set w : HH Ω := inc Ω v with hw
    have key := @eql_core (VV Ω) (KK Ω) _ _ _ _ _ _ T
      (p.C * (|K| * ‖one Ω‖ * (|H| * ‖w‖)) + (|p.B * p.sB * ⟪one Ω, w⟫| +
        p.B * (|K| * ‖one Ω‖ * ‖w‖))) K t ht
      (fun n => ρ n t) (fun n => ((hA n).ρ1 t ht).1) (hρ t ht) σ σ' (fun n => (hA n).mσ)
      (fun n => (hA n).σb) hC.mσ hC.wσ (gr Ω) (gr Ω v)
      (fun n r => ⟪Ss p Ω (s n r) (inc Ω (φm n r)), w⟫) (fun _ _ => 0)
      (fun r => ⟪Ss p Ω (s' r) (inc Ω (φ' r)), w⟫) ?_ ?_ ?_ (fun _ => MemLp.zero) (by simp)
    · refine tendsto_nhds_unique ?_ (key.congr fun n => ?_) (f := fun n => ⟪s n t - σ0, w⟫)
      · simp only [inner_sub_left]
        exact (hC.sc t ht w).sub_const _
      · rw [(hA n).σe t ht v]
        simp only [add_zero, hw]
    · intro n
      simp only [eql_Ss hΩ hp]
      exact (((hA n).ms.1.aestronglyMeasurable.inner (hgm n w)).const_mul (-p.C)).add
        (aestronglyMeasurable_const.sub
          (((hA n).ms.1.aestronglyMeasurable.inner aestronglyMeasurable_const).const_mul p.B))
    · intro n r hr
      rw [eql_Ss hΩ hp]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add le_rfl ?_)))
      · rw [abs_mul, abs_neg, abs_of_pos hp.hC]
        exact mul_le_mul_of_nonneg_left (hsgb w n r hr) hp.hC.le
      · rw [abs_mul, abs_of_pos hp.hB]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hsb n r hr) (norm_nonneg _))) hp.hB.le
    · intro r hr
      simp only [eql_Ss hΩ hp]
      exact ((hsg w r hr).const_mul (-p.C)).add
        (tendsto_const_nhds.sub ((hC.sc r (hsub hr) w).const_mul p.B))

private theorem eql_sepV (Ω : Set (Sp 3)) : TopologicalSpace.SeparableSpace (VV Ω) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : SecondCountableTopology (HH Ω) := Lp.SecondCountableTopology
  have h2 : SecondCountableTopology (KK Ω) := PiLp.secondCountableTopology 2 _
  have h3 : SecondCountableTopology (WithLp 2 (HH Ω × KK Ω)) :=
    WithLp.secondCountableTopology 2 _ _
  have h4 : SecondCountableTopology (VV Ω) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact inferInstance

/-- Convergence along a subsequence of functions, from convergence along the sequence. -/
private theorem eql_sub {b : ℕ → ℝ → ℝ} {b0 : ℝ → ℝ}
    (h : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => b n (x n)) atTop (𝓝 (b0 y))) {k : ℕ → ℕ} (hk : StrictMono k)
    (x : ℕ → ℝ) (y : ℝ) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => b (k n) (x n)) atTop (𝓝 (b0 y)) := by
  have h1 : Tendsto (Function.extend k x fun _ => y) atTop (𝓝 y) := by
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually_mem hU)
    refine eventually_atTop.2 ⟨k N, fun m hm => ?_⟩
    by_cases h2 : ∃ n, k n = m
    · obtain ⟨n, rfl⟩ := h2
      rw [hk.injective.extend_apply]
      exact hN n (hk.le_iff_le.1 hm)
    · rw [Function.extend_apply' _ _ _ h2]
      exact mem_of_mem_nhds hU
  refine ((h _ y h1).comp hk.tendsto_atTop).congr fun n => ?_
  simp only [Function.comp_apply, hk.injective.extend_apply]

private theorem eql_wl_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : ℝ}
    {y : ℕ → ℝ → V} {z : ℝ → V} (h : WL T y z) {k : ℕ → ℕ} (hk : StrictMono k) :
    WL T (fun n => y (k n)) z := fun w hw => (h w hw).comp hk.tendsto_atTop

/-- The limit equation tested with a fixed function. -/
private theorem eql_lin {V H X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (i : V →L[ℝ] H) (G : V →L[ℝ] X) {T K lam : ℝ} {φ φm μ θ : ℕ → ℝ → V} {y ϑ : ℕ → ℝ → H}
    {φ' μ' θ' : ℝ → V} {y' : ℝ → H} {R : ℕ → H →L[ℝ] H} {η : ℕ → ℝ}
    (m1 : ∀ n, MemLp (φ n) 2 (tm T)) (m2 : ∀ n, MemLp (φm n) 2 (tm T))
    (m3 : ∀ n, MemLp (μ n) 2 (tm T)) (m4 : ∀ n, MemLp (θ n) 2 (tm T))
    (m5 : ∀ n, MemLp (y n) 2 (tm T)) (n1 : MemLp φ' 2 (tm T)) (n3 : MemLp μ' 2 (tm T))
    (n4 : MemLp θ' 2 (tm T)) (n5 : MemLp y' 2 (tm T)) (w1 : WL T φ φ') (w2 : WL T φm φ')
    (w3 : WL T μ μ') (w4 : WL T θ θ') (w5 : WL T y y') (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ n, 0 ≤ η n) (hθ : ∀ n, ∫ t, ‖θ n t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (hi : ∀ v, ‖i v‖ ≤ ‖v‖) (hR : ∀ n u, ‖R n u‖ ≤ ‖u‖) (hs : ∀ n u v, ⟪R n u, v⟫ = ⟪u, R n v⟫)
    (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    (hϑ : ∀ n, ∀ t ∈ Ioo 0 T, ‖ϑ n t - i (θ n t)‖ ≤ η n * ‖i (θ n t)‖) (v : V)
    (he : ∀ n, ∀ t ∈ Ioo 0 T, ⟪i (μ n t), i v⟫ = ⟪G (φ n t), G v⟫ +
      ⟪y n t - lam • i (φm n t) - R n (ϑ n t), i v⟫) :
    ∀ᵐ t ∂tm T, ⟪i (μ' t), i v⟫ = ⟪G (φ' t), G v⟫ +
      ⟪y' t - lam • i (φ' t) - i (θ' t), i v⟫ := by
  set L : V →L[ℝ] ℝ := (innerSL ℝ (i v)).comp i with hL
  set N : V →L[ℝ] ℝ := -(innerSL ℝ (G v)).comp G with hN
  set J : H →L[ℝ] ℝ := -innerSL ℝ (i v) with hJ
  have hLa : ∀ x, L x = ⟪i x, i v⟫ := fun x => real_inner_comm _ _
  have hNa : ∀ x, N x = -⟪G x, G v⟫ := fun x => congrArg Neg.neg (real_inner_comm _ _)
  have hJa : ∀ x, J x = -⟪x, i v⟫ := fun x => congrArg Neg.neg (real_inner_comm _ _)
  have c3 := fun n => L.comp_memLp' (m3 n)
  have c1 := fun n => N.comp_memLp' (m1 n)
  have c5 := fun n => J.comp_memLp' (m5 n)
  have c2 := fun n => (lam • L).comp_memLp' (m2 n)
  have c4 := fun n => L.comp_memLp' (m4 n)
  have d3 := L.comp_memLp' n3
  have d1 := N.comp_memLp' n1
  have d5 := J.comp_memLp' n5
  have d2 := (lam • L).comp_memLp' n1
  have d4 := L.comp_memLp' n4
  have s1 := eql_wl_add c3 c1 d3 d1 (wl_clm w3 L) (wl_clm w1 N)
  have s2 := eql_wl_add (fun n => (c3 n).add (c1 n)) c5 (d3.add d1) d5 s1 (wl_clm w5 J)
  have s3 := eql_wl_add (fun n => ((c3 n).add (c1 n)).add (c5 n)) c2 ((d3.add d1).add d5) d2 s2
    (wl_clm w2 (lam • L))
  have s4 := eql_wl_add (fun n => (((c3 n).add (c1 n)).add (c5 n)).add (c2 n)) c4
    (((d3.add d1).add d5).add d2) d4 s3 (wl_clm w4 L)
  have e4 := fun n => ((((c3 n).add (c1 n)).add (c5 n)).add (c2 n)).add (c4 n)
  have f4 := (((d3.add d1).add d5).add d2).add d4
  set C : ℕ → ℝ := fun n => ‖i v - R n (i v)‖ + η n * ‖i v‖ with hCd
  have hC : Tendsto (fun n => C n ^ 2 * K ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖i v - R n (i v)‖) atTop (𝓝 0) := by
      simpa using ((hRl (i v)).const_sub (i v)).norm
    simpa using ((h1.add (hη.mul_const ‖i v‖)).pow 2).mul_const (K ^ 2)
  have hb : ∀ n, ∀ᵐ t ∂tm T, ‖L (μ n t) + N (φ n t) + J (y n t) + (lam • L) (φm n t) +
      L (θ n t)‖ ≤ C n * ‖θ n t‖ := fun n => by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : L (μ n t) + N (φ n t) + J (y n t) + (lam • L) (φm n t) + L (θ n t) =
        ⟪i (θ n t), i v - R n (i v)⟫ - ⟪ϑ n t - i (θ n t), R n (i v)⟫ := by
      rw [smul_apply, hLa, hLa, hLa, hNa, hJa, he n t ht, inner_sub_left,
        inner_sub_left, inner_sub_left, inner_sub_right, hs, real_inner_smul_left, smul_eq_mul]
      ring
    rw [h1, hCd, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hi _) (norm_nonneg _))
    · calc ‖⟪ϑ n t - i (θ n t), R n (i v)⟫‖ ≤ ‖ϑ n t - i (θ n t)‖ * ‖R n (i v)‖ :=
            norm_inner_le_norm _ _
        _ ≤ (η n * ‖θ n t‖) * ‖i v‖ := mul_le_mul ((hϑ n t ht).trans
            (mul_le_mul_of_nonneg_left (hi _) (hη0 n))) (hR n _) (norm_nonneg _)
            (mul_nonneg (hη0 n) (norm_nonneg _))
        _ = η n * ‖i v‖ * ‖θ n t‖ := by ring
  have h0 := strong_wl (w0 := fun _ : ℝ => (0 : ℝ)) e4 MemLp.zero (by
    refine squeeze_zero (fun n => integral_nonneg fun r => sq_nonneg _) (fun n => ?_) hC
    calc _ ≤ ∫ t, C n ^ 2 * ‖θ n t‖ ^ 2 ∂tm T := by
          refine integral_mono_ae (wlb_sqi ((e4 n).sub MemLp.zero))
            ((wlb_sqi (m4 n)).const_mul _) ?_
          filter_upwards [hb n] with t ht
          simp only [sub_zero]
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ ≤ C n ^ 2 * K ^ 2 := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hθ n) (sq_nonneg _))
  filter_upwards [wl_unique f4 MemLp.zero s4 h0] with t ht
  simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at ht
  rw [smul_apply, hLa, hLa, hLa, hNa, hJa, smul_eq_mul] at ht
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  linarith

private theorem eql_lin' {T K lam : ℝ} {φ φm μ θ : ℕ → ℝ → VV Ω} {y ϑ : ℕ → ℝ → HH Ω}
    {φ' μ' θ' : ℝ → VV Ω} {y' : ℝ → HH Ω} {R : ℕ → HH Ω →L[ℝ] HH Ω} {η : ℕ → ℝ}
    (m1 : ∀ n, MemLp (φ n) 2 (tm T)) (m2 : ∀ n, MemLp (φm n) 2 (tm T))
    (m3 : ∀ n, MemLp (μ n) 2 (tm T)) (m4 : ∀ n, MemLp (θ n) 2 (tm T))
    (m5 : ∀ n, MemLp (y n) 2 (tm T)) (n1 : MemLp φ' 2 (tm T)) (n3 : MemLp μ' 2 (tm T))
    (n4 : MemLp θ' 2 (tm T)) (n5 : MemLp y' 2 (tm T)) (w1 : WL T φ φ') (w2 : WL T φm φ')
    (w3 : WL T μ μ') (w4 : WL T θ θ') (w5 : WL T y y') (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ n, 0 ≤ η n) (hθ : ∀ n, ∫ t, ‖θ n t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (hR : ∀ n u, ‖R n u‖ ≤ ‖u‖) (hs : ∀ n u v, ⟪R n u, v⟫ = ⟪u, R n v⟫)
    (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    (hϑ : ∀ n, ∀ t ∈ Ioo 0 T, ‖ϑ n t - inc Ω (θ n t)‖ ≤ η n * ‖inc Ω (θ n t)‖) (v : VV Ω)
    (he : ∀ n, ∀ t ∈ Ioo 0 T, ⟪inc Ω (μ n t), inc Ω v⟫ = ⟪gr Ω (φ n t), gr Ω v⟫ +
      ⟪y n t - lam • inc Ω (φm n t) - R n (ϑ n t), inc Ω v⟫) :
    ∀ᵐ t ∂tm T, ⟪inc Ω (μ' t), inc Ω v⟫ = ⟪gr Ω (φ' t), gr Ω v⟫ +
      ⟪y' t - lam • inc Ω (φ' t) - inc Ω (θ' t), inc Ω v⟫ := by
  have k0 := @eql_lin (VV Ω) (HH Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω) T K lam φ φm μ θ y ϑ
    φ' μ' θ' y' R η
  have k1 := k0 m1 m2 m3 m4 m5 n1 n3 n4 n5
  have k2 := k1 w1 w2 w3 w4 w5
  have k3 := k2 hη hη0 hθ cal_inc_le
  have k4 := k3 hR
  have k5 := k4 hs
  have k6 := k5 hRl
  have k7 := k6 hϑ v
  have k8 := k7 he
  with_reducible_and_instances exact k8

private theorem eql_wv (hΩ : Dm Ω) {T K : ℝ} {f : ℕ → ℝ → VV Ω} {φ' : ℝ → VV Ω}
    (hf : ∀ n, MemLp (f n) 2 (tm T)) (hfb : ∀ n, ∀ t ∈ Icc 0 T, ‖f n t‖ ≤ K)
    (hfc : ∀ t ∈ Icc 0 T, Tendsto (fun n => inc Ω (f n t)) atTop (𝓝 (inc Ω (φ' t)))) :
    WL T f φ' := by
  have h1 := @wk_up (HH Ω) (VV Ω) _ _ _ _ _ _ (inc Ω) (inc_inj hΩ.1) K
  have h2 := @eql_wl_pt (VV Ω) _ _ T K f φ' hf fun n t ht => hfb n t (Ioo_subset_Icc_self ht)
  refine h2 fun t ht u => ?_
  have h3 := @h1 (fun n => f n t) (φ' t) (fun n => hfb n t (Ioo_subset_Icc_self ht))
    (hfc t (Ioo_subset_Icc_self ht)) u
  with_reducible_and_instances exact h3

set_option maxHeartbeats 1000000 in
-- the statement has many trajectories
/-- Limit of the equation for the chemical potential. -/
private theorem eql_m (hΩ : Dm Ω) (hp : Asm p) {T K c : ℝ} (hT : 0 < T)
    {b Bh : ℕ → ℝ → ℝ} (hb : ∀ n, Rg p c (b n) (Bh n))
    (hbl : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => b n (x n)) atTop (𝓝 (p.b y))) {R : ℕ → HH Ω →L[ℝ] HH Ω}
    {Rv : ℕ → VV Ω →L[ℝ] VV Ω} {M : ℕ → ℝ} (hR : ∀ n, Sm Ω (R n) (Rv n) (M n))
    (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    {η ε : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {φ0 : VV Ω} {Θ0 : ℕ → HH Ω} {σ0 : HH Ω}
    {ρm ρ : ℕ → ℝ → ℝ} {φ φm μ θ l z σ : ℕ → ℝ → VV Ω} {s sm Θ ϑ : ℕ → ℝ → HH Ω}
    (hA : ∀ n, Ap p Ω T K c (η n) (ε n) (b n) (Bh n) (R n) φ0 (Θ0 n) σ0 (ρm n) (ρ n) (φ n) (φm n)
      (μ n) (θ n) (l n) (z n) (σ n) (s n) (sm n) (Θ n) (ϑ n))
    {φ' μ' θ' l' z' σ' : ℝ → VV Ω} {s' : ℝ → HH Ω}
    (hC : Cv Ω T K φ φm μ θ l z σ s φ' μ' θ' l' z' σ' s') :
    (MemLp (fun t => mk Ω fun x => p.b (inc Ω (φ' t) x)) 2 (tm T) ∧
      ∀ᵐ t ∂tm T, MemLp (fun x => p.b (inc Ω (φ' t) x)) 2 (𝓛 Ω)) ∧
    ∀ᵐ t ∂tm T, ∀ v : VV Ω, ⟪inc Ω (μ' t), inc Ω v⟫ = ⟪gr Ω (φ' t), gr Ω v⟫ +
      ⟪(mk Ω fun x => p.b (inc Ω (φ' t) x)) - p.lam • inc Ω (φ' t) - inc Ω (θ' t), inc Ω v⟫ := by
  have hsub : Ioo 0 T ⊆ Icc 0 T := Ioo_subset_Icc_self
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨k, hk, y0, hy0, -, hw⟩ := wl_exists (fun n => (hA n).bb.1) (fun n => (hA n).bb.2)
  -- the limit of the nonlinearity
  have hid : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, y0 t x = p.b (inc Ω (φ' t) x) := by
    refine idn hΩ (g := fun n => b (k n)) (fun n => (hb (k n)).c1.continuous) (b_cont hp)
      (eql_sub hbl hk) (u := fun n t => inc Ω (φ (k n) t)) (u0 := fun t => inc Ω (φ' t))
      (fun n => (inc Ω).comp_memLp' (hA (k n)).mφ.1) ((inc Ω).comp_memLp' hC.mφ) ?_
      (fun n => (hA (k n)).bb.1) hy0 (fun n => (hA (k n)).bb.2) hw (fun n => ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hC.φc t (hsub ht)).comp hk.tendsto_atTop
    · refine .of_forall fun t => mk_ae ?_
      obtain ⟨Lb, hLb⟩ := (hb (k n)).lip
      refine (mk_mono (c := Lb) (g := inc Ω (φ (k n) t))
        ((hb (k n)).c1.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (.of_forall fun x => ?_)).1
      simpa [(hb (k n)).z] using hLb.dist_le_mul (inc Ω (φ (k n) t) x) 0
  have hmk : ∀ᵐ t ∂tm T, y0 t = mk Ω fun x => p.b (inc Ω (φ' t) x) := by
    filter_upwards [hid] with t ht
    rw [← mk_congr ht, mk_coe]
  refine ⟨⟨hy0.ae_eq hmk, ?_⟩, ?_⟩
  · filter_upwards [hid] with t ht
    exact (Lp.memLp (y0 t)).ae_eq ht
  -- the equation
  have w1 := eql_wv hΩ (fun n => (hA n).mφ.1) (fun n t ht => ((hA n).φb t ht).1) hC.φc
  have w2 := eql_wv hΩ (fun n => (hA n).mφ.2) (fun n t ht => ((hA n).φb t ht).2.1) hC.φmc
  have v1 := eql_wl_sub w1 hk
  have v2 := eql_wl_sub w2 hk
  have v3 := eql_wl_sub hC.wμ hk
  have v4 := eql_wl_sub hC.wθ hk
  have key : ∀ v : VV Ω, ∀ᵐ t ∂tm T, ⟪inc Ω (μ' t), inc Ω v⟫ = ⟪gr Ω (φ' t), gr Ω v⟫ +
      ⟪y0 t - p.lam • inc Ω (φ' t) - inc Ω (θ' t), inc Ω v⟫ := fun v =>
    have k0 := @eql_lin' Ω T K p.lam (fun n => φ (k n)) (fun n => φm (k n)) (fun n => μ (k n))
      (fun n => θ (k n)) (fun n t => mk Ω fun x => b (k n) (inc Ω (φ (k n) t) x))
      (fun n => ϑ (k n)) φ' μ' θ' y0 (fun n => R (k n)) (fun n => η (k n))
      (fun n => (hA (k n)).mφ.1) (fun n => (hA (k n)).mφ.2) (fun n => (hA (k n)).mμ)
      (fun n => (hA (k n)).mθ) (fun n => (hA (k n)).bb.1) hC.mφ hC.mμ hC.mθ hy0
    have k1 := k0 v1 v2 v3 v4 hw (hη.comp hk.tendsto_atTop)
    have k2 := k1 (fun n => (norm_nonneg _).trans ((hA (k n)).φb 0 h0).2.2)
      (fun n => (hA (k n)).θb)
    have k3 := k2 (fun n => (hR (k n)).nrm) (fun n => (hR (k n)).sym)
    have k4 := k3 (fun u => (hRl u).comp hk.tendsto_atTop) (fun n => (hA (k n)).ϑθ) v
    k4 (fun n t ht => (hA (k n)).μe t ht v)
  have hsep := eql_sepV Ω
  have key' := ae_all_iff.2 fun j => key (TopologicalSpace.denseSeq (VV Ω) j)
  filter_upwards [key', hmk] with t ht h1 v
  rw [← h1]
  refine congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq (VV Ω))
    (f := fun v => ⟪inc Ω (μ' t), inc Ω v⟫) (g := fun v => ⟪gr Ω (φ' t), gr Ω v⟫ +
      ⟪y0 t - p.lam • inc Ω (φ' t) - inc Ω (θ' t), inc Ω v⟫) ?_ ?_ ?_) v
  · exact continuous_const.inner (inc Ω).continuous
  · exact (continuous_const.inner (gr Ω).continuous).add
      (continuous_const.inner (inc Ω).continuous)
  · rintro _ ⟨j, rfl⟩
    exact ht j

end

/-! ### Functions on the space-time cylinder -/

section

variable {Ω : Set (Sp 3)} {T : ℝ} {z : ℝ → VV Ω}

private theorem cyl_exp {q : ℝ} (hq : 0 < q) :
    (2 : ℝ≥0∞) / ofReal (2 / q) = ofReal q ∧
    (6 : ℝ≥0∞) * ofReal (q / 2) = ofReal (3 * q) := by
  constructor
  · rw [show (2 : ℝ≥0∞) = ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  · rw [show (6 : ℝ≥0∞) = ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

private theorem cyl_slice {q C : ℝ} (hq : 0 < q) {v : VV Ω} {u : Sp 3 → ℝ}
    (hu : ∀ᵐ x ∂𝓛 Ω, 0 < u x ∧ inc Ω v x = u x ^ (q / 2)) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable u (𝓛 Ω))
    (h6 : eLpNorm (inc Ω v) 6 (𝓛 Ω) ≤ ofReal (C * ‖v‖)) :
    eLpNorm u (ofReal (3 * q)) (𝓛 Ω) ≤
      ofReal (C ^ (2 / q) * ‖v‖ ^ (2 / q)) := by
  have hq2 : 0 < q / 2 := by positivity
  have e : eLpNorm (inc Ω v) 6 (𝓛 Ω) =
      eLpNorm u (ofReal (3 * q)) (𝓛 Ω) ^ (q / 2) := by
    rw [← (cyl_exp hq).2, ← eLpNorm_norm_rpow u hm hq2]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx.2, Real.norm_of_nonneg hx.1.le]
  rw [e] at h6
  have h := ENNReal.rpow_le_rpow h6 (show 0 ≤ 2 / q by positivity)
  rw [← ENNReal.rpow_mul, show q / 2 * (2 / q) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC (norm_nonneg _)] at h
  exact h

/-- Regularity of the temperature from `z = θ ^ (q / 2)`. -/
private theorem reg_z (hΩ : Dm Ω) {q : ℝ} (hq : 2 ≤ q) (hz : MemLp z 2 (tm T)) {u : ℝ → Sp 3 → ℝ}
    (hu : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, 0 < u t x ∧ inc Ω (z t) x = u t x ^ (q / 2))
    (hm : AEStronglyMeasurable (Function.uncurry u) ((tm T).prod (𝓛 Ω))) :
    (∀ᵐ t ∂tm T, MemLp (u t) (ofReal (3 * q)) (𝓛 Ω)) ∧
    MemLp (fun t => (eLpNorm (u t) (ofReal (3 * q)) (𝓛 Ω)).toReal)
      (ofReal q) (tm T) := by
  obtain ⟨C, hC, h6⟩ := sob6 (Or.inr rfl) hΩ
  have hq0 : 0 < q := by linarith
  have hs : ∀ᵐ t ∂tm T, AEStronglyMeasurable (u t) (𝓛 Ω) := hm.prodMk_left
  have hb : ∀ᵐ t ∂tm T, eLpNorm (u t) (ofReal (3 * q)) (𝓛 Ω) ≤
      ofReal (C ^ (2 / q) * ‖z t‖ ^ (2 / q)) := by
    filter_upwards [hu, hs] with t h1 h2
    exact cyl_slice hq0 h1 hC h2 (h6 (z t)).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hb] with t h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  · have h1 := (hz.norm_rpow_div (ofReal (2 / q))).const_mul (C ^ (2 / q))
    rw [(cyl_exp hq0).1, ENNReal.toReal_ofReal (by positivity)] at h1
    refine h1.of_le ?_ ?_
    · have h2 : AEMeasurable (fun t => (∫⁻ x in Ω, ‖u t x‖ₑ ^ (3 * q)) ^ (1 / (3 * q))) (tm T) :=
        (AEMeasurable.lintegral_prod_right' (f := fun w => ‖Function.uncurry u w‖ₑ ^ (3 * q))
          (hm.eNorm.pow_const _)).pow_const _
      refine h2.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hs] with t ht
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top ht,
        ENNReal.toReal_ofReal (by positivity)]
    · filter_upwards [hb] with t ht
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht

/-- Jointly measurable representative of a trajectory. -/
private theorem cyl_rep (hΩ : Dm Ω) {y : ℝ → HH Ω} (hy : AEStronglyMeasurable y (tm T)) :
    ∃ f : ℝ × Sp 3 → ℝ, AEStronglyMeasurable f ((tm T).prod (𝓛 Ω)) ∧
      ∀ t, (fun x => f (t, x)) =ᵐ[𝓛 Ω] y t := by
  obtain ⟨f, hf, h⟩ := lift_c hΩ.2.1 hΩ.1.measurableSet hy
  rw [msc_prod] at hf
  exact ⟨Function.uncurry f, hf, h⟩

private theorem cyl_ψ (hΩ : Dm Ω) {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) :
    MemLp ψ 2 ((tm T).prod (𝓛 Ω)) := by
  have := conv_finite hΩ.2.1
  have hc : IsCompact (Icc 0 T ×ˢ closure Ω) := isCompact_Icc.prod hΩ.2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  refine MemLp.of_bound hψ.aestronglyMeasurable C ?_
  rw [← msc_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.1.measurableSet)] with w hw
  exact hC w ⟨Ioo_subset_Icc_self hw.1, subset_closure hw.2⟩

/-- Integrals over the cylinder of products with continuous functions. -/
private theorem cyl_int (hΩ : Dm Ω) {y : ℝ → HH Ω} (hy : MemLp y 2 (tm T)) {f : ℝ × Sp 3 → ℝ}
    (hf : AEStronglyMeasurable f ((tm T).prod (𝓛 Ω)))
    (hfy : ∀ᵐ t ∂tm T, (fun x => f (t, x)) =ᵐ[𝓛 Ω] y t) {ψ : ℝ × Sp 3 → ℝ}
    (hψ : Continuous ψ) : Integrable (fun z => f z * ψ z) ((tm T).prod (𝓛 Ω)) ∧
      ∫ z, f z * ψ z ∂(tm T).prod (𝓛 Ω) =
        ∫ t, (∫ x in Ω, y t x * ψ (t, x)) ∂tm T := by
  have := conv_finite hΩ.2.1
  have h2 : MemLp f 2 ((tm T).prod (𝓛 Ω)) := by
    have e : ∫⁻ w, ‖f w‖ₑ ^ 2 ∂(tm T).prod (𝓛 Ω) = eLpNorm y 2 (tm T) ^ 2 := by
      rw [conv_sq hy.aestronglyMeasurable, lintegral_prod _ (hf.eNorm.pow_const _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hfy] with t ht
      rw [Lp.eNorm_def, conv_sq (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [← hx]
    have e2 : eLpNorm f 2 ((tm T).prod (𝓛 Ω)) ^ 2 < ⊤ := by
      rw [conv_sq hf, e]
      exact ENNReal.pow_lt_top hy
    exact (ENNReal.pow_lt_top_iff.1 e2).resolve_right two_ne_zero
  have hi : Integrable (fun z => f z * ψ z) ((tm T).prod (𝓛 Ω)) :=
    h2.integrable_mul (cyl_ψ hΩ hψ)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hfy] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [← hx]

/-- Space-time integrability from slices. -/
private theorem cyl_one {f : ℝ × Sp 3 → ℝ}
    (hf : AEStronglyMeasurable f ((tm T).prod (𝓛 Ω)))
    (h0 : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, 0 ≤ f (t, x))
    (h1 : ∀ᵐ t ∂tm T, Integrable (fun x => f (t, x)) (𝓛 Ω))
    (h2 : Integrable (fun t => ∫ x in Ω, f (t, x)) (tm T)) :
    Integrable f ((tm T).prod (𝓛 Ω)) := by
  refine (integrable_prod_iff hf).2 ⟨h1, h2.congr ?_⟩
  filter_upwards [h0] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [Real.norm_of_nonneg hx]

end

/-! ### Lower semicontinuity of the entropy production -/

section

variable {Ω : Set (Sp 3)}

/-- Weak convergence tested with bounded, almost everywhere convergent functions. -/
private theorem enl_wk {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {K C : ℝ} {u r ψ : ℕ → X → ℝ} {u0 ψ0 : X → ℝ} (hu : ∀ n, MemLp (u n) 2 P)
    (hb : ∀ n, ∫ x, u n x ^ 2 ∂P ≤ K ^ 2) (hr : ∀ n, Integrable (r n) P)
    (hr0 : Tendsto (fun n => ∫ x, |r n x| ∂P) atTop (𝓝 0))
    (hψ : ∀ n, Measurable (ψ n)) (hψ0 : Measurable ψ0) (hC : ∀ n, ∀ᵐ x ∂P, |ψ n x| ≤ C)
    (hC0 : ∀ᵐ x ∂P, |ψ0 x| ≤ C)
    (hl : ∀ᵐ x ∂P, Tendsto (fun n => ψ n x) atTop (𝓝 (ψ0 x)))
    (hw : Tendsto (fun n => ∫ x, u n x * ψ0 x ∂P) atTop (𝓝 (∫ x, u0 x * ψ0 x ∂P))) :
    (∀ n, Integrable (fun x => (u n x + r n x) * ψ n x) P) ∧
      Tendsto (fun n => ∫ x, (u n x + r n x) * ψ n x ∂P) atTop (𝓝 (∫ x, u0 x * ψ0 x ∂P)) := by
  have m1 : ∀ n, MemLp (ψ n) 2 P := fun n =>
    MemLp.of_bound (hψ n).aestronglyMeasurable C (hC n)
  have m0 : MemLp ψ0 2 P := MemLp.of_bound hψ0.aestronglyMeasurable C hC0
  have m2 : ∀ n, MemLp (fun x => ψ n x - ψ0 x) 2 P := fun n => (m1 n).sub m0
  have i1 : ∀ n, Integrable (fun x => u n x * ψ0 x) P := fun n => (hu n).integrable_mul m0
  have i2 : ∀ n, Integrable (fun x => u n x * (ψ n x - ψ0 x)) P := fun n =>
    (hu n).integrable_mul (m2 n)
  have i3 : ∀ n, Integrable (fun x => r n x * ψ n x) P := fun n =>
    (hr n).mul_bdd (c := C) (hψ n).aestronglyMeasurable (hC n)
  have e1 : ∀ n x, (u n x + r n x) * ψ n x =
      u n x * ψ0 x + u n x * (ψ n x - ψ0 x) + r n x * ψ n x := fun n x => by ring
  have t1 : Tendsto (fun n => ∫ x, (ψ n x - ψ0 x) ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
      (F := fun n x => (ψ n x - ψ0 x) ^ 2) (fun _ => (2 * C) ^ 2)
      (fun n => (((hψ n).sub hψ0).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => by
        filter_upwards [hC n, hC0] with x h1 h2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h3 := abs_sub (ψ n x) (ψ0 x)
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)
      (by
        filter_upwards [hl] with x h1
        have h2 := ((h1.sub_const (ψ0 x)).pow 2)
        simpa using h2)
    simpa using h1
  have t2 : Tendsto (fun n => ∫ x, u n x * (ψ n x - ψ0 x) ∂P) atTop (𝓝 0) := by
    have h1 := wlb_small (W := ℝ) (M := K) hu m2 (by simpa using hb) (by simpa using t1)
    refine h1.congr fun n => integral_congr_ae (.of_forall fun x => ?_)
    simp [mul_comm]
  have t3 : Tendsto (fun n => ∫ x, r n x * ψ n x ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (∫ x, |r n x| ∂P) * C) atTop (𝓝 0) := by
      simpa using hr0.mul_const C
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hr n).abs.mul_const C) ?_
    filter_upwards [hC n] with x h2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  simp only [e1]
  refine ⟨fun n => ((i1 n).add (i2 n)).add (i3 n), ?_⟩
  have h2 := (hw.add t2).add t3
  simp only [add_zero] at h2
  refine h2.congr fun n => ?_
  rw [integral_add (f := fun x => u n x * ψ0 x + u n x * (ψ n x - ψ0 x))
    ((i1 n).add (i2 n)) (i3 n), integral_add (i1 n) (i2 n)]

private theorem enl_s1 {ε S g : ℝ} (hε : 0 ≤ ε) (hg : g ^ 2 ≤ S) :
    |g / √(1 + ε * S) - g| ≤ √ε * S := by
  have hS : 0 ≤ S := (sq_nonneg g).trans hg
  have h1 : |g| ≤ √S := Real.abs_le_sqrt hg
  have h2 : 1 ≤ √(1 + ε * S) := Real.one_le_sqrt.2 (by nlinarith [mul_nonneg hε hS])
  have h3 : √(1 + ε * S) ≤ 1 + √ε * √S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hε, Real.sq_sqrt hS, mul_nonneg (Real.sqrt_nonneg ε)
      (Real.sqrt_nonneg S)]
  have h0 : 0 < √(1 + ε * S) := by linarith
  have h4 : g / √(1 + ε * S) - g = -(g * ((√(1 + ε * S) - 1) / √(1 + ε * S))) := by
    field_simp
    ring
  have h5 : (√(1 + ε * S) - 1) / √(1 + ε * S) ≤ √ε * √S :=
    (div_le_self (by linarith) h2).trans (by linarith)
  rw [h4, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith) h0.le)]
  calc |g| * ((√(1 + ε * S) - 1) / √(1 + ε * S)) ≤ √S * (√ε * √S) :=
        mul_le_mul h1 h5 (div_nonneg (by linarith) h0.le) (Real.sqrt_nonneg _)
    _ = √ε * S := by
        rw [mul_left_comm, Real.mul_self_sqrt hS]

private theorem enl_s2 {ε H A F : ℝ} {g V : Fin 3 → ℝ} (hε : 0 ≤ ε) (hH : 0 < H) (hA : 0 ≤ A)
    (hA' : A ≤ (√H)⁻¹) (hF : 0 ≤ F) :
    2 * ∑ i, (g i + (g i / √(1 + ε * ∑ i, g i ^ 2) - g i)) * (A * V i * F) -
      (∑ i, V i ^ 2) * F ≤ (∑ i, g i ^ 2) / (1 + ε * ∑ i, g i ^ 2) / H * F := by
  have hS : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 0 < 1 + ε * ∑ i, g i ^ 2 := by positivity
  have h2 : A ^ 2 ≤ H⁻¹ := by
    have := pow_le_pow_left₀ hA hA' 2
    rwa [inv_pow, Real.sq_sqrt hH.le] at this
  have h3 : ∑ i, (g i / √(1 + ε * ∑ i, g i ^ 2)) ^ 2 =
      (∑ i, g i ^ 2) / (1 + ε * ∑ i, g i ^ 2) := by
    simp_rw [div_pow, Real.sq_sqrt h1.le, ← Finset.sum_div]
  have h4 : 2 * ∑ i, (g i + (g i / √(1 + ε * ∑ i, g i ^ 2) - g i)) * (A * V i * F) -
      (∑ i, V i ^ 2) * F = (A ^ 2 * ∑ i, (g i / √(1 + ε * ∑ i, g i ^ 2)) ^ 2 -
        ∑ i, (A * (g i / √(1 + ε * ∑ i, g i ^ 2)) - V i) ^ 2) * F := by
    simp only [Fin.sum_univ_three]
    ring
  rw [h4, h3]
  refine mul_le_mul_of_nonneg_right ?_ hF
  have h5 := mul_le_mul_of_nonneg_right h2 (div_nonneg hS h1.le)
  have h6 : 0 ≤ ∑ i, (A * (g i / √(1 + ε * ∑ i, g i ^ 2)) - V i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [div_eq_mul_inv _ H, mul_comm _ H⁻¹]
  linarith

private theorem enl_s3 {m F : ℝ} {w : Fin 3 → ℝ} (hm : 0 < m) (hF : 0 ≤ F) :
    (∀ i, |w i / √(1 + (∑ i, w i ^ 2) / m)| ≤ √m) ∧
    ∑ i, (w i / √(1 + (∑ i, w i ^ 2) / m)) ^ 2 = (∑ i, w i ^ 2) / (1 + (∑ i, w i ^ 2) / m) ∧
    (∑ i, w i ^ 2) / (1 + (∑ i, w i ^ 2) / m) * F ≤
      2 * ∑ i, w i * (w i / √(1 + (∑ i, w i ^ 2) / m) * F) -
        (∑ i, (w i / √(1 + (∑ i, w i ^ 2) / m)) ^ 2) * F := by
  have hS : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 0 < 1 + (∑ i, w i ^ 2) / m := by positivity
  have h3 : ∑ i, (w i / √(1 + (∑ i, w i ^ 2) / m)) ^ 2 =
      (∑ i, w i ^ 2) / (1 + (∑ i, w i ^ 2) / m) := by
    simp_rw [div_pow, Real.sq_sqrt h1.le, ← Finset.sum_div]
  refine ⟨fun i => Real.abs_le_sqrt ?_, h3, ?_⟩
  · have h4 := Finset.single_le_sum (f := fun i => (w i / √(1 + (∑ i, w i ^ 2) / m)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    refine h4.trans (h3.le.trans ?_)
    rw [div_le_iff₀ h1, mul_add, mul_div_cancel₀ _ hm.ne']
    linarith
  · have h5 : 1 ≤ √(1 + (∑ i, w i ^ 2) / m) :=
      Real.one_le_sqrt.2 (by linarith [div_nonneg hS hm.le])
    have h6 : ∑ i, w i * (w i / √(1 + (∑ i, w i ^ 2) / m) * F) =
        (∑ i, w i ^ 2) / √(1 + (∑ i, w i ^ 2) / m) * F := by
      simp only [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h7 : (∑ i, w i ^ 2) / (1 + (∑ i, w i ^ 2) / m) ≤
        (∑ i, w i ^ 2) / √(1 + (∑ i, w i ^ 2) / m) := by
      refine div_le_div_of_nonneg_left hS (by linarith) ?_
      exact Real.sqrt_le_iff.2 ⟨h1.le, by nlinarith [div_nonneg hS hm.le]⟩
    rw [h6, h3]
    linarith [mul_le_mul_of_nonneg_right h7 hF]

/-- Lower semicontinuity with a truncated weight. -/
private theorem enl_tr {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {K C a m : ℝ} {g : ℕ → Fin 3 → X → ℝ} {g0 : Fin 3 → X → ℝ} {L H Fn : ℕ → X → ℝ}
    {L0 F : X → ℝ} {η ε : ℕ → ℝ} (hm : 0 < m) (hg : ∀ n i, Measurable (g n i))
    (hg0 : ∀ i, Measurable (g0 i)) (hH : ∀ n, Measurable (H n)) (hL0 : Measurable L0)
    (hFn : ∀ n, Measurable (Fn n)) (hF : Measurable F)
    (h2 : ∀ n i, MemLp (g n i) 2 P) (h20 : ∀ i, MemLp (g0 i) 2 P)
    (hb : ∀ n i, ∫ x, g n i x ^ 2 ∂P ≤ K ^ 2)
    (hw : ∀ i ψ, Measurable ψ → (∃ C, ∀ᵐ x ∂P, |ψ x| ≤ C) →
      Tendsto (fun n => ∫ x, g n i x * ψ x ∂P) atTop (𝓝 (∫ x, g0 i x * ψ x ∂P)))
    (hLl : ∀ᵐ x ∂P, Tendsto (fun n => L n x) atTop (𝓝 (L0 x)))
    (hη : Tendsto η atTop (𝓝 0)) (hε : ∀ n, 0 < ε n) (hε' : Tendsto ε atTop (𝓝 0))
    (hHL : ∀ n, ∀ᵐ x ∂P, 0 < H n x ∧
      |H n x - Real.exp (L n x)| ≤ η n * (1 + Real.exp (L n x)))
    (hFb : ∀ n, ∀ᵐ x ∂P, 0 ≤ Fn n x ∧ Fn n x ≤ C) (hFb0 : ∀ᵐ x ∂P, 0 ≤ F x ∧ F x ≤ C)
    (hFl : ∀ᵐ x ∂P, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)))
    (hD : ∀ n, Integrable (fun x => (∑ i, g n i x ^ 2) / (1 + ε n * ∑ i, g n i x ^ 2) /
      H n x * Fn n x) P)
    (ha : ∀ n, ∫ x, (∑ i, g n i x ^ 2) / (1 + ε n * ∑ i, g n i x ^ 2) / H n x * Fn n x ∂P ≤ a) :
    Integrable (fun x => (∑ i, (min (√(Real.exp (L0 x)))⁻¹ m * g0 i x) ^ 2) /
      (1 + (∑ i, (min (√(Real.exp (L0 x)))⁻¹ m * g0 i x) ^ 2) / m) * F x) P ∧
    ∫ x, (∑ i, (min (√(Real.exp (L0 x)))⁻¹ m * g0 i x) ^ 2) /
      (1 + (∑ i, (min (√(Real.exp (L0 x)))⁻¹ m * g0 i x) ^ 2) / m) * F x ∂P ≤ a := by
  obtain ⟨G, hG⟩ : ∃ G : X → ℝ, G = fun x => min (√(Real.exp (L0 x)))⁻¹ m := ⟨_, rfl⟩
  have hGx : ∀ x, min (√(Real.exp (L0 x)))⁻¹ m = G x := fun x => by rw [hG]
  simp only [hGx]
  have mG : Measurable G := by rw [hG]; fun_prop
  have G0 : ∀ x, |G x| ≤ m := fun x => by
    rw [← hGx, abs_of_nonneg (le_min (by positivity) hm.le)]
    exact min_le_right _ _
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → X → ℝ, V = fun i x =>
    G x * g0 i x / √(1 + (∑ i, (G x * g0 i x) ^ 2) / m) := ⟨_, rfl⟩
  have mV : ∀ i, Measurable (V i) := fun i => by rw [hV]; fun_prop
  have V0 : ∀ i x, |V i x| ≤ √m := fun i x => by
    rw [hV]
    exact (enl_s3 (w := fun i => G x * g0 i x) (F := 1) hm zero_le_one).1 i
  obtain ⟨A, hA⟩ : ∃ A : ℕ → X → ℝ, A = fun n x => min (√(H n x))⁻¹ m := ⟨_, rfl⟩
  have mA : ∀ n, Measurable (A n) := fun n => by
    rw [hA]
    exact ((hH n).sqrt.inv).min measurable_const
  have A0 : ∀ n x, 0 ≤ A n x := fun n x => by
    rw [hA]
    exact le_min (by positivity) hm.le
  have A1 : ∀ n x, |A n x| ≤ m := fun n x => by
    rw [abs_of_nonneg (A0 n x), hA]
    exact min_le_right _ _
  have bd : ∀ {α β γ : ℝ}, |α| ≤ m → |β| ≤ √m → 0 ≤ γ ∧ γ ≤ C → |α * β * γ| ≤ m * √m * C := by
    intro α β γ h1 h2 h3
    rw [abs_mul, abs_mul, abs_of_nonneg h3.1]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hm.le) h3.2 h3.1 (by positivity)
  have hAl : ∀ᵐ x ∂P, Tendsto (fun n => A n x) atTop (𝓝 (G x)) := by
    filter_upwards [hLl, ae_all_iff.2 hHL] with x h1 h3
    have h4 : Tendsto (fun n => Real.exp (L n x)) atTop (𝓝 (Real.exp (L0 x))) :=
      (Real.continuous_exp.tendsto _).comp h1
    have h5 : Tendsto (fun n => H n x - Real.exp (L n x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (h3 n).2) ?_
      simpa using hη.mul (h4.const_add 1)
    have h6 : Tendsto (fun n => H n x) atTop (𝓝 (Real.exp (L0 x))) := by
      simpa using h5.add h4
    rw [hA, hG]
    exact (h6.sqrt.inv₀ (by positivity)).min tendsto_const_nhds
  obtain ⟨r, hr⟩ : ∃ r : ℕ → Fin 3 → X → ℝ, r = fun n i x =>
    g n i x / √(1 + ε n * ∑ i, g n i x ^ 2) - g n i x := ⟨_, rfl⟩
  have mr : ∀ n i, Measurable (r n i) := fun n i => by
    have := hg n
    rw [hr]
    fun_prop
  have iS : ∀ n, Integrable (fun x => ∑ i, g n i x ^ 2) P := fun n =>
    integrable_finsetSum _ fun i _ => (h2 n i).integrable_sq
  have r1 : ∀ n i x, |r n i x| ≤ √(ε n) * ∑ i, g n i x ^ 2 := fun n i x => by
    rw [hr]
    exact enl_s1 (hε n).le (Finset.single_le_sum (f := fun i => g n i x ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have ir : ∀ n i, Integrable (r n i) P := fun n i =>
    ((iS n).const_mul (√(ε n))).mono' (mr n i).aestronglyMeasurable (.of_forall (r1 n i))
  have r0 : ∀ i, Tendsto (fun n => ∫ x, |r n i x| ∂P) atTop (𝓝 0) := fun i => by
    have h1 : Tendsto (fun n => √(ε n) * (3 * K ^ 2)) atTop (𝓝 0) := by
      simpa using hε'.sqrt.mul_const (3 * K ^ 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) h1
    refine (integral_mono (ir n i).abs ((iS n).const_mul _) (r1 n i)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (h2 n i).integrable_sq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hb n i).trans ?_
    simp
  have key : ∀ i, _ := fun i => enl_wk (P := P) (K := K) (C := m * √m * C) (u := fun n => g n i)
    (r := fun n => r n i) (ψ := fun n x => A n x * V i x * Fn n x) (u0 := g0 i)
    (ψ0 := fun x => G x * V i x * F x) (fun n => h2 n i) (fun n => hb n i) (fun n => ir n i) (r0 i)
    (fun n => ((mA n).mul (mV i)).mul (hFn n)) ((mG.mul (mV i)).mul hF)
    (fun n => (hFb n).mono fun x h => bd (A1 n x) (V0 i x) h)
    (hFb0.mono fun x h => bd (G0 x) (V0 i x) h)
    (by
      filter_upwards [hAl, hFl] with x h1 h3
      exact (h1.mul_const _).mul h3)
    (hw i _ ((mG.mul (mV i)).mul hF) ⟨_, hFb0.mono fun x h => bd (G0 x) (V0 i x) h⟩)
  have mV2 : Measurable fun x => ∑ i, V i x ^ 2 := by fun_prop
  have V2 : ∀ x, |∑ i, V i x ^ 2| ≤ 3 * m := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h1 : ∀ i, V i x ^ 2 ≤ m := fun i => by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (V0 i x) 2
      rwa [sq_abs, Real.sq_sqrt hm.le] at h3
    exact (Finset.sum_le_sum fun i _ => h1 i).trans (by simp)
  have bV : ∀ {x γ : ℝ}, |x| ≤ 3 * m → 0 ≤ γ ∧ γ ≤ C → |x * γ| ≤ 3 * m * C := by
    intro x γ h1 h3
    rw [abs_mul, abs_of_nonneg h3.1]
    exact mul_le_mul h1 h3.2 h3.1 (by positivity)
  have iV : ∀ n, Integrable (fun x => (∑ i, V i x ^ 2) * Fn n x) P := fun n =>
    .of_bound (mV2.mul (hFn n)).aestronglyMeasurable (3 * m * C)
      ((hFb n).mono fun x h => bV (V2 x) h)
  have iV0 : Integrable (fun x => (∑ i, V i x ^ 2) * F x) P :=
    .of_bound (mV2.mul hF).aestronglyMeasurable (3 * m * C) (hFb0.mono fun x h => bV (V2 x) h)
  have tV : Tendsto (fun n => ∫ x, (∑ i, V i x ^ 2) * Fn n x ∂P) atTop
      (𝓝 (∫ x, (∑ i, V i x ^ 2) * F x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 3 * m * C)
      (fun n => (mV2.mul (hFn n)).aestronglyMeasurable) (integrable_const _)
      (fun n => (hFb n).mono fun x h => bV (V2 x) h) (hFl.mono fun x h => h.const_mul _)
  have i0 : ∀ i, Integrable (fun x => g0 i x * (G x * V i x * F x)) P := fun i =>
    ((h20 i).integrable one_le_two).mul_bdd (c := m * √m * C)
      ((mG.mul (mV i)).mul hF).aestronglyMeasurable (hFb0.mono fun x h => bd (G0 x) (V0 i x) h)
  have t1 := ((tendsto_finsetSum Finset.univ fun i _ => (key i).2).const_mul 2).sub tV
  have e1 : ∀ x, (∑ i, (G x * g0 i x) ^ 2) / (1 + (∑ i, (G x * g0 i x) ^ 2) / m) * F x =
      (∑ i, V i x ^ 2) * F x := fun x => by
    rw [hV, (enl_s3 (w := fun i => G x * g0 i x) (F := 1) hm zero_le_one).2.1]
  simp only [e1]
  refine ⟨iV0, ?_⟩
  have h5 : ∫ x, (∑ i, V i x ^ 2) * F x ∂P ≤ 2 * ∑ i, ∫ x, g0 i x * (G x * V i x * F x) ∂P -
      ∫ x, (∑ i, V i x ^ 2) * F x ∂P := by
    rw [← integral_finsetSum _ fun i _ => i0 i, ← integral_const_mul, ← integral_sub
      ((integrable_finsetSum _ fun i _ => i0 i).const_mul 2) iV0]
    refine integral_mono_ae iV0
      (((integrable_finsetSum _ fun i _ => i0 i).const_mul 2).sub iV0) ?_
    filter_upwards [hFb0] with x hx
    have h6 := (enl_s3 (w := fun i => G x * g0 i x) (F := F x) hm hx.1).2.2
    rw [e1 x] at h6
    refine h6.trans (le_of_eq ?_)
    rw [hV]
    refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)) rfl
    ring
  refine h5.trans (le_of_tendsto' t1 fun n => ?_)
  rw [← integral_finsetSum _ fun i _ => (key i).1 n, ← integral_const_mul, ← integral_sub
    ((integrable_finsetSum _ fun i _ => (key i).1 n).const_mul 2) (iV n)]
  refine (integral_mono_ae
    (((integrable_finsetSum _ fun i _ => (key i).1 n).const_mul 2).sub (iV n)) (hD n) ?_).trans
    (ha n)
  filter_upwards [hHL n, hFb n] with x h3 h4
  have h7 := enl_s2 (g := fun i => g n i x) (V := fun i => V i x) (hε n).le h3.1 (A0 n x)
    (by rw [hA]; exact min_le_left _ _) h4.1
  rw [hr]
  exact h7

/-- Lower semicontinuity of the weighted dissipation. -/
private theorem enl_core {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {K C a : ℝ} {g : ℕ → Fin 3 → X → ℝ} {g0 : Fin 3 → X → ℝ} {L H Fn : ℕ → X → ℝ}
    {L0 F : X → ℝ} {η ε : ℕ → ℝ} (hg : ∀ n i, Measurable (g n i))
    (hg0 : ∀ i, Measurable (g0 i)) (hH : ∀ n, Measurable (H n)) (hL0 : Measurable L0)
    (hFn : ∀ n, Measurable (Fn n)) (hF : Measurable F)
    (h2 : ∀ n i, MemLp (g n i) 2 P) (h20 : ∀ i, MemLp (g0 i) 2 P)
    (hb : ∀ n i, ∫ x, g n i x ^ 2 ∂P ≤ K ^ 2)
    (hw : ∀ i ψ, Measurable ψ → (∃ C, ∀ᵐ x ∂P, |ψ x| ≤ C) →
      Tendsto (fun n => ∫ x, g n i x * ψ x ∂P) atTop (𝓝 (∫ x, g0 i x * ψ x ∂P)))
    (hLl : ∀ᵐ x ∂P, Tendsto (fun n => L n x) atTop (𝓝 (L0 x)))
    (hη : Tendsto η atTop (𝓝 0)) (hε : ∀ n, 0 < ε n) (hε' : Tendsto ε atTop (𝓝 0))
    (hHL : ∀ n, ∀ᵐ x ∂P, 0 < H n x ∧
      |H n x - Real.exp (L n x)| ≤ η n * (1 + Real.exp (L n x)))
    (hFb : ∀ n, ∀ᵐ x ∂P, 0 ≤ Fn n x ∧ Fn n x ≤ C) (hFb0 : ∀ᵐ x ∂P, 0 ≤ F x ∧ F x ≤ C)
    (hFl : ∀ᵐ x ∂P, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)))
    (hD : ∀ n, Integrable (fun x => (∑ i, g n i x ^ 2) / (1 + ε n * ∑ i, g n i x ^ 2) /
      H n x * Fn n x) P)
    (ha : ∀ n, ∫ x, (∑ i, g n i x ^ 2) / (1 + ε n * ∑ i, g n i x ^ 2) / H n x * Fn n x ∂P ≤ a) :
    ∫⁻ x, ofReal (Real.exp (-L0 x) * (∑ i, g0 i x ^ 2) * F x) ∂P ≤ ofReal a := by
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have h1 := fun k : ℕ => enl_tr (hk k) hg hg0 hH hL0 hFn hF h2 h20 hb hw hLl hη hε hε' hHL hFb
    hFb0 hFl hD ha
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → X → ℝ, Q = fun (k : ℕ) x =>
    ∑ i, (min (√(Real.exp (L0 x)))⁻¹ ((k : ℝ) + 1) * g0 i x) ^ 2 := ⟨_, rfl⟩
  have hQx : ∀ (k : ℕ) x, ∑ i, (min (√(Real.exp (L0 x)))⁻¹ ((k : ℝ) + 1) * g0 i x) ^ 2 = Q k x :=
    fun k x => by rw [hQ]
  simp only [hQx] at h1
  have Q0 : ∀ k x, 0 ≤ Q k x := fun k x => by
    rw [hQ]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : ∀ x, Tendsto (fun k : ℕ => Q k x) atTop
      (𝓝 (Real.exp (-L0 x) * ∑ i, g0 i x ^ 2)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (√(Real.exp (L0 x)))⁻¹
    filter_upwards [eventually_ge_atTop N] with k hk
    have h4 : (√(Real.exp (L0 x)))⁻¹ ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [hQ]
    simp only [min_eq_left h4, mul_pow, inv_pow, Real.sq_sqrt (Real.exp_pos _).le, Real.exp_neg,
      Finset.mul_sum]
  have h4 : ∀ x, Tendsto (fun k : ℕ => ofReal (Q k x / (1 + Q k x / ((k : ℝ) + 1)) * F x))
      atTop (𝓝 (ofReal (Real.exp (-L0 x) * (∑ i, g0 i x ^ 2) * F x))) := by
    intro x
    have h5 : Tendsto (fun k : ℕ => Q k x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      (h3 x).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h6 := ((h3 x).div (h5.const_add 1) (by norm_num)).mul_const (F x)
    rw [add_zero, div_one] at h6
    exact (ENNReal.continuous_ofReal.tendsto _).comp h6
  calc ∫⁻ x, ofReal (Real.exp (-L0 x) * (∑ i, g0 i x ^ 2) * F x) ∂P
      = ∫⁻ x, liminf (fun k : ℕ => ofReal
          (Q k x / (1 + Q k x / ((k : ℝ) + 1)) * F x)) atTop ∂P :=
        lintegral_congr fun x => (h4 x).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ => ∫⁻ x, ofReal
          (Q k x / (1 + Q k x / ((k : ℝ) + 1)) * F x) ∂P) atTop :=
        lintegral_liminf_le' fun k => (h1 k).1.aemeasurable.ennreal_ofReal
    _ ≤ ofReal a := by
        refine liminf_le_of_frequently_le' (.of_forall fun k => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (h1 k).1 (hFb0.mono fun x hx => mul_nonneg
          (div_nonneg (Q0 k x) (by have := Q0 k x; positivity)) hx.1)]
        exact ENNReal.ofReal_le_ofReal (h1 k).2

/-- Jointly measurable square integrable representative. -/
private theorem enl_rep (hb : Bornology.IsBounded Ω) {T : ℝ} {y : ℝ → HH Ω}
    (hy : MemLp y 2 (tm T)) : ∃ f : ℝ × Sp 3 → ℝ, Measurable f ∧
      (∀ᵐ t ∂tm T, (fun x => f (t, x)) =ᵐ[𝓛 Ω] y t) ∧
      MemLp f 2 ((tm T).prod (𝓛 Ω)) ∧
      ∫ z, f z ^ 2 ∂(tm T).prod (𝓛 Ω) = ∫ t, ‖y t‖ ^ 2 ∂tm T := by
  have := conv_finite hb
  have := msc_fact
  obtain ⟨y', hy', hae⟩ := hy.aestronglyMeasurable
  obtain ⟨f, hf, hfy⟩ := msc_lift0 hy'
  have h1 : ∀ᵐ t ∂tm T, (fun x => f (t, x)) =ᵐ[𝓛 Ω] y t := by
    filter_upwards [hae] with t ht
    rw [ht]
    exact hfy t
  have h2 : ∀ᵐ t ∂tm T, ∫ x in Ω, f (t, x) ^ 2 = ‖y t‖ ^ 2 := by
    filter_upwards [h1] with t ht
    rw [← real_inner_self_eq_norm_sq, hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx, sq]
  have h3 : Integrable (fun z => f z ^ 2) ((tm T).prod (𝓛 Ω)) := by
    refine (integrable_prod_iff (hf.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [h1] with t ht
      refine (Lp.memLp (y t)).integrable_sq.congr ?_
      filter_upwards [ht] with x hx
      rw [← hx]
    · refine (wlb_sqi hy).congr ?_
      filter_upwards [h2] with t ht
      rw [← ht]
      exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  refine ⟨f, hf, h1, (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h3, ?_⟩
  rw [integral_prod _ h3]
  exact integral_congr_ae h2

/-- Pairing with a bounded function on the cylinder. -/
private theorem enl_pair (hb : Bornology.IsBounded Ω) {T C : ℝ} {ψ : ℝ × Sp 3 → ℝ}
    (hψ : Measurable ψ) (hC : ∀ᵐ z ∂(tm T).prod (𝓛 Ω), |ψ z| ≤ C) :
    MemLp (fun t => mk Ω fun x => ψ (t, x)) 2 (tm T) ∧ ∀ (y : ℝ → HH Ω) (f : ℝ × Sp 3 → ℝ),
      (∀ᵐ t ∂tm T, (fun x => f (t, x)) =ᵐ[𝓛 Ω] y t) →
      MemLp f 2 ((tm T).prod (𝓛 Ω)) →
      ∫ z, f z * ψ z ∂(tm T).prod (𝓛 Ω) =
        ∫ t, ⟪y t, mk Ω fun x => ψ (t, x)⟫ ∂tm T := by
  have := conv_finite hb
  have := msc_fact
  have h0 : MemLp ψ 2 ((tm T).prod (𝓛 Ω)) :=
    .of_bound hψ.aestronglyMeasurable C hC
  have h1 : ∀ᵐ t ∂tm T, MemLp (fun x => ψ (t, x)) 2 (𝓛 Ω) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hC] with t ht
    exact .of_bound (hψ.comp measurable_prodMk_left).aestronglyMeasurable C ht
  refine ⟨?_, fun y f hy hf => ?_⟩
  · have h2 : AEStronglyMeasurable (fun t => mk Ω fun x => ψ (t, x)) (tm T) :=
      (msc_mk_meas (ν := 𝓛 Ω) hψ.stronglyMeasurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm h2).2 ?_
    refine (h0.integrable_sq.integral_prod_left).congr ?_
    filter_upwards [h1] with t ht
    rw [← real_inner_self_eq_norm_sq, hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae ht] with x hx
    rw [hx, sq]
  · rw [integral_prod (fun z => f z * ψ z) (hf.integrable_mul h0)]
    refine integral_congr_ae ?_
    filter_upwards [h1, hy] with t h3 h4
    rw [hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [mk_ae h3, h4] with x h5 h6
    rw [h5, ← h6]

/-- Almost everywhere convergence of a subsequence on the cylinder. -/
private theorem enl_sub (hb : Bornology.IsBounded Ω) {T : ℝ} {y : ℕ → ℝ → HH Ω} {y0 : ℝ → HH Ω}
    {f : ℕ → ℝ × Sp 3 → ℝ} {f0 : ℝ × Sp 3 → ℝ} (hf : ∀ n, Measurable (f n)) (hf0 : Measurable f0)
    (hy : ∀ n, ∀ᵐ t ∂tm T, (fun x => f n (t, x)) =ᵐ[𝓛 Ω] y n t)
    (hy0 : ∀ᵐ t ∂tm T, (fun x => f0 (t, x)) =ᵐ[𝓛 Ω] y0 t)
    (hl : ∀ᵐ t ∂tm T, Tendsto (fun n => y n t) atTop (𝓝 (y0 t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂(tm T).prod (𝓛 Ω),
      Tendsto (fun n => f (φ n) z) atTop (𝓝 (f0 z)) := by
  have := conv_finite hb
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ × Sp 3 → ℝ, E = fun n z => min ((f n z - f0 z) ^ 2) 1 := ⟨_, rfl⟩
  have mE : ∀ n, Measurable (E n) := fun n => by
    have := hf n
    rw [hE]
    fun_prop
  have E0 : ∀ n z, 0 ≤ E n z := fun n z => by
    rw [hE]
    exact le_min (sq_nonneg _) zero_le_one
  have t1 : Tendsto (fun n => ∫⁻ z, ofReal (E n z) ∂(tm T).prod (𝓛 Ω)) atTop
      (𝓝 0) := by
    have h1 : ∀ n, ∫⁻ z, ofReal (E n z) ∂(tm T).prod (𝓛 Ω) =
        ∫⁻ t, (∫⁻ x in Ω, ofReal (E n (t, x))) ∂tm T := fun n =>
      lintegral_prod _ (mE n).ennreal_ofReal.aemeasurable
    simp only [h1]
    have h2 := tendsto_lintegral_of_dominated_convergence (μ := tm T) (f := fun _ => 0)
      (F := fun n t => ∫⁻ x in Ω, ofReal (E n (t, x)))
      (fun _ => 𝓛 Ω univ) (fun n => (mE n).ennreal_ofReal.lintegral_prod_right')
      (fun n => .of_forall fun t => by
        have h3 : ∀ x, ofReal (E n (t, x)) ≤ 1 := fun x => by
          rw [hE, ENNReal.ofReal_le_one]
          exact min_le_right _ _
        exact (lintegral_mono h3).trans (by simp))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (by
        filter_upwards [hl, ae_all_iff.2 hy, hy0] with t h3 h4 h5
        have h6 : Tendsto (fun n => ofReal (‖y n t - y0 t‖ ^ 2)) atTop (𝓝 0) := by
          have h7 := ((tendsto_iff_norm_sub_tendsto_zero.1 h3).pow 2)
          have h8 := (ENNReal.continuous_ofReal.tendsto _).comp h7
          rw [zero_pow two_ne_zero, ENNReal.ofReal_zero] at h8
          exact h8
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
          (fun n => zero_le) fun n => ?_
        have h9 : ‖y n t - y0 t‖ ^ 2 = ∫ x in Ω, (y n t - y0 t) x ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hh_inner]
          simp only [sq]
        change _ ≤ ofReal (‖y n t - y0 t‖ ^ 2)
        rw [h9, ofReal_integral_eq_lintegral_ofReal (Lp.memLp _).integrable_sq
          (.of_forall fun x => sq_nonneg _)]
        refine lintegral_mono_ae ?_
        filter_upwards [h4 n, h5, Lp.coeFn_sub (y n t) (y0 t)] with x h10 h11 h12
        rw [h12, Pi.sub_apply, ← h10, ← h11, hE]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
    simpa using h2
  have t2 : TendstoInMeasure ((tm T).prod (𝓛 Ω)) E atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    refine t1.congr fun n => ?_
    have h1 : E n - (fun _ => 0) = E n := by
      funext z
      simp
    rw [h1, eLpNorm_one_eq_lintegral_eNorm (mE n).aestronglyMeasurable]
    exact lintegral_congr fun z => (Real.eNorm_of_nonneg (E0 n z)).symm
  obtain ⟨φ, hφ, h1⟩ := t2.exists_seq_tendsto_ae
  refine ⟨φ, hφ, h1.mono fun z hz => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun n => √(E (φ n) z)) atTop (𝓝 0) := by simpa using hz.sqrt
  refine h2.congr' ?_
  filter_upwards [hz.eventually_lt_const zero_lt_one] with n hn
  rw [hE] at hn ⊢
  simp only at hn ⊢
  rw [min_eq_left ((min_lt_iff.1 hn).resolve_right (lt_irrefl _)).le, Real.sqrt_sq_eq_abs,
    Real.norm_eq_abs]

/-- Iterated integrals of nonnegative functions. -/
private theorem enl_int {T : ℝ} {D : ℝ × Sp 3 → ℝ} {d : ℝ → Sp 3 → ℝ} (hD : Measurable D)
    (h0 : ∀ᵐ z ∂(tm T).prod (𝓛 Ω), 0 ≤ D z)
    (h1 : ∀ᵐ t ∂tm T, (fun x => D (t, x)) =ᵐ[𝓛 Ω] d t)
    (h2 : ∀ᵐ t ∂tm T, Integrable (d t) (𝓛 Ω))
    (h3 : Integrable (fun t => ∫ x in Ω, d t x) (tm T)) :
    Integrable D ((tm T).prod (𝓛 Ω)) := by
  refine (integrable_prod_iff hD.aestronglyMeasurable).2 ⟨?_, h3.congr ?_⟩
  · filter_upwards [h1, h2] with t h4 h5
    exact h5.congr h4.symm
  · filter_upwards [h1, Measure.ae_ae_of_ae_prod h0] with t h4 h5
    refine integral_congr_ae ?_
    filter_upwards [h4, h5] with x h6 h7
    rw [← h6, Real.norm_of_nonneg h7]

set_option maxHeartbeats 400000 in
-- the passage between trajectories and functions on the cylinder needs many unifications
/-- Lower semicontinuity of the entropy production of the phase field. -/
private theorem enl_d (hΩ : Dm Ω) {T K : ℝ} (hT : 0 < T) {η ε : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hε' : Tendsto ε atTop (𝓝 0)) {μ θ l : ℕ → ℝ → VV Ω} {Θ : ℕ → ℝ → HH Ω}
    {μ' l' : ℝ → VV Ω} (hμ : ∀ n, MemLp (μ n) 2 (tm T)) (hl : ∀ n, MemLp (l n) 2 (tm T))
    (hΘ : ∀ n, MemLp (Θ n) 2 (tm T)) (hμ' : MemLp μ' 2 (tm T)) (hl' : MemLp l' 2 (tm T))
    (hμb : ∀ n, ∫ t, ‖μ n t‖ ^ 2 ∂tm T ≤ K ^ 2) (hw : WL T μ μ')
    (hlt : ∀ᵐ t ∂tm T, Tendsto (fun n => inc Ω (l n t)) atTop (𝓝 (inc Ω (l' t))))
    (hθ : ∀ n, ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂𝓛 Ω, inc Ω (θ n t) x = Real.exp (inc Ω (l n t) x))
    (hΘθ : ∀ n, ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂𝓛 Ω, 0 < Θ n t x ∧
      |Θ n t x - inc Ω (θ n t) x| ≤ η n * (1 + inc Ω (θ n t) x))
    (hpr : ∀ n, Integrable (fun t => ∫ x in Ω, fe Ω (ε n) (μ n t) x / Θ n t x) (tm T) ∧
      (∀ t ∈ Ioo 0 T, Integrable (fun x => fe Ω (ε n) (μ n t) x / Θ n t x) (𝓛 Ω)) ∧
      ∫ t, (∫ x in Ω, fe Ω (ε n) (μ n t) x / Θ n t x) ∂tm T ≤ K) :
    ((∀ᵐ t ∂tm T, Integrable (fun x => Real.exp (-inc Ω (l' t) x) * ∑ i, gr Ω (μ' t) i x ^ 2)
        (𝓛 Ω)) ∧
      Integrable (fun t => ∫ x in Ω, Real.exp (-inc Ω (l' t) x) * ∑ i, gr Ω (μ' t) i x ^ 2)
        (tm T)) ∧
    ∀ (f : ℝ × Sp 3 → ℝ) (ρ : ℕ → ℝ → ℝ), Continuous f → (∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ f z) →
      (∀ n, Measurable (ρ n)) → (∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) →
      ∀ a : ℝ, (∃ᶠ n in atTop, ∫ t, (∫ x in Ω, fe Ω (ε n) (μ n t) x / Θ n t x * f (ρ n t, x))
        ∂tm T ≤ a) →
      ∫ t, (∫ x in Ω, Real.exp (-inc Ω (l' t) x) * (∑ i, gr Ω (μ' t) i x ^ 2) * f (t, x)) ∂tm T ≤
        a := by
  have _ := hT
  have hb := hΩ.2.1
  have := conv_finite hb
  let L : Fin 3 → VV Ω →L[ℝ] HH Ω := fun i =>
    (PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i).comp (gr Ω)
  have hL : ∀ i v, ‖L i v‖ ≤ ‖v‖ := fun i v => by
    have h1 : ‖L i v‖ ≤ ‖gr Ω v‖ := PiLp.norm_apply_le (gr Ω v) i
    have h2 := vv_nsq v
    refine h1.trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [h2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have mL : ∀ {v : ℝ → VV Ω}, MemLp v 2 (tm T) → ∀ i, MemLp (fun t => L i (v t)) 2 (tm T) :=
    fun h i => (L i).comp_memLp' h
  choose u mu ur u2 ub using fun n i => enl_rep hb (mL (hμ n) i)
  choose v mv vr v2 vb using fun i => enl_rep hb (mL hμ' i)
  have ml : ∀ {v : ℝ → VV Ω}, MemLp v 2 (tm T) → MemLp (fun t => inc Ω (v t)) 2 (tm T) :=
    fun h => (inc Ω).comp_memLp' h
  choose Λ mΛ Λr _ _ using fun n => enl_rep hb (ml (hl n))
  obtain ⟨Λ0, mΛ0, Λ0r, -, -⟩ := enl_rep hb (ml hl')
  choose H mH Hr _ _ using fun n => enl_rep hb (hΘ n)
  have ub' : ∀ n i, ∫ z, u n i z ^ 2 ∂(tm T).prod (𝓛 Ω) ≤ K ^ 2 := fun n i => by
    rw [ub]
    refine le_trans (integral_mono (wlb_sqi (mL (hμ n) i)) (wlb_sqi (hμ n)) fun t => ?_) (hμb n)
    exact pow_le_pow_left₀ (norm_nonneg _) (hL i _) 2
  have uw : ∀ i ψ, Measurable ψ → (∃ C, ∀ᵐ z ∂(tm T).prod (𝓛 Ω), |ψ z| ≤ C) →
      Tendsto (fun n => ∫ z, u n i z * ψ z ∂(tm T).prod (𝓛 Ω)) atTop
        (𝓝 (∫ z, v i z * ψ z ∂(tm T).prod (𝓛 Ω))) := by
    rintro i ψ hψ ⟨C, hC⟩
    obtain ⟨h1, h2⟩ := enl_pair hb hψ hC
    rw [h2 _ _ (vr i) (v2 i)]
    simp only [fun n => h2 _ _ (ur n i) (u2 n i)]
    exact wl_clm hw (L i) _ h1
  have hio : ∀ᵐ t ∂tm T, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have HΛ : ∀ n, ∀ᵐ z ∂(tm T).prod (𝓛 Ω),
      0 < H n z ∧ |H n z - Real.exp (Λ n z)| ≤ η n * (1 + Real.exp (Λ n z)) := fun n => by
    have h1 := mH n
    have h2 := mΛ n
    have h3 : MeasurableSet {z | |H n z - Real.exp (Λ n z)| ≤ η n * (1 + Real.exp (Λ n z))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h4 : MeasurableSet {z | 0 < H n z} := measurableSet_lt measurable_const h1
    refine (Measure.ae_prod_iff_ae_ae (h4.inter h3)).2 ?_
    filter_upwards [hio, Hr n, Λr n] with t ht h3 h4
    filter_upwards [h3, h4, hθ n t ht, hΘθ n t ht] with x h5 h6 h7 h8
    rw [h5, h6, ← h7]
    exact h8
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ × Sp 3 → ℝ, D = fun n z =>
    (∑ i, u n i z ^ 2) / (1 + ε n * ∑ i, u n i z ^ 2) / H n z := ⟨_, rfl⟩
  have hDz : ∀ n z, (∑ i, u n i z ^ 2) / (1 + ε n * ∑ i, u n i z ^ 2) / H n z = D n z :=
    fun n z => by rw [hD]
  have mD : ∀ n, Measurable (D n) := fun n => by
    have h1 := mH n
    have h2 := mu n
    rw [hD]
    fun_prop
  have D0 : ∀ n, ∀ᵐ z ∂(tm T).prod (𝓛 Ω), 0 ≤ D n z := fun n => by
    filter_upwards [HΛ n] with z hz
    have h1 := (hε n).le
    have h2 := hz.1
    rw [← hDz]
    positivity
  have Dr : ∀ n, ∀ᵐ t ∂tm T, (fun x => D n (t, x)) =ᵐ[𝓛 Ω]
      fun x => fe Ω (ε n) (μ n t) x / Θ n t x := fun n => by
    filter_upwards [Hr n, ae_all_iff.2 (ur n)] with t h1 h2
    have h3 : MemLp (fun x => (∑ i, gr Ω (μ n t) i x ^ 2) /
        (1 + ε n * ∑ i, gr Ω (μ n t) i x ^ 2)) 2 (𝓛 Ω) := by
      have h4 : ∀ i, AEMeasurable (gr Ω (μ n t) i) (𝓛 Ω) := fun i =>
        (Lp.aestronglyMeasurable _).aemeasurable
      refine .of_bound (AEMeasurable.aestronglyMeasurable (by fun_prop)) (ε n)⁻¹
        (.of_forall fun x => ?_)
      have h5 : 0 ≤ ∑ i, gr Ω (μ n t) i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have h6 := hε n
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_add, mul_one,
        inv_mul_cancel_left₀ h6.ne']
      exact le_add_of_nonneg_left (by positivity)
    filter_upwards [h1, ae_all_iff.2 h2, mk_ae h3] with x h4 h5 h6
    rw [← hDz, fe, h6, h4]
    simp only [h5]
    rfl
  have iD : ∀ n, Integrable (D n) ((tm T).prod (𝓛 Ω)) := fun n =>
    enl_int (mD n) (D0 n) (Dr n) (hio.mono fun t ht => (hpr n).2.1 t ht) (hpr n).1
  -- the main inequality for a general weight
  have key : ∀ (Fn : ℕ → ℝ × Sp 3 → ℝ) (F : ℝ × Sp 3 → ℝ) (C a : ℝ), (∀ n, Measurable (Fn n)) →
      Measurable F → (∀ n, ∀ᵐ z ∂(tm T).prod (𝓛 Ω), 0 ≤ Fn n z ∧ Fn n z ≤ C) →
      (∀ᵐ z ∂(tm T).prod (𝓛 Ω), 0 ≤ F z ∧ F z ≤ C) →
      (∀ᵐ z ∂(tm T).prod (𝓛 Ω), Tendsto (fun n => Fn n z) atTop (𝓝 (F z))) →
      (∀ n, Integrable (fun z => D n z * Fn n z) ((tm T).prod (𝓛 Ω))) ∧
      ((∃ᶠ n in atTop, ∫ z, D n z * Fn n z ∂(tm T).prod (𝓛 Ω) ≤ a) →
      0 ≤ a ∧ ∫⁻ z, ofReal (Real.exp (-Λ0 z) * (∑ i, v i z ^ 2) * F z)
        ∂(tm T).prod (𝓛 Ω) ≤ ofReal a) := by
    intro Fn F C a mFn mF hFn hF hl0
    have h1 : ∀ n, Integrable (fun z => D n z * Fn n z) ((tm T).prod (𝓛 Ω)) :=
      fun n => (iD n).mul_bdd (c := C) (mFn n).aestronglyMeasurable ((hFn n).mono fun z hz => by
        rw [Real.norm_of_nonneg hz.1]
        exact hz.2)
    refine ⟨h1, fun hfr => ⟨?_, ?_⟩⟩
    · obtain ⟨n, hn⟩ := hfr.exists
      refine le_trans (integral_nonneg_of_ae ?_) hn
      filter_upwards [D0 n, hFn n] with z h2 h3
      exact mul_nonneg h2 h3.1
    · obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop hfr
      obtain ⟨χ, hχ, h3⟩ := enl_sub hb (fun n => mΛ (φ n)) mΛ0 (fun n => Λr (φ n)) Λ0r
        (hlt.mono fun t ht => ht.comp hφ.tendsto_atTop)
      have h4 := (hφ.comp hχ).tendsto_atTop
      exact enl_core (g := fun n => u (φ (χ n))) (H := fun n => H (φ (χ n)))
        (Fn := fun n => Fn (φ (χ n))) (η := fun n => η (φ (χ n))) (ε := fun n => ε (φ (χ n)))
        (fun n => mu _) mv (fun n => mH _) mΛ0 (fun n => mFn _) mF (fun n => u2 _) v2
        (fun n => ub' _) (fun i ψ h5 h6 => (uw i ψ h5 h6).comp h4) h3 (hη.comp h4) (fun n => hε _)
        (hε'.comp h4) (fun n => HΛ _) (fun n => hFn _) hF (hl0.mono fun z hz => hz.comp h4)
        (fun n => by simpa only [hDz] using h1 _) (fun n => by simpa only [hDz] using h2 _)
  obtain ⟨W, hW⟩ : ∃ W : ℝ × Sp 3 → ℝ, W = fun z => Real.exp (-Λ0 z) * ∑ i, v i z ^ 2 := ⟨_, rfl⟩
  have hWz : ∀ z, Real.exp (-Λ0 z) * ∑ i, v i z ^ 2 = W z := fun z => by rw [hW]
  simp only [hWz] at key
  have mW : Measurable W := by rw [hW]; fun_prop
  have W0 : ∀ z, 0 ≤ W z := fun z => by rw [← hWz]; positivity
  have Wr : ∀ᵐ t ∂tm T, (fun x => W (t, x)) =ᵐ[𝓛 Ω]
      fun x => Real.exp (-inc Ω (l' t) x) * ∑ i, gr Ω (μ' t) i x ^ 2 := by
    filter_upwards [Λ0r, ae_all_iff.2 vr] with t h1 h2
    filter_upwards [h1, ae_all_iff.2 h2] with x h4 h5
    rw [← hWz, h4]
    simp only [h5]
    rfl
  have iW : Integrable W ((tm T).prod (𝓛 Ω)) := by
    have h1 := ((key (fun _ _ => 1) (fun _ => 1) 1 K (fun _ => measurable_const) measurable_const
      (fun _ => .of_forall fun _ => ⟨zero_le_one, le_rfl⟩)
      (.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) (.of_forall fun _ => tendsto_const_nhds)).2
      (.of_forall fun n => by
        simp only [mul_one]
        rw [integral_prod _ (iD n)]
        refine le_of_eq_of_le (integral_congr_ae ?_) (hpr n).2.2
        filter_upwards [Dr n] with t ht
        exact integral_congr_ae ht)).2
    simp only [mul_one] at h1
    refine ⟨mW.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall W0)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨?_, ?_⟩, fun f ρ hf hf0 mρ hρ a ha => ?_⟩
  · filter_upwards [iW.prod_right_ae, Wr] with t h1 h2
    exact h1.congr h2
  · refine iW.integral_prod_left.congr ?_
    filter_upwards [Wr] with t h2
    exact integral_congr_ae h2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ closure Ω) hf.continuousOn
  have hz : ∀ᵐ z ∂(tm T).prod (𝓛 Ω), z.1 ∈ Icc 0 T ∧ z.2 ∈ closure Ω := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := tm T) (ν := 𝓛 Ω) |>.ae hio
    have h2 := Measure.quasiMeasurePreserving_snd (μ := tm T) (ν := 𝓛 Ω) |>.ae
      (ae_restrict_mem hΩ.1.measurableSet)
    filter_upwards [h1, h2] with z h3 h4
    exact ⟨Ioo_subset_Icc_self h3, subset_closure h4⟩
  have hfb : ∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ f z ∧ f z ≤ C := fun z h =>
    ⟨hf0 z h, (le_abs_self _).trans (hC z h)⟩
  have h1 := key (fun n z => f (ρ n z.1, z.2)) f C a
    (fun n => hf.measurable.comp (((mρ n).comp measurable_fst).prodMk measurable_snd))
    hf.measurable (fun n => hz.mono fun z h => hfb _ ⟨(hρ n _ h.1).1, h.2⟩)
    (hz.mono fun z h => hfb _ h) (hz.mono fun z h => by
      have h2 : Tendsto (fun n => ρ n z.1) atTop (𝓝 z.1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hρ n _ h.1).2) hη
      exact (hf.tendsto z).comp (h2.prodMk_nhds tendsto_const_nhds))
  obtain ⟨h2, h3⟩ := h1.2 (ha.mono fun n hn => by
    rw [integral_prod _ (h1.1 n)]
    refine le_of_eq_of_le (integral_congr_ae ?_) hn
    filter_upwards [Dr n] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx])
  have iWf : Integrable (fun z => W z * f z) ((tm T).prod (𝓛 Ω)) :=
    iW.mul_bdd (c := C) hf.aestronglyMeasurable (hz.mono fun z h => hC z h)
  have h4 : ∫ z, W z * f z ∂(tm T).prod (𝓛 Ω) ≤ a := by
    rw [integral_eq_lintegral_of_nonneg_ae (hz.mono fun z h => mul_nonneg (W0 z) (hf0 z h))
      iWf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal h2 h3
  rw [integral_prod _ iWf] at h4
  refine le_of_eq_of_le (integral_congr_ae ?_) h4
  filter_upwards [Wr] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx]

end

/-! ### Limits of the heat conduction terms -/

section

variable {Ω : Set (Sp 3)}

/-- Multiplication with the slice of `ψ` at time `r`. -/
private noncomputable def enh_M (Ω : Set (Sp 3)) (ψ : ℝ × Sp 3 → ℝ) (r : ℝ) (y : HH Ω) : HH Ω :=
  mk Ω fun x => ψ (r, x) * y x

/-- Components of the gradient. -/
private noncomputable def enh_G (Ω : Set (Sp 3)) (i : Fin 3) : VV Ω →L[ℝ] HH Ω :=
  (PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i).comp (gr Ω)

private theorem enh_G_apply (i : Fin 3) (v : VV Ω) : enh_G Ω i v = gr Ω v i := rfl

private theorem enh_G_le (i : Fin 3) (v : VV Ω) : ‖enh_G Ω i v‖ ≤ ‖v‖ := by
  have h1 : ‖enh_G Ω i v‖ ≤ ‖gr Ω v‖ := PiLp.norm_apply_le (gr Ω v) i
  refine h1.trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg v)).2
  rw [vv_nsq v]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem enh_ae (T : ℝ) : ∀ᵐ t ∂tm T, t ∈ Icc 0 T := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Ioo_subset_Icc_self ht

private theorem enh_cpt (hΩ : Dm Ω) (T : ℝ) : IsCompact (Icc 0 T ×ˢ closure Ω) :=
  isCompact_Icc.prod hΩ.2.1.isCompact_closure

private theorem enh_bd (hΩ : Dm Ω) (T : ℝ) {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 T, ∀ x ∈ Ω, |ψ (r, x)| ≤ C := by
  obtain ⟨C, hC⟩ := (enh_cpt hΩ T).exists_bound_of_continuousOn hψ.continuousOn
  exact ⟨|C|, abs_nonneg _, fun r hr x hx =>
    (hC (r, x) ⟨hr, subset_closure hx⟩).trans (le_abs_self C)⟩

private theorem enh_mul {ψ : Sp 3 → ℝ} (hΩ : Dm Ω) (hψ : Continuous ψ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Ω, |ψ x| ≤ C) (y : HH Ω) :
    MemLp (fun x => ψ x * y x) 2 (𝓛 Ω) ∧ ‖mk Ω fun x => ψ x * y x‖ ≤ C * ‖y‖ := by
  have h1 := mk_mono (Ω := Ω) (f := fun x => ψ x * y x) (g := y) (c := C)
    (hψ.aestronglyMeasurable.mul (Lp.memLp y).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _))
  rwa [abs_of_nonneg hC] at h1

private theorem enh_ml (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) {r : ℝ}
    (hr : r ∈ Icc 0 T) (y : HH Ω) :
    MemLp (fun x => ψ (r, x) * y x) 2 (𝓛 Ω) := by
  obtain ⟨C, hC, h⟩ := enh_bd hΩ T hψ
  exact (enh_mul (ψ := fun x => ψ (r, x)) hΩ (by fun_prop) hC (h r hr) y).1

private theorem enh_mem (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) {ρ : ℝ → ℝ}
    (hρm : Measurable ρ) (hρ : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T) {y : ℝ → HH Ω}
    (hy : MemLp y 2 (tm T)) : MemLp (fun t => enh_M Ω ψ (ρ t) (y t)) 2 (tm T) := by
  have := msc_fact
  obtain ⟨C, hC, h⟩ := enh_bd hΩ T hψ
  obtain ⟨f, hf, hfy⟩ := lift_c hΩ.2.1 hΩ.1.measurableSet hy.aestronglyMeasurable
  rw [msc_prod] at hf
  have hm : AEStronglyMeasurable (fun t => enh_M Ω ψ (ρ t) (y t)) (tm T) := by
    have h1 : AEStronglyMeasurable (Function.uncurry fun t x => ψ (ρ t, x) * f t x)
        ((tm T).prod (𝓛 Ω)) := by
      refine AEStronglyMeasurable.mul (f := fun z : ℝ × Sp 3 => ψ (ρ z.1, z.2)) ?_ hf
      exact (hψ.measurable.comp ((hρm.comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
    refine (msc_mk_aesm h1).congr (.of_forall fun t => msc_mk_congr ?_)
    filter_upwards [hfy t] with x hx
    rw [hx]
  refine hy.of_le_mul (c := C) hm ?_
  filter_upwards [enh_ae T] with t ht
  exact (enh_mul (ψ := fun x => ψ (ρ t, x)) hΩ (by fun_prop) hC (h _ (hρ t ht)) (y t)).2

private theorem enh_uc (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, |ψ (ρ n t, x) - ψ (t, x)| ≤ e := by
  have h1 := (enh_cpt hΩ T).uniformContinuousOn_of_continuous hψ.continuousOn
  obtain ⟨d, hd, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 e he
  filter_upwards [hη.eventually (gt_mem_nhds hd)] with n hn t ht x hx
  have h3 := h2 (ρ n t, x) ⟨(hρ n t ht).1, subset_closure hx⟩ (t, x) ⟨ht, subset_closure hx⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt (((hρ n t ht).2).trans_lt hn) hd)
  exact h3.le

/-- Products with uniformly convergent functions converge strongly. -/
private theorem enh_cv (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) {ρ : ℕ → ℝ → ℝ} (hρm : ∀ n, Measurable (ρ n))
    (hρ : ∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) {y : ℕ → ℝ → HH Ω}
    {y0 : ℝ → HH Ω} (hy : ∀ n, MemLp (y n) 2 (tm T)) (hy0 : MemLp y0 2 (tm T))
    (hs : Tendsto (fun n => ∫ t, ‖y n t - y0 t‖ ^ 2 ∂tm T) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖enh_M Ω ψ (ρ n t) (y n t) - enh_M Ω ψ t (y0 t)‖ ^ 2 ∂tm T) atTop
      (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := enh_bd hΩ T hψ
  have key : ∀ e > 0, ∀ᶠ n in atTop, ∫ t, ‖enh_M Ω ψ (ρ n t) (y n t) - enh_M Ω ψ t (y0 t)‖ ^ 2 ∂tm T
      ≤ 2 * C ^ 2 * ∫ t, ‖y n t - y0 t‖ ^ 2 ∂tm T + 2 * e ^ 2 * ∫ t, ‖y0 t‖ ^ 2 ∂tm T := by
    intro e he
    filter_upwards [enh_uc hΩ hψ hη hρ he] with n hn
    have i1 : Integrable (fun t => ‖y n t - y0 t‖ ^ 2) (tm T) := wlb_sqi ((hy n).sub hy0)
    have i2 := wlb_sqi hy0
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
      (i2.const_mul _)]
    refine integral_mono_ae (wlb_sqi ((enh_mem hΩ hψ (hρm n) (fun t ht => (hρ n t ht).1)
      (hy n)).sub (enh_mem hΩ hψ measurable_id (fun t ht => ht) hy0)))
      ((i1.const_mul _).add (i2.const_mul _)) ?_
    filter_upwards [enh_ae T] with t ht
    have a1 := enh_mul (ψ := fun x => ψ (ρ n t, x)) hΩ (by fun_prop) hC (h _ (hρ n t ht).1)
      (y n t - y0 t)
    have a2 := enh_mul (ψ := fun x => ψ (ρ n t, x) - ψ (t, x)) hΩ (by fun_prop) he.le (hn t ht)
      (y0 t)
    have a3 : enh_M Ω ψ (ρ n t) (y n t) - enh_M Ω ψ t (y0 t) =
        (mk Ω fun x => ψ (ρ n t, x) * (y n t - y0 t : HH Ω) x) +
        mk Ω fun x => (ψ (ρ n t, x) - ψ (t, x)) * y0 t x := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (enh_M Ω ψ (ρ n t) (y n t)) (enh_M Ω ψ t (y0 t)),
        Lp.coeFn_add (mk Ω fun x => ψ (ρ n t, x) * (y n t - y0 t : HH Ω) x)
          (mk Ω fun x => (ψ (ρ n t, x) - ψ (t, x)) * y0 t x), mk_ae a1.1, mk_ae a2.1,
        mk_ae (enh_ml hΩ hψ (hρ n t ht).1 (y n t)), mk_ae (enh_ml hΩ hψ ht (y0 t)),
        Lp.coeFn_sub (y n t) (y0 t)] with x b1 b2 b3 b4 b5 b6 b7
      rw [b1, b2, Pi.sub_apply, Pi.add_apply, b3, b4, b7, Pi.sub_apply, enh_M, enh_M, b5, b6]
      ring
    have a4 : ‖enh_M Ω ψ (ρ n t) (y n t) - enh_M Ω ψ t (y0 t)‖ ≤
        C * ‖y n t - y0 t‖ + e * ‖y0 t‖ := by
      rw [a3]
      exact (norm_add_le _ _).trans (add_le_add a1.2 a2.2)
    refine (pow_le_pow_left₀ (norm_nonneg _) a4 2).trans (le_of_le_of_eq add_sq_le ?_)
    ring
  refine Metric.tendsto_atTop'.2 fun δ hδ => ?_
  have hY : 0 ≤ ∫ t, ‖y0 t‖ ^ 2 ∂tm T := integral_nonneg fun _ => sq_nonneg _
  set Y := ∫ t, ‖y0 t‖ ^ 2 ∂tm T
  have he : 0 < √(δ / (4 * (Y + 1))) := Real.sqrt_pos.2 (by positivity)
  have h2 : ∀ᶠ n in atTop, 2 * C ^ 2 * ∫ t, ‖y n t - y0 t‖ ^ 2 ∂tm T < δ / 2 := by
    have h3 := hs.const_mul (2 * C ^ 2)
    rw [mul_zero] at h3
    exact h3.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((key _ he).and h2)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k1, k2⟩ := hN n hn.le
  rw [Real.sq_sqrt (by positivity)] at k1
  have k3 : 2 * (δ / (4 * (Y + 1))) * Y ≤ δ / 2 := by
    rw [show 2 * (δ / (4 * (Y + 1))) * Y = δ / 2 * (Y / (Y + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (half_pos hδ).le ((div_le_one (by positivity)).2 (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

private theorem enh_inn (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ) {r : ℝ}
    (hr : r ∈ Icc 0 T) (u y : HH Ω) :
    Integrable (fun x => u x * (ψ (r, x) * y x)) (𝓛 Ω) ∧
      ⟪u, enh_M Ω ψ r y⟫ = ∫ x in Ω, u x * (ψ (r, x) * y x) := by
  have h1 := enh_ml hΩ hψ hr y
  refine ⟨(Lp.memLp u).integrable_mul h1, ?_⟩
  rw [hh_inner]
  refine integral_congr_ae ?_
  filter_upwards [mk_ae h1] with x hx
  rw [enh_M, hx]

private theorem enh_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : Fin 3 → X → ℝ}
    (ha : ∀ i, Integrable (a i) μ) (hb : ∀ i, Integrable (b i) μ) (c : ℝ) :
    Integrable (fun x => ∑ i, (a i x + c * b i x)) μ ∧
      ∫ x, ∑ i, (a i x + c * b i x) ∂μ = ∑ i, (∫ x, a i x ∂μ + c * ∫ x, b i x ∂μ) := by
  have h : ∀ i, Integrable (fun x => a i x + c * b i x) μ := fun i =>
    (ha i).add ((hb i).const_mul c)
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_add (ha i) ((hb i).const_mul c)

/-- The space derivative as a function on the cylinder. -/
private noncomputable def enh_D (ξ : ℝ × Sp 3 → ℝ) (i : Fin 3) (z : ℝ × Sp 3) : ℝ :=
  fderiv ℝ ξ z (0, EuclideanSpace.single i 1)

private theorem enh_ring (a c i z d : ℝ) :
    (a + c * i * z) * d = a * (d * 1) + c * (z * (d * i)) := by ring

private theorem enh_JJ (hΩ : Dm Ω) {T q : ℝ} {ξ : ℝ × Sp 3 → ℝ}
    (hξ : ∀ i, Continuous (enh_D ξ i)) {r : ℝ} (hr : r ∈ Icc 0 T) (l z : VV Ω) :
    JJ Ω q l z (dX ξ r) = ∑ i, (⟪enh_G Ω i l, enh_M Ω (enh_D ξ i) r (one Ω)⟫ +
      2 / q * ⟪enh_G Ω i z, enh_M Ω (enh_D ξ i) r (inc Ω z)⟫) := by
  have := conv_finite hΩ.2.1
  have h1 := fun i => enh_inn hΩ (hξ i) hr (enh_G Ω i l) (one Ω)
  have h2 := fun i => enh_inn hΩ (hξ i) hr (enh_G Ω i z) (inc Ω z)
  simp only [fun i => (h1 i).2, fun i => (h2 i).2]
  rw [JJ, ← (enh_sum (fun i => (h1 i).1) (fun i => (h2 i).1) _).2]
  refine integral_congr_ae ?_
  have h3 : ∀ᵐ x ∂𝓛 Ω, one Ω x = 1 := mk_ae (memLp_const 1)
  filter_upwards [h3] with x hx
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := enh_ring (gr Ω l i x) (2 / q) (inc Ω z x) (gr Ω z i x) (enh_D ξ i (r, x))
  rw [hx]
  exact e

private theorem enh_PP (hΩ : Dm Ω) {T q : ℝ} {ξ : ℝ × Sp 3 → ℝ} (hξ : Continuous ξ) {r : ℝ}
    (hr : r ∈ Icc 0 T) (l z : VV Ω) :
    PP Ω q l z (fun x => ξ (r, x)) = ∑ i, (⟪enh_G Ω i l, enh_M Ω ξ r (enh_G Ω i l)⟫ +
      4 / q ^ 2 * ⟪enh_G Ω i z, enh_M Ω ξ r (enh_G Ω i z)⟫) := by
  have h1 := fun i => enh_inn hΩ hξ hr (enh_G Ω i l) (enh_G Ω i l)
  have h2 := fun i => enh_inn hΩ hξ hr (enh_G Ω i z) (enh_G Ω i z)
  simp only [fun i => (h1 i).2, fun i => (h2 i).2]
  rw [PP, ← (enh_sum (fun i => (h1 i).1) (fun i => (h2 i).1) _).2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [enh_G_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Lower bound of a weighted square. -/
private theorem enh_low (hΩ : Dm Ω) {T : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ)
    (h0 : ∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ ψ z) {r : ℝ} (hr : r ∈ Icc 0 T) (u v : HH Ω) :
    2 * ⟪u, enh_M Ω ψ r v⟫ - ⟪v, enh_M Ω ψ r v⟫ ≤ ⟪u, enh_M Ω ψ r u⟫ := by
  have h1 := enh_inn hΩ hψ hr u v
  have h2 := enh_inn hΩ hψ hr v v
  have h3 := enh_inn hΩ hψ hr u u
  rw [h1.2, h2.2, h3.2, ← integral_const_mul, ← integral_sub (h1.1.const_mul _) h2.1]
  refine integral_mono_ae ((h1.1.const_mul _).sub h2.1) h3.1 ?_
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
  have h4 := mul_nonneg (h0 (r, x) ⟨hr, subset_closure hx⟩) (sq_nonneg (u x - v x))
  linarith

/-- Lower semicontinuity of a weighted square under weak convergence. -/
private theorem enh_lsc (hΩ : Dm Ω) {T K : ℝ} {ψ : ℝ × Sp 3 → ℝ} (hψ : Continuous ψ)
    (h0 : ∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ ψ z) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) {ρ : ℕ → ℝ → ℝ} (hρm : ∀ n, Measurable (ρ n))
    (hρ : ∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) {v : ℕ → ℝ → HH Ω}
    {v0 : ℝ → HH Ω} (hv : ∀ n, MemLp (v n) 2 (tm T)) (hv0 : MemLp v0 2 (tm T))
    (hb : ∀ n, ∫ t, ‖v n t‖ ^ 2 ∂tm T ≤ K ^ 2) (hw : WL T v v0) :
    ∃ A : ℕ → ℝ, Tendsto A atTop (𝓝 (∫ t, ⟪v0 t, enh_M Ω ψ t (v0 t)⟫ ∂tm T)) ∧
      ∀ n, A n ≤ ∫ t, ⟪v n t, enh_M Ω ψ (ρ n t) (v n t)⟫ ∂tm T := by
  have hm := fun n => enh_mem hΩ hψ (hρm n) (fun t ht => (hρ n t ht).1) hv0
  have hm' := fun n => enh_mem hΩ hψ (hρm n) (fun t ht => (hρ n t ht).1) (hv n)
  have hm0 := enh_mem hΩ hψ measurable_id (fun t ht => ht) hv0
  have hs := enh_cv hΩ hψ hη hρm hρ (fun _ => hv0) hv0 (by simp)
  have h1 := wl_strong hv hb hw hm hm0 hs
  have h2 := wl_strong (M := √(∫ t, ‖v0 t‖ ^ 2 ∂tm T)) (y := fun _ => v0) (z := v0)
    (fun _ => hv0) (fun _ => by rw [Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)])
    (fun _ _ => tendsto_const_nhds) hm hm0 hs
  refine ⟨_, (by simpa only [two_mul, id, add_sub_cancel_right] using (h1.const_mul 2).sub h2),
    fun n => ?_⟩
  rw [← two_mul, ← integral_const_mul, ← integral_sub ((wlb_int (hv n) (hm n)).const_mul _)
    (wlb_int hv0 (hm n))]
  refine integral_mono_ae (((wlb_int (hv n) (hm n)).const_mul _).sub (wlb_int hv0 (hm n)))
    (wlb_int (hv n) (hm' n)) ?_
  filter_upwards [enh_ae T] with t ht
  exact enh_low hΩ hψ h0 (hρ n t ht).1 _ _

private theorem enh_Gc {T : ℝ} {l : ℝ → VV Ω} (hl : MemLp l 2 (tm T)) (i : Fin 3) :
    MemLp (fun t => enh_G Ω i (l t)) 2 (tm T) := (enh_G Ω i).comp_memLp' hl

private theorem enh_Gb {T K : ℝ} {l : ℝ → VV Ω} (hl : MemLp l 2 (tm T))
    (hb : ∫ t, ‖l t‖ ^ 2 ∂tm T ≤ K ^ 2) (i : Fin 3) : ∫ t, ‖enh_G Ω i (l t)‖ ^ 2 ∂tm T ≤ K ^ 2 :=
  (integral_mono (wlb_sqi (enh_Gc hl i)) (wlb_sqi hl) fun _ =>
    pow_le_pow_left₀ (norm_nonneg _) (enh_G_le i _) 2).trans hb

/-- Integral of the entropy flux along trajectories. -/
private theorem enh_gJ (hΩ : Dm Ω) {T q : ℝ} {ξ : ℝ × Sp 3 → ℝ}
    (hD : ∀ i, Continuous (enh_D ξ i)) {l z : ℝ → VV Ω} {ρ : ℝ → ℝ} (hl : MemLp l 2 (tm T))
    (hz : MemLp z 2 (tm T)) (h1 : Measurable ρ) (h2 : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T) :
    Integrable (fun t => JJ Ω q (l t) (z t) (dX ξ (ρ t))) (tm T) ∧
      ∫ t, JJ Ω q (l t) (z t) (dX ξ (ρ t)) ∂tm T =
        ∑ i, (∫ t, ⟪enh_G Ω i (l t), enh_M Ω (enh_D ξ i) (ρ t) (one Ω)⟫ ∂tm T +
          2 / q * ∫ t, ⟪enh_G Ω i (z t), enh_M Ω (enh_D ξ i) (ρ t) (inc Ω (z t))⟫ ∂tm T) := by
  have hi : MemLp (fun t => inc Ω (z t)) 2 (tm T) := (inc Ω).comp_memLp' hz
  have h := enh_sum (fun i => wlb_int (enh_Gc hl i) (enh_mem hΩ (hD i) h1 h2
    (memLp_const (one Ω)))) (fun i => wlb_int (enh_Gc hz i) (enh_mem hΩ (hD i) h1 h2 hi)) (2 / q)
  have e : (fun t => JJ Ω q (l t) (z t) (dX ξ (ρ t))) =ᵐ[tm T] fun t =>
      ∑ i, (⟪enh_G Ω i (l t), enh_M Ω (enh_D ξ i) (ρ t) (one Ω)⟫ +
        2 / q * ⟪enh_G Ω i (z t), enh_M Ω (enh_D ξ i) (ρ t) (inc Ω (z t))⟫) := by
    filter_upwards [enh_ae T] with t ht
    exact enh_JJ hΩ hD (h2 t ht) _ _
  exact ⟨h.1.congr e.symm, (integral_congr_ae e).trans h.2⟩

/-- Integral of the entropy production along trajectories. -/
private theorem enh_gP (hΩ : Dm Ω) {T q : ℝ} {ξ : ℝ × Sp 3 → ℝ} (hξ : Continuous ξ)
    {l z : ℝ → VV Ω} {ρ : ℝ → ℝ} (hl : MemLp l 2 (tm T))
    (hz : MemLp z 2 (tm T)) (h1 : Measurable ρ) (h2 : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T) :
    Integrable (fun t => PP Ω q (l t) (z t) (fun x => ξ (ρ t, x))) (tm T) ∧
      ∫ t, PP Ω q (l t) (z t) (fun x => ξ (ρ t, x)) ∂tm T =
        ∑ i, (∫ t, ⟪enh_G Ω i (l t), enh_M Ω ξ (ρ t) (enh_G Ω i (l t))⟫ ∂tm T +
          4 / q ^ 2 * ∫ t, ⟪enh_G Ω i (z t), enh_M Ω ξ (ρ t) (enh_G Ω i (z t))⟫ ∂tm T) := by
  have h := enh_sum (fun i => wlb_int (enh_Gc hl i) (enh_mem hΩ hξ h1 h2 (enh_Gc hl i)))
    (fun i => wlb_int (enh_Gc hz i) (enh_mem hΩ hξ h1 h2 (enh_Gc hz i))) (4 / q ^ 2)
  have e : (fun t => PP Ω q (l t) (z t) (fun x => ξ (ρ t, x))) =ᵐ[tm T] fun t =>
      ∑ i, (⟪enh_G Ω i (l t), enh_M Ω ξ (ρ t) (enh_G Ω i (l t))⟫ +
        4 / q ^ 2 * ⟪enh_G Ω i (z t), enh_M Ω ξ (ρ t) (enh_G Ω i (z t))⟫) := by
    filter_upwards [enh_ae T] with t ht
    exact enh_PP hΩ hξ (h2 t ht) _ _
  exact ⟨h.1.congr e.symm, (integral_congr_ae e).trans h.2⟩

private theorem enl_h (hΩ : Dm Ω) {q T K : ℝ} (hT : 0 < T) (hq : 2 ≤ q) {l z : ℕ → ℝ → VV Ω}
    {l' z' : ℝ → VV Ω} (hl : ∀ n, MemLp (l n) 2 (tm T)) (hz : ∀ n, MemLp (z n) 2 (tm T))
    (hl' : MemLp l' 2 (tm T)) (hz' : MemLp z' 2 (tm T)) (hlb : ∀ n, ∫ t, ‖l n t‖ ^ 2 ∂tm T ≤ K ^ 2)
    (hzb : ∀ n, ∫ t, ‖z n t‖ ^ 2 ∂tm T ≤ K ^ 2) (hwl : WL T l l') (hwz : WL T z z')
    (hzs : Tendsto (fun n => ∫ t, ‖inc Ω (z n t) - inc Ω (z' t)‖ ^ 2 ∂tm T) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {ρ : ℕ → ℝ → ℝ} (hρm : ∀ n, Measurable (ρ n))
    (hρ : ∀ n, ∀ t ∈ Icc 0 T, ρ n t ∈ Icc 0 T ∧ |ρ n t - t| ≤ η n) {ξ : ℝ × Sp 3 → ℝ}
    (hξ : Tn Ω T ξ) :
    Tendsto (fun n => ∫ t, JJ Ω q (l n t) (z n t) (dX ξ (ρ n t)) ∂tm T) atTop
      (𝓝 (∫ t, JJ Ω q (l' t) (z' t) (dX ξ t) ∂tm T)) ∧
    (∀ a : ℝ, (∃ᶠ n in atTop, ∫ t, PP Ω q (l n t) (z n t) (fun x => ξ (ρ n t, x)) ∂tm T ≤ a) →
      ∫ t, PP Ω q (l' t) (z' t) (fun x => ξ (t, x)) ∂tm T ≤ a) ∧
    (∀ n, Integrable (fun t => JJ Ω q (l n t) (z n t) (dX ξ (ρ n t))) (tm T)) ∧
    (∀ n, Integrable (fun t => PP Ω q (l n t) (z n t) (fun x => ξ (ρ n t, x))) (tm T)) ∧
    Integrable (fun t => JJ Ω q (l' t) (z' t) (dX ξ t)) (tm T) ∧
    Integrable (fun t => PP Ω q (l' t) (z' t) (fun x => ξ (t, x))) (tm T) := by
  have _ := hT
  have _ := hq
  have hξc : Continuous ξ := hξ.1.1.continuous
  have hD : ∀ i, Continuous (enh_D ξ i) := fun i =>
    (hξ.1.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have ho : MemLp (fun _ : ℝ => one Ω) 2 (tm T) := memLp_const _
  have hρ1 := fun n t ht => (hρ n t ht).1
  have hid : ∀ t ∈ Icc 0 T, id t ∈ Icc 0 T := fun t ht => ht
  have hi : MemLp (fun t => inc Ω (z' t)) 2 (tm T) := (inc Ω).comp_memLp' hz'
  have hin : ∀ n, MemLp (fun t => inc Ω (z n t)) 2 (tm T) := fun n => (inc Ω).comp_memLp' (hz n)
  have cl := fun i => wl_clm hwl (enh_G Ω i)
  have cz := fun i => wl_clm hwz (enh_G Ω i)
  have J := fun n => enh_gJ (q := q) hΩ hD (hl n) (hz n) (hρm n) (hρ1 n)
  have P := fun n => enh_gP (q := q) hΩ hξc (hl n) (hz n) (hρm n) (hρ1 n)
  have J0 := enh_gJ (q := q) hΩ hD hl' hz' measurable_id hid
  have P0 := enh_gP (q := q) hΩ hξc hl' hz' measurable_id hid
  refine ⟨?_, fun a ha => ?_, fun n => (J n).1, fun n => (P n).1, J0.1, P0.1⟩
  · refine Tendsto.congr (fun n => (J n).2.symm) ?_
    refine Tendsto.mono_right ?_ (le_of_eq (congrArg 𝓝 J0.2.symm))
    refine tendsto_finsetSum _ fun i _ => Tendsto.add ?_ (Tendsto.const_mul _ ?_)
    · exact wl_strong (fun n => enh_Gc (hl n) i) (fun n => enh_Gb (hl n) (hlb n) i) (cl i)
        (fun n => enh_mem hΩ (hD i) (hρm n) (hρ1 n) ho) (enh_mem hΩ (hD i) measurable_id hid ho)
        (enh_cv hΩ (hD i) hη hρm hρ (fun _ => ho) ho (by simp))
    · exact wl_strong (fun n => enh_Gc (hz n) i) (fun n => enh_Gb (hz n) (hzb n) i) (cz i)
        (fun n => enh_mem hΩ (hD i) (hρm n) (hρ1 n) (hin n))
        (enh_mem hΩ (hD i) measurable_id hid hi) (enh_cv hΩ (hD i) hη hρm hρ hin hi hzs)
  · refine P0.2.trans_le ?_
    have L := fun i => enh_lsc hΩ hξc hξ.2 hη hρm hρ (fun n => enh_Gc (hl n) i)
      (enh_Gc hl' i) (fun n => enh_Gb (hl n) (hlb n) i) (cl i)
    have Z := fun i => enh_lsc hΩ hξc hξ.2 hη hρm hρ (fun n => enh_Gc (hz n) i)
      (enh_Gc hz' i) (fun n => enh_Gb (hz n) (hzb n) i) (cz i)
    choose A hA hA' using L
    choose B hB hB' using Z
    refine le_of_tendsto_of_frequently (tendsto_finsetSum _ fun i _ => (hA i).add
      ((hB i).const_mul (4 / q ^ 2))) (ha.mono fun n hn => le_trans ?_ hn)
    refine le_of_le_of_eq ?_ (P n).2.symm
    exact Finset.sum_le_sum fun i _ => add_le_add (hA' i n)
      (mul_le_mul_of_nonneg_left (hB' i n) (by positivity))

end

/-! ### The limit solves the system -/

section

variable {Ω : Set (Sp 3)} {p : Par}

local notation:max "νΩ" => 𝓛 Ω

private theorem lim_fin (hΩ : Dm Ω) : IsFiniteMeasure νΩ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩

/-- Truncation moves positive numbers towards `1`. -/
private theorem lim_log {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) :
    |Real.log (max a⁻¹ (min a r))| ≤ |Real.log r| := by
  have h1 := inv_le_one_of_one_le₀ ha
  rcases le_total r 1 with h | h
  · have h2 : r ≤ max a⁻¹ (min a r) := le_max_of_le_right (le_min (h.trans ha) le_rfl)
    rw [abs_of_nonpos (Real.log_nonpos (hr.le.trans h2) (max_le h1 ((min_le_right _ _).trans h))),
      abs_of_nonpos (Real.log_nonpos hr.le h)]
    exact neg_le_neg (Real.log_le_log hr h2)
  · have h2 : 1 ≤ max a⁻¹ (min a r) := le_max_of_le_right (le_min ha h)
    rw [abs_of_nonneg (Real.log_nonneg h2), abs_of_nonneg (Real.log_nonneg h)]
    exact Real.log_le_log (by linarith) (max_le (h1.trans h) (min_le_right _ _))

/-- Truncated initial temperatures. -/
private theorem lim_dat (hΩ : Dm Ω) {θ0 : Sp 3 → ℝ} (hθ : ∀ᵐ x ∂νΩ, 0 < θ0 x)
    (hθ1 : Integrable θ0 νΩ) (hθl : Integrable (fun x => Real.log (θ0 x)) νΩ) :
    ∃ (E : ℝ) (Θ0 : ℕ → HH Ω), (∀ n, Pb Ω (Θ0 n) ∧ ∫ x in Ω, Θ0 n x ≤ E ∧
      -E ≤ ∫ x in Ω, Real.log (Θ0 n x) ∧ Integrable (fun x => Real.log (Θ0 n x)) νΩ) ∧
      ∀ (f : Sp 3 → ℝ) (C : ℝ), AEStronglyMeasurable f νΩ → (∀ᵐ x ∂νΩ, |f x| ≤ C) →
        Tendsto (fun n => ∫ x in Ω, Real.log (Θ0 n x) * f x) atTop
          (𝓝 (∫ x in Ω, Real.log (θ0 x) * f x)) := by
  have hf := lim_fin hΩ
  have a1 (n : ℕ) : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set k : ℕ → ℝ → ℝ := fun n r => max ((n : ℝ) + 1)⁻¹ (min (n + 1) r) with hk
  have k1 (n : ℕ) (r : ℝ) : ((n : ℝ) + 1)⁻¹ ≤ k n r ∧ k n r ≤ n + 1 :=
    ⟨le_max_left _ _, max_le ((inv_le_one_of_one_le₀ (a1 n)).trans (a1 n)) (min_le_left _ _)⟩
  have km n : AEStronglyMeasurable (fun x => k n (θ0 x)) νΩ :=
    (by simp only [hk]; fun_prop : Continuous (k n)).comp_aestronglyMeasurable hθ1.1
  have kL n : MemLp (fun x => k n (θ0 x)) 2 νΩ := .of_bound (km n) (n + 1) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (le_trans (by positivity) (k1 n _).1)]
    exact (k1 n _).2)
  have ke n := mk_ae (kL n)
  have kl n : Integrable (fun x => Real.log (k n (θ0 x))) νΩ :=
    hθl.mono (Real.measurable_log.comp_aemeasurable (km n).aemeasurable).aestronglyMeasurable
      (hθ.mono fun x hx => lim_log (a1 n) hx)
  have kle n : (fun x => Real.log (k n (θ0 x))) =ᵐ[νΩ]
      fun x => Real.log ((mk Ω fun x => k n (θ0 x)) x) := (ke n).mono fun x hx => by simp only [hx]
  refine ⟨max (∫ x in Ω, (θ0 x + 1)) (∫ x in Ω, |Real.log (θ0 x)|),
    fun n => mk Ω fun x => k n (θ0 x), fun n => ⟨⟨_, _, inv_pos.2 (one_pos.trans_le (a1 n)),
      (ke n).mono fun x hx => by rw [hx]; exact k1 n _⟩, ?_, ?_, (kl n).congr (kle n)⟩,
    fun f C hfm hfC => ?_⟩
  · rw [integral_congr_ae (ke n)]
    exact (integral_mono_ae ((kL n).integrable (by norm_num)) (hθ1.add (integrable_const 1))
      (hθ.mono fun x hx => (max_le (by linarith [inv_le_one_of_one_le₀ (a1 n)])
        (by linarith [min_le_right ((n : ℝ) + 1) (θ0 x)]) : k n (θ0 x) ≤ θ0 x + 1))).trans
          (le_max_left _ _)
  · refine (neg_le_neg (le_max_right _ _)).trans ?_
    rw [← integral_congr_ae (kle n), ← integral_neg]
    exact integral_mono_ae hθl.abs.neg (kl n) (hθ.mono fun x hx =>
      (neg_le_neg (lim_log (a1 n) hx)).trans (neg_abs_le _))
  · refine tendsto_integral_of_dominated_convergence (fun x => |Real.log (θ0 x)| * C)
      (fun n => ((kl n).congr (kle n)).1.mul hfm) (hθl.abs.mul_const C) (fun n => ?_) ?_
    · filter_upwards [hθ, hfC, ke n] with x h1 h2 h3
      rw [norm_mul, h3]
      exact mul_le_mul (lim_log (a1 n) h1) h2 (norm_nonneg _) (abs_nonneg _)
    · filter_upwards [hθ, ae_all_iff.2 ke] with x hx h1
      refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (max (θ0 x) (θ0 x)⁻¹)
      obtain ⟨h2, h3⟩ := max_lt_iff.1 hN
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [h1, hk]
      simp only
      rw [min_eq_right (by linarith), max_eq_right (inv_le_of_inv_le₀ hx (by linarith))]

/-- The initial energy is bounded uniformly. -/
private theorem lim_E (hΩ : Dm Ω) {c : ℝ} {b Bh : ℕ → ℝ → ℝ} (hb : ∀ n, Rg p c (b n) (Bh n))
    (φ0 : VV Ω) (hF : Integrable (fun x => p.F (inc Ω φ0 x)) νΩ) :
    ∃ E, ∀ n, Eph p Ω c (Bh n) φ0 ≤ E := by
  have hf := lim_fin hΩ
  exact ⟨_, fun n => add_le_add_right (integral_mono_of_nonneg (.of_forall fun x => (hb n).pos _)
    (hF.add (((integrable_const 1).add (Lp.memLp (inc Ω φ0)).integrable_sq).const_mul c))
    (.of_forall fun x => (hb n).up _)) _⟩

/-- Fatou's lemma for superpositions with a strongly convergent sequence. -/
private theorem lim_fat {K : ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hl : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => g n (x n)) atTop (𝓝 (G y))) {u : ℕ → HH Ω} {u0 : HH Ω}
    (h : Tendsto u atTop (𝓝 u0)) (h0 : ∀ n r, 0 ≤ g n r)
    (hf : ∀ n, Integrable (fun x => g n (u n x)) νΩ) (hK : ∀ n, ∫ x in Ω, g n (u n x) ≤ K) :
    Integrable (fun x => G (u0 x)) νΩ ∧ ∫ x in Ω, G (u0 x) ≤ K := by
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  replace h1 := h1.mono fun x hx => eql_sub hl hns _ _ hx
  have hg := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf (ns n)).1) h1
  have hg0 : ∀ᵐ x ∂νΩ, 0 ≤ G (u0 x) := h1.mono fun x hx => ge_of_tendsto' hx fun n => h0 _ _
  have h2 : ∫⁻ x in Ω, ofReal (G (u0 x)) ≤ ofReal K := by
    rw [lintegral_congr_ae (h1.mono fun x hx =>
      ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm)]
    refine (lintegral_liminf_le' fun n => (hf (ns n)).1.aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hf _) (.of_forall fun x => h0 _ _)]
    exact ENNReal.ofReal_le_ofReal (hK _)
  refine ⟨⟨hg, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hg0]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hg0 hg]
    exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg fun x => h0 0 _).trans (hK 0)) h2

/-- Limit of the potential energy. -/
private theorem lim_F (hΩ : Dm Ω) {c K : ℝ} {b Bh : ℕ → ℝ → ℝ}
    (hb : ∀ n, Rg p c (b n) (Bh n)) (hBl : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => Bh n (x n)) atTop (𝓝 (p.F y - p.F 0 + p.lam / 2 * y ^ 2)))
    {u : ℕ → HH Ω} {u0 : HH Ω} (h : Tendsto u atTop (𝓝 u0))
    (hK : ∀ n, ∫ x in Ω, Wp p c (Bh n) (u n x) ≤ K) :
    Integrable (fun x => p.F (u0 x)) νΩ ∧
      ∫ x in Ω, p.F (u0 x) ≤ K + (νΩ).real univ * (p.F 0 - c) := by
  have hf := lim_fin hΩ
  obtain ⟨h2, h3⟩ := lim_fat (g := fun n => Wp p c (Bh n)) (G := fun r => p.F r - (p.F 0 - c))
    (fun x y hx => by
      have e : p.F y - (p.F 0 - c) = p.F y - p.F 0 + p.lam / 2 * y ^ 2 - p.lam / 2 * y ^ 2 + c := by
        ring
      rw [e]
      exact ((hBl x y hx).sub ((hx.pow 2).const_mul (p.lam / 2))).add_const c) h
    (fun n => (hb n).pos) (fun n => by
      obtain ⟨L, hL⟩ := (hb n).lip
      have hu := (Lp.memLp (u n)).integrable_sq
      have h2 : Integrable (fun x => Bh n (u n x)) νΩ := by
        refine (hu.const_mul (L : ℝ)).mono' ((continuous_iff_continuousAt.2 fun r =>
          ((hb n).dB r).continuousAt).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
          (.of_forall fun x => ?_)
        have h2 := (convex_uIcc 0 (u n x)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Bh n)
          (C := L * |u n x|) (fun y _ => ((hb n).dB y).hasDerivWithinAt) (fun y hy => by
            have h3 := hL.norm_sub_le y 0
            rw [(hb n).z, sub_zero, sub_zero] at h3
            exact h3.trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy)
              L.2)) left_mem_uIcc right_mem_uIcc
        rwa [(hb n).zB, sub_zero, sub_zero, mul_assoc, Real.norm_eq_abs (u n x), abs_mul_abs_self,
          ← pow_two] at h2
      exact (h2.sub (hu.const_mul (p.lam / 2))).add (integrable_const c)) hK
  have h4 : Integrable (fun x => p.F (u0 x)) νΩ :=
    (h2.add (integrable_const (p.F 0 - c))).congr (.of_forall fun x => by simp)
  rw [integral_sub h4 (integrable_const _), integral_const, smul_eq_mul] at h3
  exact ⟨h4, by linarith⟩

/-- Pointwise bounds pass to weak limits. -/
private theorem lim_box (hΩ : Dm Ω) {K : ℝ} {u : ℕ → HH Ω} {u0 : HH Ω}
    (h : ∀ w : HH Ω, Tendsto (fun n => ⟪u n, w⟫) atTop (𝓝 ⟪u0, w⟫))
    (hb : ∀ n, ∀ᵐ x ∂νΩ, 0 ≤ u n x ∧ u n x ≤ K) : ∀ᵐ x ∂νΩ, |u0 x| ≤ K := by
  have hf := lim_fin hΩ
  have hi (v : HH Ω) : Integrable v νΩ := (Lp.memLp v).integrable (by norm_num)
  have h1 S (hS : MeasurableSet S) : Tendsto (fun n => ∫ x in S, u n x ∂νΩ) atTop
      (𝓝 (∫ x in S, u0 x ∂νΩ)) := by
    have e (v : HH Ω) : ∫ x in S, v x ∂νΩ =
        ⟪v, indicatorConstLp 2 hS (measure_ne_top _ S) (1 : ℝ)⟫ := by
      rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    simp only [e]
    exact h _
  filter_upwards [ae_nonneg_of_forall_setIntegral_nonneg (hi u0) fun S hS _ =>
      ge_of_tendsto' (h1 S hS) fun n => integral_nonneg_of_ae
        (ae_restrict_of_ae ((hb n).mono fun x hx => hx.1)),
    ae_le_of_forall_setIntegral_le (hi u0) (integrable_const K) fun S hS _ =>
      le_of_tendsto' (h1 S hS) fun n => integral_mono_ae (hi _).integrableOn
        (integrable_const K).integrableOn (ae_restrict_of_ae ((hb n).mono fun x hx => hx.2))]
    with x h4 h5
  rwa [abs_of_nonneg h4]

/-- Bounds of continuous functions on the closed cylinder. -/
private theorem lim_bd (hΩ : Dm Ω) (T : ℝ) {f : ℝ × Sp 3 → ℝ} (hf : Continuous f) : ∃ C : ℝ,
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂νΩ, |f (t, x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩ.2.1.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ closure Ω) hf.continuousOn
  exact ⟨C, fun t ht => (ae_restrict_mem hΩ.1.measurableSet).mono fun x hx =>
    hC (t, x) ⟨ht, subset_closure hx⟩⟩

/-- Slices of continuous functions. -/
private theorem lim_w (hΩ : Dm Ω) (T : ℝ) {f : ℝ × Sp 3 → ℝ} (hf : Continuous f) :
    (∀ t ∈ Icc 0 T, (mk Ω fun x => f (t, x)) =ᵐ[νΩ] fun x => f (t, x)) ∧
    MemLp (fun t => mk Ω fun x => f (t, x)) 2 (tm T) := by
  have hm := lim_fin hΩ
  have := msc_fact
  obtain ⟨C, hC⟩ := lim_bd hΩ T hf
  have h1 : ∀ t ∈ Icc 0 T, (mk Ω fun x => f (t, x)) =ᵐ[νΩ] fun x => f (t, x) := fun t ht =>
    mk_ae (.of_bound (hf.comp (Continuous.prodMk_right t)).aestronglyMeasurable C (hC t ht))
  refine ⟨h1, .of_bound (msc_mk_aesm (f := fun t x => f (t, x)) hf.aestronglyMeasurable)
    ((νΩ).real univ ^ (2 : ℝ≥0∞).toReal⁻¹ * |C|) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine Lp.norm_le_of_ae_bound (abs_nonneg C) ?_
  filter_upwards [h1 t (Ioo_subset_Icc_self ht), hC t (Ioo_subset_Icc_self ht)] with x h2 h3
  exact h2 ▸ h3.trans (le_abs_self C)

private theorem lim_X (hΩ : Dm Ω) {T K : ℝ} {R : ℕ → HH Ω →L[ℝ] HH Ω}
    (hRn : ∀ n u, ‖R n u‖ ≤ ‖u‖) (hRl : ∀ u, Tendsto (fun n => R n u) atTop (𝓝 u))
    {a g : ℕ → ℝ → HH Ω} {a0 g0 : ℝ → HH Ω} (ha : ∀ n, MemLp (a n) 2 (tm T))
    (ha0 : MemLp a0 2 (tm T))
    (hs : Tendsto (fun n => ∫ t, ‖a n t - a0 t‖ ^ 2 ∂tm T) atTop (𝓝 0))
    (hg : ∀ n, MemLp (g n) 2 (tm T)) (hg0 : MemLp g0 2 (tm T))
    (hgb : ∀ n, ∀ t ∈ Icc 0 T, ‖g n t‖ ≤ K)
    (hgl : ∀ t ∈ Icc 0 T, Tendsto (fun n => g n t) atTop (𝓝 (g0 t)))
    {f : ℝ × Sp 3 → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ t, -(∫ x in Ω, (a n t x + R n (g n t) x) * f (t, x)) ∂tm T) atTop
      (𝓝 (∫ t, -(∫ x in Ω, (a0 t x + g0 t x) * f (t, x)) ∂tm T)) ∧
    (∀ n, Integrable (fun t => -(∫ x in Ω, (a n t x + R n (g n t) x) * f (t, x))) (tm T)) ∧
    Integrable (fun t => -(∫ x in Ω, (a0 t x + g0 t x) * f (t, x))) (tm T) := by
  have hio : ∀ᵐ t ∂tm T, t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => Ioo_subset_Icc_self ht
  obtain ⟨w2, w3⟩ := lim_w hΩ T hf
  set w : ℝ → HH Ω := fun t => mk Ω fun x => f (t, x) with hw
  have hRg n : MemLp (fun t => R n (g n t)) 2 (tm T) := (R n).comp_memLp' (hg n)
  have i1 : ∀ {u v : ℝ → HH Ω}, MemLp u 2 (tm T) → MemLp v 2 (tm T) →
      Integrable (fun t => -(∫ x in Ω, (u t x + v t x) * f (t, x))) (tm T) ∧
      ∫ t, -(∫ x in Ω, (u t x + v t x) * f (t, x)) ∂tm T =
        -((∫ t, ⟪u t, w t⟫ ∂tm T) + ∫ t, ⟪v t, w t⟫ ∂tm T) := fun {u v} hu hv => by
    have e : (fun t => -(∫ x in Ω, (u t x + v t x) * f (t, x))) =ᵐ[tm T]
        fun t => -(⟪u t, w t⟫ + ⟪v t, w t⟫) := by
      filter_upwards [hio] with t ht
      rw [← inner_add_left, hh_inner]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [w2 t ht, Lp.coeFn_add (u t) (v t)] with x h1 h2
      rw [h1, h2, Pi.add_apply]
    refine ⟨((wlb_int hu w3).add (wlb_int hv w3)).neg.congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_neg, integral_add (wlb_int hu w3) (wlb_int hv w3)]
  have hRs : Tendsto (fun n => ∫ t, ‖R n (g n t) - g0 t‖ ^ 2 ∂tm T) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := tm T)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (K + K) ^ 2)
      (fun n => (wlb_sqi ((hRg n).sub hg0)).1) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hio] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        ((hRn n _).trans (hgb n t ht)) (le_of_tendsto' (hgl t ht).norm fun n => hgb n t ht))) 2
    · filter_upwards [hio] with t ht
      have h4 := (squeeze_zero_norm (fun n => hRn n (g n t - g0 t))
        (tendsto_iff_norm_sub_tendsto_zero.1 (hgl t ht))).add (hRl (g0 t))
      simp only [map_sub, sub_add_cancel, zero_add] at h4
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h4).pow 2
  refine ⟨?_, fun n => (i1 (ha n) (hRg n)).1, (i1 ha0 hg0).1⟩
  rw [(i1 ha0 hg0).2]
  exact ((strong_wl ha ha0 hs w w3).add (strong_wl hRg hg0 hRs w w3)).neg.congr
    fun n => (i1 (ha n) (hRg n)).2.symm

/-- Integrability of weighted sources. -/
private theorem lim_D (hΩ : Dm Ω) {T : ℝ} {μ : ℝ → VV Ω} {y : ℝ → HH Ω} (hμ : MemLp μ 2 (tm T))
    (hy : MemLp y 2 (tm T)) {H : ℝ × ℝ → ℝ} (hH : Measurable H) {G : ℝ → Sp 3 → ℝ}
    (hG : ∀ t, G t =ᵐ[νΩ] fun x => H (∑ i, gr Ω (μ t) i x ^ 2, y t x))
    (h0 : ∀ᵐ t ∂tm T, ∀ᵐ x ∂νΩ, 0 ≤ G t x) (h1 : ∀ᵐ t ∂tm T, Integrable (G t) νΩ)
    (h2 : Integrable (fun t => ∫ x in Ω, G t x) (tm T)) {ξ : ℝ × Sp 3 → ℝ} (hξ : Continuous ξ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρ' : ∀ t ∈ Icc 0 T, ρ t ∈ Icc 0 T) :
    Integrable (fun t => ∫ x in Ω, G t x * ξ (ρ t, x)) (tm T) := by
  have hm := lim_fin hΩ
  obtain ⟨C, hC⟩ := lim_bd hΩ T hξ
  choose f1 m1 e1 using fun i : Fin 3 => lift_c hΩ.2.1 hΩ.1.measurableSet
    (((PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i : KK Ω →L[ℝ] HH Ω).comp
      (gr Ω)).comp_memLp' hμ).aestronglyMeasurable
  obtain ⟨f2, m2, e2⟩ := lift_c hΩ.2.1 hΩ.1.measurableSet hy.aestronglyMeasurable
  rw [msc_prod] at m2
  simp only [msc_prod] at m1
  have m3 := ((hH.comp_aemeasurable ((Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    (m1 i).aemeasurable.pow_const 2).prodMk m2.aemeasurable)).mul (hξ.measurable.comp
      ((hρ.comp measurable_fst).prodMk measurable_snd)).aemeasurable).aestronglyMeasurable
  refine (h2.mul_const C).mono' (m3.integral_prod_right'.congr (.of_forall fun t =>
    integral_congr_ae ?_)) ?_
  · filter_upwards [hG t, ae_all_iff.2 fun i => e1 i t, e2 t] with x h3 h4 h5
    have h6 : ∑ i, f1 i t x ^ 2 = ∑ i, gr Ω (μ t) i x ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [h4 i]; rfl
    change H (∑ i, f1 i t x ^ 2, f2 t x) * ξ (ρ t, x) = G t x * ξ (ρ t, x)
    rw [h3, h6, h5]
  · filter_upwards [h0, h1, ae_restrict_mem measurableSet_Ioo] with t h3 h4 ht
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (h4.mul_const C) ?_
    filter_upwards [h3, hC _ (hρ' t (Ioo_subset_Icc_self ht))] with x h5 h6
    rw [norm_mul, Real.norm_of_nonneg h5]
    exact mul_le_mul_of_nonneg_left h6 h5

private theorem lim_fe (hΩ : Dm Ω) {ε : ℝ} (hε : 0 < ε) (μ : VV Ω) : fe Ω ε μ =ᵐ[νΩ]
    fun x => (∑ i, gr Ω μ i x ^ 2) / (1 + ε * ∑ i, gr Ω μ i x ^ 2) := by
  have hf := lim_fin hΩ
  have hm : AEMeasurable (fun x => ∑ i, gr Ω μ i x ^ 2) νΩ :=
    Finset.aemeasurable_fun_sum _ fun i _ => (Lp.aestronglyMeasurable _).aemeasurable.pow_const 2
  refine mk_ae (.of_bound (hm.div ((hm.const_mul ε).const_add 1)).aestronglyMeasurable ε⁻¹
    (.of_forall fun x => ?_))
  have h0 : 0 ≤ ∑ i, gr Ω μ i x ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_add,
    inv_mul_cancel_left₀ hε.ne']
  linarith [inv_pos.2 hε]

private theorem lim_spl {ν : Measure ℝ} {a b c d : ℝ → ℝ} (ha : Integrable a ν)
    (hb : Integrable b ν) (hc : Integrable c ν) (hd : Integrable d ν) :
    ∫ t, (a t + b t - c t - d t) ∂ν =
      (∫ t, a t ∂ν) + (∫ t, b t ∂ν) - (∫ t, c t ∂ν) - ∫ t, d t ∂ν := by
  have h1 : Integrable (fun t => a t + b t) ν := ha.add hb
  have h2 : Integrable (fun t => a t + b t - c t) ν := h1.sub hc
  rw [integral_sub h2 hd, integral_sub h1 hc, integral_add ha hb]

/-- Passage to the limit in an inequality with two lower semicontinuous terms. -/
private theorem lim_comb {L X J P D : ℕ → ℝ} {L0 X0 J0 P0 D0 : ℝ} (hL : Tendsto L atTop (𝓝 L0))
    (hX : Tendsto X atTop (𝓝 X0)) (hJ : Tendsto J atTop (𝓝 J0))
    (hP : ∀ a, (∃ᶠ n in atTop, P n ≤ a) → P0 ≤ a) (hD : ∀ a, (∃ᶠ n in atTop, D n ≤ a) → D0 ≤ a)
    (h : ∀ n, L n ≤ X n + J n - P n - D n) : L0 ≤ X0 + J0 - P0 - D0 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have e1 : ∀ᶠ n in atTop, P0 - δ / 2 < P n := by
    by_contra h1
    linarith [hP _ ((not_eventually.1 h1).mono fun n => not_lt.1)]
  have e2 := (hL.sub (hX.add hJ)).eventually_const_lt
    (show L0 - (X0 + J0) - δ / 2 < _ by linarith)
  have := hD (X0 + J0 - P0 - L0 + δ) ((e1.and e2).frequently.mono fun n hn => by
    linarith [h n, hn.1, hn.2])
  linarith

set_option maxHeartbeats 1000000 in
-- the proof combines the limits of all equations and of the entropy inequality
private theorem lim_ex (hΩ : Dm Ω) (hp : Asm p) {T : ℝ} (hT : 0 < T) (φ0 : VV Ω) (θ0 : Sp 3 → ℝ)
    (σ0 : HH Ω) (hF : Integrable (fun x => p.F (inc Ω φ0 x)) (𝓛 Ω))
    (hθ : ∀ᵐ x ∂𝓛 Ω, 0 < θ0 x) (hθ1 : Integrable θ0 (𝓛 Ω))
    (hθl : Integrable (fun x => Real.log (θ0 x)) (𝓛 Ω))
    (hσ : ∀ᵐ x ∂𝓛 Ω, 0 ≤ σ0 x ∧ σ0 x ≤ 1) :
    ∃ φ μ θ l z σ s, Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s := by
  obtain ⟨c, hc, b, Bh, hb, hbl⟩ := rg_ex hp
  obtain ⟨R, Rv, M, hR, hRl⟩ := sm_ex hΩ
  obtain ⟨E1, hE1⟩ := lim_E hΩ hb φ0 hF
  obtain ⟨E2, Θ0, hΘ, hΘl⟩ := lim_dat hΩ hθ hθ1 hθl
  obtain ⟨K, -, hK⟩ := apx hΩ hp hc hT (max (E1 + E2) E2)
  have hη (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose ρm ρ φ φm μ θ l z σ s sm Θ ϑ hA using fun n : ℕ =>
    hK (b n) (Bh n) (R n) (Rv n) (M n) (1 / (n + 1)) (1 / (n + 1)) (hb n) (hR n) (hη n) (hη n) φ0
      (Θ0 n) σ0 (hΘ n).1 hσ ((add_le_add (hE1 n) (hΘ n).2.1).trans (le_max_left _ _))
      ((neg_le_neg (le_max_right _ _)).trans (hΘ n).2.2.1)
  obtain ⟨κ, hκ, φ', μ', θ', l', z', σ', s', hC⟩ := cpa hΩ hp hT hc hR hRl
    (fun n => ⟨hη n, le_rfl⟩) hA
  replace hA := fun n => hA (κ n)
  have hκ' := hκ.tendsto_atTop
  have hη' : Tendsto (fun n => (1 : ℝ) / (κ n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ'
  replace hRl := fun u => (hRl u).comp hκ'
  have hf := lim_fin hΩ
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hio : ∀ᵐ t ∂tm T, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hni (v : VV Ω) : ‖inc Ω v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [vv_nsq v, sq_nonneg ‖gr Ω v‖]
  have hcm : ∀ {y : ℝ → VV Ω}, MemLp y 2 (tm T) → MemLp (fun t => inc Ω (y t)) 2 (tm T) :=
    fun h => (inc Ω).comp_memLp' h
  have hcb : ∀ {y : ℝ → VV Ω}, MemLp y 2 (tm T) → ∫ t, ‖y t‖ ^ 2 ∂tm T ≤ K ^ 2 →
      ∫ t, ‖inc Ω (y t)‖ ^ 2 ∂tm T ≤ K ^ 2 := fun h h' =>
    (integral_mono (wlb_sqi (hcm h)) (wlb_sqi h) fun t => hni _).trans h'
  have hθe n t (ht : t ∈ Ioo 0 T) := ((hA n).θl t ht).mono fun x hx => hx.1
  have hze n := hio.mono fun t ht => ((hA n).θl t ht).mono fun x hx => hx.2
  have hid : ∀ {f : ℝ → ℝ} {y : ℕ → ℝ → VV Ω} {y0 : ℝ → VV Ω}, Continuous f →
      (∀ n, MemLp (y n) 2 (tm T)) → MemLp y0 2 (tm T) → (∀ n, ∫ t, ‖y n t‖ ^ 2 ∂tm T ≤ K ^ 2) →
      WL T y y0 → (∀ n, ∀ᵐ t ∂tm T, ∀ᵐ x ∂νΩ, inc Ω (y n t) x = f (inc Ω (l (κ n) t) x)) →
      ∀ᵐ t ∂tm T, ∀ᵐ x ∂νΩ, inc Ω (y0 t) x = f (inc Ω (l' t) x) :=
    fun {f y y0} hf hy hy0 hb hw he => idn hΩ (g := fun _ => f) (K := K) (fun _ => hf) hf
      (fun x y h => (hf.tendsto y).comp h) (fun n => hcm (hA n).ml) (hcm hC.ml) hC.lt
      (fun n => hcm (hy n)) (hcm hy0) (fun n => hcb (hy n) (hb n)) (wl_clm hw (inc Ω)) he
  have hθl' := hid Real.continuous_exp (fun n => (hA n).mθ) hC.mθ (fun n => (hA n).θb) hC.wθ
    fun n => hio.mono (hθe n)
  have hzl := hid (f := fun r => Real.exp (p.q / 2 * r)) (by fun_prop) (fun n => (hA n).mz) hC.mz
    (fun n => (hA n).zb) hC.wz hze
  have hθi n t (ht : t ∈ Ioo 0 T) :=
    ((Lp.memLp (inc Ω (θ (κ n) t))).integrable (by norm_num)).congr (hθe n t ht)
  have hθK n t (ht : t ∈ Ioo 0 T) := (integral_congr_ae (hθe n t ht)).symm.trans_le ((hA n).θ1 t ht)
  have hzs := zst hΩ hp.q2 hT (K := K) (fun n => (hA n).ml) hC.ml (fun n => (hA n).mz) hC.mz hC.lt
    (fun n => (hA n).zb) hze hzl fun n => hio.mono fun t ht => ⟨hθi n t ht, hθK n t ht⟩
  obtain ⟨t1, t2⟩ := eql_t hΩ hp hT hη' hA hC
  obtain ⟨m1, m2⟩ := eql_m hΩ hp hT (fun n => hb (κ n))
    (eql_sub (fun x y h => (hbl x y h).1) hκ) (fun n => hR (κ n)) hRl hη' hA hC
  obtain ⟨⟨d1, d2⟩, d3⟩ := enl_d hΩ hT (K := K) hη' (fun n => hη (κ n)) hη' (fun n => (hA n).mμ)
    (fun n => (hA n).ml) (fun n => (hA n).mΘ.1) hC.mμ hC.ml (fun n => (hA n).μb) hC.wμ hC.lt
    hθe (fun n => (hA n).Θθ) (fun n => (hA n).pr)
  refine ⟨φ', μ', θ', l', z', σ', s', hC.mφ, hC.mμ, hC.mθ, hC.ml, hC.mz, hC.mσ, hC.ms,
    ⟨max K (K + (νΩ).real univ * (p.F 0 - c)), fun t ht => ?_⟩, ?_, t1, m1, m2, ?_, ⟨K, ?_⟩, hC.sσ,
    ?_, ⟨K, fun t ht => ?_⟩, t2, ⟨d1, d2⟩, fun ξ hξ => ?_⟩
  · obtain ⟨f1, f2⟩ := lim_F hΩ (fun n => hb (κ n)) (eql_sub (fun x y h => (hbl x y h).2) hκ)
      (hC.φc t ht) fun n => (hA n).Wb t ht
    exact ⟨(hC.φb t ht).trans (le_max_left _ _), f1, f2.trans (le_max_right _ _)⟩
  · refine inc_inj hΩ.1 (tendsto_nhds_unique (hC.φc 0 h0) ?_)
    simp only [(hA _).φi]
    exact tendsto_const_nhds
  · filter_upwards [hθl', hzl] with t h1 h2
    exact h1.and h2
  · filter_upwards [hio, hC.lt, hθl'] with t ht h1 h2
    rw [integral_congr_ae h2]
    exact (lim_fat (g := fun _ => Real.exp) (fun x y h => (Real.continuous_exp.tendsto y).comp h) h1
      (fun _ r => (Real.exp_pos r).le) (fun n => hθi n t ht) fun n => hθK n t ht).2
  · refine ext_inner_right ℝ fun w => tendsto_nhds_unique (hC.sc 0 h0 w) ?_
    simp only [(hA _).si]
    exact tendsto_const_nhds
  · exact lim_box hΩ (hC.sc t ht) fun n => ((hA n).sb t ht).mono fun x hx => hx.1
  have hξc : Continuous ξ := hξ.1.1.continuous
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := enl_h hΩ hT hp.q2 (K := K) (fun n => (hA n).ml)
    (fun n => (hA n).mz) hC.ml hC.mz (fun n => (hA n).lb) (fun n => (hA n).zb) hC.wl hC.wz hzs hη'
    (fun n => (hA n).ρmon.2.measurable) (fun n => (hA n).ρm1) hξ
  have hdT : Continuous fun z : ℝ × Sp 3 => dT ξ z.1 z.2 :=
    (hξ.1.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨x1, x2, x3⟩ := lim_X hΩ (K := K) (R := fun n => R (κ n)) (fun n => (hR (κ n)).nrm) hRl
    (fun n => hcm (hA n).ml) (hcm hC.ml) hC.lc (fun n => hcm (hA n).mφ.2) (hcm hC.mφ)
    (fun n t ht => (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hni _)
      |>.trans ((hA n).φb t ht).2.1) hC.φmc hdT
  have dn n := lim_D hΩ (hA n).mμ (hA n).mΘ.1 (H := fun z => z.1 / (1 + 1 / (κ n + 1) * z.1) / z.2)
    (G := fun t x => fe Ω (1 / (κ n + 1)) (μ (κ n) t) x / Θ (κ n) t x) (by fun_prop)
    (fun t => (lim_fe hΩ (hη (κ n)) (μ (κ n) t)).mono fun x hx => by change _ / _ = _; rw [hx])
    (hio.mono fun t ht => by
      filter_upwards [lim_fe hΩ (hη (κ n)) (μ (κ n) t), (hA n).Θθ t ht] with x h1 h2
      have h3 := h2.1
      rw [h1]
      positivity) (hio.mono (hA n).pr.2.1) (hA n).pr.1 hξc (hA n).ρmon.1.measurable
    fun t ht => ((hA n).ρ1 t ht).1
  have d0 := lim_D hΩ hC.mμ (hcm hC.ml) (H := fun z => Real.exp (-z.2) * z.1)
    (G := fun t x => Real.exp (-inc Ω (l' t) x) * ∑ i, gr Ω (μ' t) i x ^ 2) (by fun_prop)
    (fun t => .rfl) (.of_forall fun t => .of_forall fun x => by positivity) d1 d2 hξc
    measurable_id fun t ht => ht
  have hL : Tendsto (fun n => ∫ x in Ω, (Real.log (Θ0 (κ n) x) + R (κ n) (inc Ω φ0) x) * ξ (0, x))
      atTop (𝓝 (∫ x in Ω, (Real.log (θ0 x) + inc Ω φ0 x) * ξ (0, x))) := by
    obtain ⟨C, w1⟩ := lim_bd hΩ T hξc
    have hm : AEStronglyMeasurable (fun x => ξ (0, x)) νΩ :=
      (hξc.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    have e (k : Sp 3 → ℝ) (u : HH Ω) (hk : Integrable k νΩ) :
        ∫ x in Ω, (k x + u x) * ξ (0, x) = (∫ x in Ω, k x * ξ (0, x)) +
          ⟪u, mk Ω fun x => ξ (0, x)⟫ := by
      have h1 : ∫ x in Ω, u x * (mk Ω fun x => ξ (0, x)) x = ∫ x in Ω, u x * ξ (0, x) :=
        integral_congr_ae (((lim_w hΩ T hξc).1 0 h0).mono fun x hx => by simp only [hx])
      rw [hh_inner, h1, ← integral_add (hk.mul_bdd hm (w1 0 h0))
        (((Lp.memLp u).integrable (by norm_num)).mul_bdd hm (w1 0 h0))]
      simp only [add_mul]
    simp only [e _ _ (hΘ _).2.2.2, e _ _ hθl]
    exact ((hΘl _ C hm (w1 0 h0)).comp hκ').add ((hRl _).inner tendsto_const_nhds)
  exact (lim_comb hL x1 j1 j2 (d3 ξ _ hξc hξ.2 (fun n => (hA n).ρmon.1.measurable)
    fun n => (hA n).ρ1) fun n => ((hA n).ent ξ hξ).trans_eq
      (lim_spl (x2 n) (j3 n) (j4 n) (dn n))).trans_eq (lim_spl x3 j5 j6 d0).symm

end

/-! ### Continuity of the energy -/

section

/-- Fatou's lemma for real functions with integrable majorants. -/
private lemma chr_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ}
    {f0 : X → ℝ} {Q : ℝ} (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hfg : ∀ n, ∀ᵐ x ∂μ, f n x ≤ g n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f0 x)))
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hQ : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 Q)) (hf0 : Integrable f0 μ) :
    ∫ x, f0 x ∂μ ≤ Q := by
  have h1 : ∀ᵐ x ∂μ, 0 ≤ f0 x := by
    filter_upwards [hl, ae_all_iff.2 h0] with x h1 h2 using ge_of_tendsto' h1 h2
  have hQ0 : 0 ≤ Q := ge_of_tendsto' hQ fun n => integral_nonneg_of_ae (by
    filter_upwards [h0 n, hfg n] with x h1 h2 using h1.trans h2)
  rw [← ENNReal.ofReal_le_ofReal_iff hQ0, ofReal_integral_eq_lintegral_ofReal hf0 h1]
  calc ∫⁻ x, ofReal (f0 x) ∂μ
      = ∫⁻ x, liminf (fun n => ofReal (f n x)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hl] with x hx using ((ENNReal.tendsto_ofReal hx).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hf n).aemeasurable.ennreal_ofReal
    _ ≤ liminf (fun n => ofReal (∫ x, g n x ∂μ)) atTop := by
        refine liminf_le_liminf (.of_forall fun n => ?_)
        rw [ofReal_integral_eq_lintegral_ofReal (hg n) (by
          filter_upwards [h0 n, hfg n] with x h1 h2 using h1.trans h2)]
        exact lintegral_mono_ae ((hfg n).mono fun x hx => ENNReal.ofReal_le_ofReal hx)
    _ = ofReal Q := (ENNReal.tendsto_ofReal hQ).liminf_eq

/-- Local integrability in terms of interval integrals. -/
private lemma chr_ii {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : LocallyIntegrable g volume) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- Mean values of difference quotients. -/
private lemma chr_shift {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {a b : ℝ}
    (ha : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g a) a)
    (hb : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g b) b) {h : ℕ → ℝ}
    (h0 : ∀ n, h n ≠ 0) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in a..b, (h n)⁻¹ * (g (s + h n) - g s)) atTop (𝓝 (g b - g a)) := by
  have hi : ∀ x y, IntervalIntegrable g volume x y := chr_ii hg
  have h1 : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hh, .of_forall h0⟩
  refine (((hasDerivAt_iff_tendsto_slope_zero.1 hb).comp h1).sub
    ((hasDerivAt_iff_tendsto_slope_zero.1 ha).comp h1)).congr fun n => ?_
  have h2 : IntervalIntegrable (fun s => g (s + h n)) volume a b := by
    simpa using (hi (a + h n) (b + h n)).comp_add_right (h n)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h2 (hi a b),
    intervalIntegral.integral_comp_add_right]
  simp only [Function.comp_apply, smul_eq_mul]
  have h3 := intervalIntegral.integral_interval_sub_left (hi 0 (b + h n)) (hi 0 (a + h n))
  have h4 := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  rw [← h3, ← h4]
  ring

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Jensen's inequality for difference quotients. -/
private lemma chr_jen {L : ℝ → V} (hL : MemLp L 2 volume) (s : ℝ) {h : ℝ} (h0 : h ≠ 0) :
    ‖h⁻¹ • ∫ r in s..s + h, L r‖ ^ 2 ≤ h⁻¹ * ∫ r in s..s + h, ‖L r‖ ^ 2 := by
  have h1 : IntervalIntegrable L volume s (s + h) :=
    chr_ii (hL.locallyIntegrable one_le_two) _ _
  have h2 : IntervalIntegrable (fun r => ‖L r‖ ^ 2) volume s (s + h) :=
    (wlb_sqi hL).intervalIntegrable
  set v := h⁻¹ • ∫ r in s..s + h, L r with hv
  have h3 : ∫ r in s..s + h, ‖L r - v‖ ^ 2 =
      (∫ r in s..s + h, ‖L r‖ ^ 2) - 2 * ⟪v, ∫ r in s..s + h, L r⟫ + h * ‖v‖ ^ 2 := by
    have h4 : ∀ r, ‖L r - v‖ ^ 2 = ‖L r‖ ^ 2 - 2 * ⟪v, L r⟫ + ‖v‖ ^ 2 := fun r => by
      rw [norm_sub_sq_real, real_inner_comm]
    have h5 : IntervalIntegrable (fun r => 2 * ⟪v, L r⟫) volume s (s + h) :=
      IntervalIntegrable.const_mul ⟨(innerSL ℝ v).integrable_comp h1.1,
        (innerSL ℝ v).integrable_comp h1.2⟩ 2
    simp_rw [h4]
    rw [intervalIntegral.integral_add (h2.sub h5) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 h5, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have h6 := (innerSL ℝ v).intervalIntegral_comp_comm h1
    simp only [innerSL_apply_apply] at h6
    rw [h6]
    ring
  have h7 : 0 ≤ h⁻¹ * ∫ r in s..s + h, ‖L r - v‖ ^ 2 := by
    rcases lt_or_gt_of_ne h0 with hh | hh
    · rw [intervalIntegral.integral_symm]
      have := intervalIntegral.integral_nonneg (μ := volume) (a := s + h) (b := s)
        (by linarith) fun r _ => sq_nonneg ‖L r - v‖
      have h8 := inv_lt_zero.2 hh
      nlinarith
    · exact mul_nonneg (inv_pos.2 hh).le (intervalIntegral.integral_nonneg (by linarith)
        fun r _ => sq_nonneg _)
  have h9 : ∫ r in s..s + h, L r = h • v := by rw [hv, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [h3, h9, inner_smul_right, real_inner_self_eq_norm_sq] at h7
  have h10 : h⁻¹ * ((∫ r in s..s + h, ‖L r‖ ^ 2) - 2 * (h * ‖v‖ ^ 2) + h * ‖v‖ ^ 2) =
      (h⁻¹ * ∫ r in s..s + h, ‖L r‖ ^ 2) - ‖v‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- Cauchy–Schwarz for increments. -/
private lemma chr_cs {L : ℝ → V} (hL : MemLp L 2 volume) (s t : ℝ) :
    ‖∫ r in s..t, L r‖ ^ 2 ≤ |s - t| * ∫ r, ‖L r‖ ^ 2 := by
  rcases eq_or_ne s t with rfl | h0
  · simp
  have h1 : t - s ≠ 0 := sub_ne_zero.2 h0.symm
  have h2 := chr_jen hL s h1
  rw [add_sub_cancel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  have h3 : |∫ r in s..t, ‖L r‖ ^ 2| ≤ ∫ r, ‖L r‖ ^ 2 := by
    rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg (integral_nonneg fun r =>
      sq_nonneg _)]
    exact setIntegral_le_integral (wlb_sqi hL) (.of_forall fun r => sq_nonneg _)
  calc ‖∫ r in s..t, L r‖ ^ 2 = (t - s) ^ 2 * ((t - s)⁻¹ ^ 2 * ‖∫ r in s..t, L r‖ ^ 2) := by
        field_simp
    _ ≤ (t - s) ^ 2 * ((t - s)⁻¹ * ∫ r in s..t, ‖L r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (t - s) * ∫ r in s..t, ‖L r‖ ^ 2 := by field_simp
    _ ≤ |s - t| * |∫ r in s..t, ‖L r‖ ^ 2| := by
        rw [abs_sub_comm, ← abs_mul]
        exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- One of the two inequalities between increments, for the sign `e`. -/
private lemma chr_half {T : ℝ} {f : ℝ → ℝ} (hf : Integrable f volume) {L w : ℝ → V}
    (hL : MemLp L 2 volume) (hw : MemLp w 2 volume)
    (hs : ∀ᵐ s, s ∈ Ioo 0 T → ∀ t ∈ Icc 0 T, ⟪∫ r in s..t, L r, w s⟫ ≤ f t - f s) {e a b : ℝ}
    (he : e = 1 ∨ e = -1) (hab : a < b) (ha : 0 < a) (hb : b < T)
    (hda : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f a) a)
    (hdb : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f b) b) :
    e * ∫ s in a..b, ⟪L s, w s⟫ ≤ e * (f b - f a) := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hL1 := hL.locallyIntegrable one_le_two
  have hL2 := wlb_sqi hL
  have hw2 := wlb_sqi hw
  set N : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, ‖L r‖ ^ 2 with hN
  have hNc : Continuous N := intervalIntegral.continuous_primitive
    (fun _ _ => hL2.intervalIntegrable) 0
  have hNd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, N t) (N x) x := fun x =>
    (hNc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΛc : Continuous fun x => ∫ r in (0 : ℝ)..x, L r :=
    intervalIntegral.continuous_primitive (chr_ii hL1) 0
  have hd : 0 < min a (T - b) := lt_min ha (sub_pos.2 hb)
  set h : ℕ → ℝ := fun n => e * (min a (T - b) / ((n : ℝ) + 1)) with hh
  have hh0 : ∀ n, h n ≠ 0 := fun n => mul_ne_zero he0 (by positivity)
  have hhl : Tendsto h atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (e * min a (T - b))
    rw [mul_zero] at h1
    exact h1.congr fun n => by rw [hh]; ring
  have hh1 : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hhl, .of_forall hh0⟩
  have hhe : ∀ n, 0 ≤ e * (h n)⁻¹ := fun n => by
    have h1 : 0 ≤ (min a (T - b) / ((n : ℝ) + 1))⁻¹ := by positivity
    rw [hh]
    rcases he with rfl | rfl
    · simpa using h1
    · rw [mul_inv]
      linarith
  have hhT : ∀ n, ∀ s ∈ Ioc a b, s + h n ∈ Icc 0 T := fun n s hs => by
    have h1 : min a (T - b) / ((n : ℝ) + 1) ≤ min a (T - b) :=
      div_le_self hd.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : 0 ≤ min a (T - b) / ((n : ℝ) + 1) := by positivity
    have h3 := min_le_left a (T - b)
    have h4 := min_le_right a (T - b)
    rw [hh]
    rcases he with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  have hNs : ∀ s y, N (s + y) - N s = ∫ r in s..s + y, ‖L r‖ ^ 2 := fun s y =>
    intervalIntegral.integral_interval_sub_left hL2.intervalIntegrable hL2.intervalIntegrable
  have hsL : ∀ g : ℝ → ℝ, LocallyIntegrable g volume → ∀ n,
      IntervalIntegrable (fun s => (h n)⁻¹ * (g (s + h n) - g s)) volume a b := fun g hg n => by
    have h2 : IntervalIntegrable (fun s => g (s + h n)) volume a b := by
      simpa using (chr_ii hg (a + h n) (b + h n)).comp_add_right (h n)
    exact (h2.sub (chr_ii hg a b)).const_mul _
  have hwi : IntervalIntegrable (fun s => ‖w s‖ ^ 2) volume a b := hw2.intervalIntegrable
  have hLi : IntervalIntegrable (fun s => ‖L s‖ ^ 2) volume a b := hL2.intervalIntegrable
  have hii : IntervalIntegrable (fun s => ⟪L s, w s⟫) volume a b :=
    (wlb_int hL hw).intervalIntegrable
  have hfl := hf.locallyIntegrable
  have hNl := hNc.locallyIntegrable (μ := volume)
  have key := chr_fatou (μ := 𝓛 (Ioc a b))
    (f := fun n s => e * ⟪(h n)⁻¹ • ∫ r in s..s + h n, L r, w s⟫ +
      ((h n)⁻¹ * (N (s + h n) - N s) + ‖w s‖ ^ 2) / 2)
    (g := fun n s => e * ((h n)⁻¹ * (f (s + h n) - f s)) +
      ((h n)⁻¹ * (N (s + h n) - N s) + ‖w s‖ ^ 2) / 2)
    (f0 := fun s => e * ⟪L s, w s⟫ + (‖L s‖ ^ 2 + ‖w s‖ ^ 2) / 2)
    (Q := e * (f b - f a) + ((N b - N a) + ∫ s in a..b, ‖w s‖ ^ 2) / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_add (hii.const_mul _)
      ((hLi.add hwi).div_const _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_add hLi hwi] at key
    have h1 : N b - N a = ∫ s in a..b, ‖L s‖ ^ 2 :=
      intervalIntegral.integral_interval_sub_left hL2.intervalIntegrable hL2.intervalIntegrable
    rw [h1] at key
    linarith
  · refine fun n => .of_forall fun s => ?_
    have h1 := chr_jen hL s (hh0 n)
    have h2 := abs_le.1 (abs_real_inner_le_norm ((h n)⁻¹ • ∫ r in s..s + h n, L r) (w s))
    have h3 := two_mul_le_add_sq ‖(h n)⁻¹ • ∫ r in s..s + h n, L r‖ ‖w s‖
    rw [hNs]
    rcases he with rfl | rfl <;> linarith [h2.1, h2.2]
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hs] with s h1 h2
    have h3 := h2 ⟨ha.trans h1.1, h1.2.trans_lt hb⟩ _ (hhT n s h1)
    have h4 := mul_le_mul_of_nonneg_left h3 (hhe n)
    rw [real_inner_smul_left]
    linarith
  · filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hL1),
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hL2.locallyIntegrable)]
      with s h1 h2
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 (h1 0)).comp hh1
    have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 (h2 0)).comp hh1
    refine (Tendsto.const_mul e (Tendsto.inner (h3.congr fun n => ?_) tendsto_const_nhds)).add
      ((h4.add_const _).div_const 2)
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_interval_sub_left (chr_ii hL1 _ _) (chr_ii hL1 _ _)]
  · intro n
    have h1 : AEStronglyMeasurable (fun s => (h n)⁻¹ • ∫ r in s..s + h n, L r)
        (𝓛 (Ioc a b)) := by
      refine Continuous.aestronglyMeasurable (Continuous.const_smul ?_ _)
      have h2 : Continuous fun s => s + h n := by fun_prop
      refine ((hΛc.comp h2).sub hΛc).congr fun s => ?_
      exact intervalIntegral.integral_interval_sub_left (chr_ii hL1 _ _) (chr_ii hL1 _ _)
    exact ((h1.inner hw.aestronglyMeasurable.restrict).const_mul e).add
      (((hsL N hNl n).add hwi).div_const 2).1.aestronglyMeasurable
  · exact fun n => (((hsL f hfl n).const_mul e).add
      (((hsL N hNl n).add hwi).div_const 2)).1
  · have h1 := ((chr_shift hfl hda hdb hh0 hhl).const_mul e).add
      (((chr_shift hNl (hNd a) (hNd b) hh0 hhl).add_const
        (∫ s in a..b, ‖w s‖ ^ 2)).div_const 2)
    refine h1.congr fun n => ?_
    rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_add
      ((hsL f hfl n).const_mul e) (((hsL N hNl n).add hwi).div_const 2),
      intervalIntegral.integral_const_mul e, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hsL N hNl n) hwi]
  · exact ((hii.const_mul e).add ((hLi.add hwi).div_const 2)).1
end

private theorem chr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {T C : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hb : ∀ t ∈ Icc 0 T, |f t| ≤ C)
    (hl : LowerSemicontinuousOn f (Icc 0 T)) {L w : ℝ → V} (hL : MemLp L 2 (tm T))
    (hw : MemLp w 2 (tm T))
    (hs : ∀ᵐ s ∂tm T, ∀ t ∈ Icc 0 T, ∫ r in s..t, ⟪L r, w s⟫ ≤ f t - f s) :
    ContinuousOn f (Icc 0 T) := by
  have hr : tm T = 𝓛 (Icc 0 T) := Measure.restrict_congr_set Ioo_ae_eq_Icc
  set L' : ℝ → V := (Icc 0 T).indicator L with hL'
  set w' : ℝ → V := (Icc 0 T).indicator w with hw'
  have hI : NullMeasurableSet (Icc 0 T) volume := measurableSet_Icc.nullMeasurableSet
  have mL : MemLp L' 2 volume := (memLp_indicator_iff_restrict hI).2 (by rwa [← hr])
  have mw : MemLp w' 2 volume := (memLp_indicator_iff_restrict hI).2 (by rwa [← hr])
  have hfm : AEMeasurable f (𝓛 (Icc 0 T)) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).2
      (lowerSemicontinuous_restrict_iff.2 hl).measurable.aemeasurable
  set f' : ℝ → ℝ := (Icc 0 T).indicator f with hf'
  have hfi : Integrable f' volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    refine Integrable.of_bound hfm.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hb t ht
  have hL1 := chr_ii (mL.locallyIntegrable one_le_two)
  have hs' : ∀ᵐ s, s ∈ Ioo 0 T → ∀ t ∈ Icc 0 T, ⟪∫ r in s..t, L' r, w' s⟫ ≤
      f' t - f' s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hs] with s h1 hsT t ht
    have hsT' := Ioo_subset_Icc_self hsT
    refine le_trans (le_of_eq ?_) ((h1 hsT t ht).trans_eq
      (by rw [hf', indicator_of_mem ht, indicator_of_mem hsT']))
    have h2 := (innerSL ℝ (w' s)).intervalIntegral_comp_comm (hL1 s t)
    simp only [innerSL_apply_apply] at h2
    rw [real_inner_comm, ← h2]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h3 : r ∈ Icc 0 T := (uIcc_subset_Icc hsT' ht) hr
    simp only [hL', hw', indicator_of_mem h3, indicator_of_mem hsT', real_inner_comm]
  have hLw := wlb_int mL mw
  set G : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, ⟪L' r, w' r⟫ with hG
  have hGc : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ => hLw.intervalIntegrable) 0
  have hP := LocallyIntegrable.ae_hasDerivAt_integral hfi.locallyIntegrable
  have h1 : ∀ a b, a ∈ Ioo 0 T → b ∈ Ioo 0 T → a < b →
      HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f' t) (f' a) a →
      HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f' t) (f' b) b → f' b - G b = f' a - G a := by
    intro a b ha hb hab hda hdb
    have h2 := chr_half hfi mL mw hs' (Or.inl rfl) hab ha.1 hb.2 hda hdb
    have h3 := chr_half hfi mL mw hs' (Or.inr rfl) hab ha.1 hb.2 hda hdb
    have h4 : G b - G a = ∫ s in a..b, ⟪L' s, w' s⟫ :=
      intervalIntegral.integral_interval_sub_left hLw.intervalIntegrable hLw.intervalIntegrable
    linarith
  obtain ⟨a, ha, hda⟩ := (Measure.dense_of_ae hP).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2 hT)
  set g : ℝ → ℝ := fun t => f' a - G a + G t with hg
  have hgc : Continuous g := continuous_const.add hGc
  have hfg : ∀ᵐ s, s ∈ Ioo 0 T → f' s = g s := by
    filter_upwards [hP] with s hds hsT
    rcases lt_trichotomy a s with h2 | rfl | h2
    · linarith [h1 a s ha hsT h2 (hda 0) (hds 0)]
    · simp [hg]
    · linarith [h1 s a hsT ha h2 (hds 0) (hda 0)]
  have hff : ∀ t ∈ Icc 0 T, f' t = f t := fun t ht => indicator_of_mem ht f
  refine hgc.continuousOn.congr fun t ht => le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ => hl.frequently t ht _ ?_
    rw [frequently_nhdsWithin_iff]
    have h2 : t ∈ closure (Ioo 0 T ∩ {s | s ∈ Ioo 0 T → f' s = g s}) := by
      refine closure_minimal ((Measure.dense_of_ae hfg).open_subset_closure_inter isOpen_Ioo)
        isClosed_closure ?_
      rwa [closure_Ioo hT.ne]
    refine ((mem_closure_iff_frequently.1 h2).and_eventually
      (hgc.continuousAt.eventually_lt_const (lt_add_of_pos_right (g t) hδ))).mono fun s hs => ?_
    have h3 := Ioo_subset_Icc_self hs.1.1
    exact ⟨by rw [← hff s h3, hs.1.2 hs.1.1]; exact hs.2.le, h3⟩
  · by_contra! hlt
    obtain ⟨r, hr0, hr1⟩ := Metric.continuousAt_iff.1 hgc.continuousAt ((g t - f t) / 2)
      (half_pos (sub_pos.2 hlt))
    set K : ℝ := ∫ r, ‖L' r‖ ^ 2 with hK
    set δ := (g t - f t) / 2 with hδ
    have hδ0 : 0 < δ := half_pos (sub_pos.2 hlt)
    have hcd : max 0 (t - r / 2) < min T (t + r / 2) :=
      max_lt (lt_min hT (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
    have h2 : IntervalIntegrable (fun s => (s - t)⁻¹) volume (max 0 (t - r / 2))
        (min T (t + r / 2)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le]
      refine Integrable.mono' (((wlb_sqi mw).const_mul (K / δ ^ 2)).integrableOn)
        (measurable_id.sub_const t).inv.aestronglyMeasurable ?_
      have h3 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hs',
        ae_restrict_of_ae hfg, ae_restrict_of_ae h3] with s hs1 hs2 hs3 hs4
      have h4 := max_lt_iff.1 hs1.1
      have h5 := le_min_iff.1 hs1.2
      have h6 : s ∈ Ioo 0 T := ⟨h4.1, lt_of_le_of_ne h5.1 hs4⟩
      have h7 := hs2 h6 t ht
      have h8 : dist (g s) (g t) < δ := hr1 (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h8
      rw [hs3 h6, hff t ht] at h7
      have h9 : δ ≤ ‖∫ r in s..t, L' r‖ * ‖w' s‖ := by
        have := (abs_le.1 (abs_real_inner_le_norm (∫ r in s..t, L' r) (w' s))).1
        linarith [h8.1]
      have h10 : δ ^ 2 ≤ |s - t| * K * ‖w' s‖ ^ 2 := by
        refine (pow_le_pow_left₀ hδ0.le h9 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (chr_cs mL s t) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_inv]
      rcases (abs_nonneg (s - t)).eq_or_lt with h11 | h11
      · rw [← h11, inv_zero]
        positivity
      · rw [inv_le_iff_one_le_mul₀ h11, div_mul_eq_mul_div, div_mul_eq_mul_div,
          one_le_div (by positivity)]
        linarith
    rcases intervalIntegrable_sub_inv_iff.1 h2 with h3 | h3
    · exact hcd.ne h3
    · refine h3 ?_
      rw [uIcc_of_le hcd.le]
      exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩

end

/-! ### Regularity of the limit -/

section

section Abs

variable {H V K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Continuity from weak continuity and continuity of the norm. -/
private lemma reg_strong {S : Set ℝ} {y : ℝ → H}
    (h1 : ∀ x, ContinuousOn (fun t => ⟪y t, x⟫) S) (h2 : ContinuousOn (fun t => ‖y t‖ ^ 2) S) :
    ContinuousOn y S := by
  intro t ht
  have h3 : Tendsto (fun r => ‖y r‖ ^ 2 - 2 * ⟪y r, y t⟫ + ‖y t‖ ^ 2) (𝓝[S] t) (𝓝 0) := by
    have h4 := (((h2 t ht).tendsto).sub (((h1 (y t) t ht).tendsto).const_mul 2)).add_const
      (‖y t‖ ^ 2)
    rw [real_inner_self_eq_norm_sq] at h4
    convert h4 using 2
    ring
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h5 := h3.sqrt
  rw [Real.sqrt_zero] at h5
  refine h5.congr fun r => ?_
  rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace H] in
/-- The squared norm of a weakly continuous function is lower semicontinuous. -/
private lemma reg_lsc {S : Set ℝ} {y : ℝ → H}
    (h1 : ∀ x, ContinuousOn (fun t => ⟪y t, x⟫) S) :
    LowerSemicontinuousOn (fun t => ‖y t‖ ^ 2 / 2) S := by
  intro t ht c hc
  have h2 : ContinuousWithinAt (fun r => ⟪y r, y t⟫ - ‖y t‖ ^ 2 / 2) S t :=
    (h1 (y t) t ht).sub continuousWithinAt_const
  have h3 : c < ⟪y t, y t⟫ - ‖y t‖ ^ 2 / 2 := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  filter_upwards [h2.eventually_const_lt h3] with r hr
  have h4 := real_inner_le_norm (y r) (y t)
  nlinarith [sq_nonneg (‖y r‖ - ‖y t‖)]

omit [CompleteSpace H] [CompleteSpace V] in
/-- Weak continuity from tests with a dense set. -/
private lemma reg_wc {S : Set ℝ} {y : ℝ → H} {ι : V →L[ℝ] H} (hι : DenseRange ι) {M : ℝ}
    (hM : ∀ t ∈ S, ‖y t‖ ≤ M) (h1 : ∀ v, ContinuousOn (fun t => ⟪y t, ι v⟫) S) (x : H) :
    ContinuousOn (fun t => ⟪y t, x⟫) S := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨e, he, heu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨v, hv⟩ := hι.exists_dist_lt x (ε := e / (|M| + 1)) (by positivity)
  refine ⟨fun t => ⟪y t, ι v⟫, h1 v, fun t ht => heu ?_⟩
  rw [Real.dist_eq, ← inner_sub_right]
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hv
  calc |⟪y t, x - ι v⟫| ≤ ‖y t‖ * ‖x - ι v‖ := abs_real_inner_le_norm _ _
    _ ≤ (|M| + 1) * ‖x - ι v‖ := mul_le_mul_of_nonneg_right
        (((hM t ht).trans (le_abs_self M)).trans (lt_add_one _).le) (norm_nonneg _)
    _ < e := by rwa [mul_comm]

omit [CompleteSpace H] [CompleteSpace V] in
/-- Strong continuity of the image under a compact operator. -/
private lemma reg_cpt {S : Set ℝ} {φ : ℝ → V} {ι : V →L[ℝ] H} (hι : IsCompactOperator ι) {M : ℝ}
    (hM : ∀ t ∈ S, ‖φ t‖ ≤ M) (h1 : ∀ x, ContinuousOn (fun t => ⟪ι (φ t), x⟫) S) :
    ContinuousOn (fun t => ι (φ t)) S := by
  intro t ht
  have hK : IsCompact (closure (ι '' closedBall 0 M)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (ι : V →ₗ[ℝ] H)) hι M
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun x _ hx => ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact subset_closure ⟨φ r, mem_closedBall_zero_iff.2 (hM r hr), rfl⟩
  · refine ext_inner_right ℝ fun z => ?_
    have hc : Continuous fun w : H => ⟪w, z⟫ := by fun_prop
    have h2 : MapClusterPt ⟪x, z⟫ (𝓝[S] t) (fun r => ⟪ι (φ r), z⟫) :=
      hx.continuousAt_comp hc.continuousAt
    have : (𝓝 ⟪x, z⟫ ⊓ 𝓝 ⟪ι (φ t), z⟫).NeBot := ClusterPt.mono h2 (h1 z t ht)
    exact eq_of_nhds_neBot this

/-- Weak continuity in the smaller space. -/
private lemma reg_vw {S : Set ℝ} {φ : ℝ → V} {ι : V →L[ℝ] H} (hι : Function.Injective ι) {M : ℝ}
    (hM : ∀ t ∈ S, ‖φ t‖ ≤ M) (h1 : ContinuousOn (fun t => ι (φ t)) S) (u : V) :
    ContinuousOn (fun t => ⟪φ t, u⟫) S := by
  rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
  refine continuous_iff_seqContinuous.2 fun ns a hns => ?_
  exact wk_up hι (y := fun n => φ (ns n)) (z := φ a) (fun n => hM _ (ns n).2)
    ((h1.tendsto a).comp hns) u

/-- Two lower semicontinuous functions with continuous sum are continuous. -/
private lemma reg_two {S : Set ℝ} {f g : ℝ → ℝ} (hf : LowerSemicontinuousOn f S)
    (hg : LowerSemicontinuousOn g S) (h : ContinuousOn (fun t => f t + g t) S) :
    ContinuousOn f S := by
  intro t ht
  refine tendsto_order.2 ⟨fun c hc => hf t ht c hc, fun c hc => ?_⟩
  filter_upwards [hg t ht (g t - (c - f t) / 2) (by linarith),
    (h t ht).eventually_lt_const (u := f t + g t + (c - f t) / 2) (by linarith)] with r h1 h2
  linarith

/-- The derivative in the dual space, represented in `V`. -/
private noncomputable def reg_L (ι : V →L[ℝ] H) (G : V →L[ℝ] K) (μ : ℝ → V) (S : ℝ → H)
    (r : ℝ) : V := ContinuousLinearMap.adjoint ι (S r) - ContinuousLinearMap.adjoint G (G (μ r))

/-- The derivative is square integrable in time. -/
private lemma reg_L_mem {ι : V →L[ℝ] H} {G : V →L[ℝ] K} {T : ℝ} {μ : ℝ → V} {S : ℝ → H}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) : MemLp (reg_L ι G μ S) 2 (tm T) :=
  ((ContinuousLinearMap.adjoint ι).comp_memLp' hS).sub
    ((ContinuousLinearMap.adjoint G).comp_memLp' (G.comp_memLp' hμ))

/-- Duality with the derivative. -/
private lemma reg_L_in (ι : V →L[ℝ] H) (G : V →L[ℝ] K) (μ : ℝ → V) (S : ℝ → H) (r : ℝ) (v : V) :
    ⟪reg_L ι G μ S r, v⟫ = -⟪G (μ r), G v⟫ + ⟪S r, ι v⟫ := by
  rw [reg_L, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Increments of a function with derivative in the dual space. -/
private lemma reg_inc {ι : V →L[ℝ] H} {G : V →L[ℝ] K} {T : ℝ} {μ : ℝ → V} {S : ℝ → H}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) {y : ℝ → H} {y0 : H}
    (hy : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪y t - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪G (μ r), G v⟫ + ⟪S r, ι v⟫)) {a t : ℝ} (ha : a ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (v : V) :
    ∫ r in a..t, ⟪reg_L ι G μ S r, v⟫ = ⟪y t - y a, ι v⟫ := by
  have h1 : MemLp (fun r => ⟪reg_L ι G μ S r, v⟫) 2 (tm T) := by
    simp_rw [real_inner_comm v]
    exact (innerSL ℝ v).comp_memLp' (reg_L_mem hμ hS)
  have h2 := hy t ht v
  have h3 := hy a ha v
  simp_rw [← reg_L_in] at h2 h3
  rw [← intervalIntegral.integral_interval_sub_left (ii_memLp h1 ht) (ii_memLp h1 ha), ← h2, ← h3,
    ← inner_sub_left, sub_sub_sub_cancel_right]

/-- Continuity in time of the tests of the solution. -/
private lemma reg_yc {ι : V →L[ℝ] H} {G : V →L[ℝ] K} {T : ℝ} {μ : ℝ → V} {S : ℝ → H}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) {y : ℝ → H} {y0 : H}
    (hy : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪y t - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪G (μ r), G v⟫ + ⟪S r, ι v⟫)) (v : V) :
    ContinuousOn (fun t => ⟪y t, ι v⟫) (Icc 0 T) := by
  have h1 : MemLp (fun r => ⟪reg_L ι G μ S r, v⟫) 2 (tm T) := by
    simp_rw [real_inner_comm v]
    exact (innerSL ℝ v).comp_memLp' (reg_L_mem hμ hS)
  refine ((ode_int_cont h1).add (continuousOn_const (c := ⟪y0, ι v⟫))).congr fun t ht => ?_
  have h2 := hy t ht v
  simp_rw [← reg_L_in, inner_sub_left] at h2
  simp only [Pi.add_apply]
  linarith

/-- Continuity from the energy equality for the squared norm. -/
private lemma reg_sigA {ι : V →L[ℝ] H} {G : V →L[ℝ] K} (hι : DenseRange ι) {T M : ℝ}
    (hT : 0 < T) {σ : ℝ → V} {S y : ℝ → H} {y0 : H} (hσ : MemLp σ 2 (tm T))
    (hS : MemLp S 2 (tm T)) (hM : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ M) (h1 : ∀ᵐ t ∂tm T, y t = ι (σ t))
    (hy : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪y t - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪G (σ r), G v⟫ + ⟪S r, ι v⟫)) : ContinuousOn y (Icc 0 T) := by
  have hwc := reg_wc hι hM (reg_yc hσ hS hy)
  have hE : ContinuousOn (fun t => ‖y t‖ ^ 2 / 2) (Icc 0 T) := by
    refine chr (C := M ^ 2 / 2) hT (fun t ht => ?_) (reg_lsc hwc)
      (L := reg_L ι G σ S) (w := σ) (reg_L_mem hσ hS) hσ ?_
    · rw [abs_of_nonneg (by positivity)]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, h1] with a ha h1 t ht
      rw [reg_inc hσ hS hy (Ioo_subset_Icc_self ha) ht, ← h1, inner_sub_left,
        real_inner_self_eq_norm_sq]
      have h6 := real_inner_le_norm (y t) (y a)
      have h7 := two_mul_le_add_sq ‖y t‖ ‖y a‖
      linarith
  refine reg_strong hwc ((hE.mul_const 2).congr fun t _ => ?_)
  ring

/-- Continuity in the larger space. -/
private lemma reg_phiB {ι : V →L[ℝ] H} {G : V →L[ℝ] K} (hι : Gel ι G)
    (hc : IsCompactOperator ι) {T M : ℝ} {φ μ : ℝ → V} {S : ℝ → H} {y0 : H}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) (hM : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪ι (φ t) - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪G (μ r), G v⟫ + ⟪S r, ι v⟫)) :
    ContinuousOn (fun t => ι (φ t)) (Icc 0 T) := by
  refine reg_cpt hc hM (reg_wc (M := M) hι.dense (fun t ht => ?_) (reg_yc hμ hS hy))
  refine le_trans ?_ (hM t ht)
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  linarith [hι.nsq (φ t), sq_nonneg ‖G (φ t)‖]

/-- Continuity in the smaller space from the energy equality with a convex potential. -/
private lemma reg_phiA {ι : V →L[ℝ] H} {G : V →L[ℝ] K} (hι : Gel ι G)
    (hj : Function.Injective ι) {T M M' : ℝ} (hT : 0 < T) {φ μ W : ℝ → V} {S : ℝ → H} {y0 : H}
    (hμ : MemLp μ 2 (tm T)) (hS : MemLp S 2 (tm T)) (hM : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪ι (φ t) - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪G (μ r), G v⟫ + ⟪S r, ι v⟫)) (hW : MemLp W 2 (tm T))
    (hsc : ContinuousOn (fun t => ι (φ t)) (Icc 0 T)) {Ψ : ℝ → ℝ}
    (hl2 : LowerSemicontinuousOn Ψ (Icc 0 T)) (hΨ : ∀ t ∈ Icc 0 T, 0 ≤ Ψ t ∧ Ψ t ≤ M')
    (hs : ∀ᵐ a ∂tm T, ∀ t ∈ Icc 0 T, ⟪ι (W a), ι (φ t - φ a)⟫ ≤
      ⟪G (φ a), G (φ t - φ a)⟫ + (Ψ t - Ψ a)) : ContinuousOn φ (Icc 0 T) := by
  have hgn : ∀ t ∈ Icc 0 T, ‖G (φ t)‖ ^ 2 ≤ M ^ 2 := fun t ht => by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2
    linarith [hι.nsq (φ t), sq_nonneg ‖ι (φ t)‖]
  have hvw := reg_vw hj hM hsc
  have hgw : ∀ x, ContinuousOn (fun t => ⟪G (φ t), x⟫) (Icc 0 T) := fun x => by
    simp_rw [← ContinuousLinearMap.adjoint_inner_right]
    exact hvw _
  have hl1 := reg_lsc hgw
  have hE : ContinuousOn (fun t => ‖G (φ t)‖ ^ 2 / 2 + Ψ t) (Icc 0 T) := by
    refine chr (C := M ^ 2 / 2 + M') hT (fun t ht => ?_) (hl1.add hl2)
      (L := reg_L ι G μ S) (w := W) (reg_L_mem hμ hS) hW ?_
    · have h1 := (hΨ t ht).1
      rw [abs_of_nonneg (by positivity)]
      linarith [hgn t ht, (hΨ t ht).2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with a ha h1 t ht
      rw [reg_inc hμ hS hy (Ioo_subset_Icc_self ha) ht, ← map_sub, real_inner_comm]
      refine (h1 t ht).trans ?_
      rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
      have h6 := real_inner_le_norm (G (φ a)) (G (φ t))
      have h7 := two_mul_le_add_sq ‖G (φ a)‖ ‖G (φ t)‖
      linarith
  refine reg_strong hvw (((hsc.norm.pow 2).add
    ((reg_two hl1 hl2 hE).mul_const 2)).congr fun t _ => ?_)
  rw [hι.nsq]
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

omit [CompleteSpace H] [CompleteSpace K] in
/-- Measurable choice of solutions of a linear problem. -/
private lemma reg_h2A {ι : V →L[ℝ] H} {G : V →L[ℝ] K} [TopologicalSpace.SeparableSpace V]
    [TopologicalSpace.SeparableSpace H] (hj : Function.Injective ι) {T C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (P : Fin n → K →L[ℝ] H)
    (hreg : ∀ (u : V) (a : H), (∀ ζ, ⟪a, ι ζ⟫ = ⟪G u, G ζ⟫) →
      ∃ w : Fin n → V, (∀ i, ι (w i) = P i (G u)) ∧ ∀ i, ‖w i‖ ≤ C * (‖u‖ + ‖a‖))
    {φ : ℝ → V} {a : ℝ → H} (hφ : MemLp φ 2 (tm T)) (ha : MemLp a 2 (tm T))
    (h : ∀ᵐ t ∂tm T, ∀ ζ, ⟪a t, ι ζ⟫ = ⟪G (φ t), G ζ⟫) :
    ∃ w : Fin n → ℝ → V, ∀ i, MemLp (w i) 2 (tm T) ∧
      ∀ᵐ t ∂tm T, ι (w i t) = P i (G (φ t)) := by
  have h1 : ∀ t, ∃ w : Fin n → V, ((∀ ζ, ⟪a t, ι ζ⟫ = ⟪G (φ t), G ζ⟫) →
      ∀ i, ι (w i) = P i (G (φ t))) ∧ ∀ i, ‖w i‖ ≤ C * (‖φ t‖ + ‖a t‖) := fun t => by
    by_cases ht : ∀ ζ, ⟪a t, ι ζ⟫ = ⟪G (φ t), G ζ⟫
    · obtain ⟨w, h2, h3⟩ := hreg _ _ ht
      exact ⟨w, fun _ => h2, h3⟩
    · refine ⟨0, fun h2 => absurd h2 ht, fun i => ?_⟩
      rw [Pi.zero_apply, norm_zero]
      positivity
  choose w hw1 hw2 using h1
  have h2 : ∀ᵐ t ∂tm T, ∀ i, ι (w t i) = P i (G (φ t)) := h.mono fun t ht => hw1 t ht
  refine ⟨fun i t => w t i, fun i => ⟨?_, h2.mono fun t ht => ht i⟩⟩
  refine ((hφ.norm.add ha.norm).const_mul C).of_le (meas_lift hj ?_)
    (.of_forall fun t => (hw2 t i).trans (le_abs_self _))
  exact (((P i).comp G).comp_memLp' hφ).aestronglyMeasurable.congr
    (h2.mono fun t ht => (ht i).symm)

omit [CompleteSpace V] in
/-- Test function of the energy equality. -/
private lemma reg_memW {T c : ℝ} {μ φ θ : ℝ → V} (h1 : MemLp μ 2 (tm T)) (h2 : MemLp φ 2 (tm T))
    (h3 : MemLp θ 2 (tm T)) : MemLp (fun r => μ r + c • φ r + θ r) 2 (tm T) :=
  (h1.add (h2.const_smul c)).add h3

omit [CompleteSpace H] [CompleteSpace V] in
/-- Right-hand side of the elliptic problem. -/
private lemma reg_mema {ι : V →L[ℝ] H} {T c : ℝ} {μ φ θ : ℝ → V} {b : ℝ → H}
    (h1 : MemLp μ 2 (tm T)) (h2 : MemLp φ 2 (tm T)) (h3 : MemLp θ 2 (tm T))
    (h4 : MemLp b 2 (tm T)) :
    MemLp (fun r => ι (μ r) + c • ι (φ r) + ι (θ r) - b r) 2 (tm T) :=
  (reg_memW (ι.comp_memLp' h1) (ι.comp_memLp' h2) (ι.comp_memLp' h3)).sub h4

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace K] in
/-- Algebra for the energy inequality. -/
private lemma reg_alg {ι : V →L[ℝ] H} {G : V →L[ℝ] K} {μ φ θ u : V} {β : H} {c δ : ℝ}
    (h : ⟪ι μ, ι (u - φ)⟫ = ⟪G φ, G (u - φ)⟫ + ⟪β - c • ι φ - ι θ, ι (u - φ)⟫)
    (h' : ⟪β, ι u - ι φ⟫ ≤ δ) :
    ⟪ι (μ + c • φ + θ), ι (u - φ)⟫ ≤ ⟪G φ, G (u - φ)⟫ + δ := by
  rw [← map_sub] at h'
  rw [map_add, map_add, map_smul, inner_add_left, inner_add_left]
  rw [inner_sub_left, inner_sub_left] at h
  linarith

omit [CompleteSpace H] in
/-- Algebra for the elliptic problem. -/
private lemma reg_alg' {μ φ θ β x : H} {c g : ℝ} (h : ⟪μ, x⟫ = g + ⟪β - c • φ - θ, x⟫) :
    ⟪μ + c • φ + θ - β, x⟫ = g := by
  rw [inner_sub_left, inner_sub_left] at h
  rw [inner_sub_left, inner_add_left, inner_add_left]
  linarith

end Abs

/-- Proof up to reducible definitions, to keep the unifier out of the concrete spaces. -/
local macro "wri% " t:term : term => `(by with_reducible_and_instances exact $t)

variable {Ω : Set (Sp 3)} {p : Par}

/-- `H¹(Ω)` is dense in `L²(Ω)`. -/
private lemma reg_dense (hΩ : Dm Ω) : DenseRange (inc Ω) := (gel hΩ.1).dense

/-- A product of a bounded function with a bounded continuous function of a trajectory. -/
private lemma reg_src (hΩ : Dm Ω) {h : ℝ → ℝ} (hc : Continuous h) {H0 : ℝ}
    (hH : ∀ r, |h r| ≤ H0) {T : ℝ} {s f : ℝ → HH Ω} (hs : MemLp s 2 (tm T))
    (hf : MemLp f 2 (tm T)) (a b c d : ℝ) :
    MemLp (fun t => mk Ω fun x => (a * s t x + b) * h (f t x) + (c * s t x + d)) 2 (tm T) := by
  have hH0 : 0 ≤ H0 := (abs_nonneg _).trans (hH 0)
  let F : (Fin 2 → ℝ) → ℝ := fun z => (a * z 0 + b) * h (z 1) + (c * z 0 + d)
  have hF : Continuous F := by fun_prop
  set C : ℝ := (|a| + |b|) * H0 + |c| + |d| with hC
  have hC0 : 0 ≤ C := by positivity
  have hFC : ∀ z, |F z| ≤ C * (1 + ‖z‖) := fun z => by
    have h1 : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
    have h2 : |a * z 0 + b| ≤ |a| * |z 0| + |b| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    have h3 : |c * z 0 + d| ≤ |c| * |z 0| + |d| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    have h4 : |(a * z 0 + b) * h (z 1)| ≤ (|a| * |z 0| + |b|) * H0 := by
      rw [abs_mul]
      exact mul_le_mul h2 (hH _) (abs_nonneg _) (by positivity)
    have h5 := abs_add_le ((a * z 0 + b) * h (z 1)) (c * z 0 + d)
    have h6 : (|a| * |z 0| + |b|) * H0 ≤ (|a| * ‖z‖ + |b|) * H0 := by gcongr
    have h7 : |c| * |z 0| ≤ |c| * ‖z‖ := by gcongr
    have h8 : 0 ≤ (|a| * H0 + |c|) + (|b| * H0 + |d|) * ‖z‖ := by positivity
    change |(a * z 0 + b) * h (z 1) + (c * z 0 + d)| ≤ _
    rw [hC]
    linarith
  obtain ⟨C', hC', h1⟩ := nem_norm (Ω := Ω) (m := 2) hΩ.2.1 hC0
  have h2 : MemLp (fun t => C' * (1 + (‖s t‖ + ‖f t‖))) 2 (tm T) :=
    ((memLp_const 1).add (hs.norm.add hf.norm)).const_mul C'
  refine h2.of_le ?_ (.of_forall fun t => ?_)
  · exact nem_meas (y := ![s, f]) hΩ.2.1 hF hFC fun i => by
      fin_cases i
      · exact hs.aestronglyMeasurable
      · exact hf.aestronglyMeasurable
  · have h3 := h1 F hF hFC ![s t, f t]
    rw [Fin.sum_univ_two] at h3
    exact h3.trans (le_abs_self _)

/-- Lower semicontinuity of the integral of a nonnegative function along a continuous
trajectory. -/
private lemma reg_fatou {B : ℝ → ℝ} (hB : Continuous B) (hB0 : ∀ r, 0 ≤ B r) {S : Set ℝ}
    {y : ℝ → HH Ω} (hy : ContinuousOn y S)
    (hi : ∀ t ∈ S, Integrable (fun x => B (y t x)) (𝓛 Ω)) :
    LowerSemicontinuousOn (fun t => ∫ x in Ω, B (y t x)) S := by
  refine LowerSemicontinuousOn.of_frequently fun t ht c hc => ?_
  obtain ⟨ns, hns, h1⟩ := exists_seq_forall_of_frequently
    (hc.and_eventually self_mem_nhdsWithin)
  obtain ⟨ms, -, h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hy t ht).tendsto.comp hns)).exists_seq_tendsto_ae
  have h0 : ∀ r, 0 ≤ ∫ x in Ω, B (y r x) := fun r => integral_nonneg fun x => hB0 _
  rw [← ENNReal.ofReal_le_ofReal_iff ((h0 _).trans (h1 0).1),
    ofReal_integral_eq_lintegral_ofReal (hi t ht) (.of_forall fun x => hB0 _)]
  calc ∫⁻ x in Ω, ofReal (B (y t x))
      = ∫⁻ x in Ω, liminf (fun n => ofReal (B (y (ns (ms n)) x))) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [h2] with x hx
        exact ((ENNReal.tendsto_ofReal ((hB.tendsto _).comp hx)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x in Ω, ofReal (B (y (ns (ms n)) x))) atTop :=
        lintegral_liminf_le' fun n =>
          (hi _ (h1 _).2).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ofReal c) atTop := by
        refine liminf_le_liminf (.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi _ (h1 _).2) (.of_forall fun x => hB0 _)]
        exact ENNReal.ofReal_le_ofReal (h1 _).1
    _ = ofReal c := liminf_const _

/-- Subgradient inequality for a function with monotone derivative. -/
private lemma reg_sub {B b : ℝ → ℝ} (hd : ∀ r, HasDerivAt B (b r) r) (hb : Monotone b) (x y : ℝ) :
    b x * (y - x) ≤ B y - B x := by
  have hc : Continuous B := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope B b h hc.continuousOn fun r _ => hd r
    have h1 := hb hc1.1.le
    rw [hc2, le_div_iff₀ (sub_pos.2 h)] at h1
    exact h1
  · simp
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope B b h hc.continuousOn fun r _ => hd r
    have h1 := hb hc1.2.le
    rw [hc2, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

variable {T : ℝ} {φ0 : VV Ω} {θ0 : Sp 3 → ℝ} {σ0 : HH Ω} {φ μ θ l z σ : ℝ → VV Ω} {s : ℝ → HH Ω}

/-- The sources are square integrable in time. -/
private lemma reg_mem (hΩ : Dm Ω) (hp : Asm p) (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s) :
    MemLp (fun t => Sf p Ω (s t) (inc Ω (φ t))) 2 (tm T) ∧
    MemLp (fun t => Ss p Ω (s t) (inc Ω (φ t))) 2 (tm T) := by
  obtain ⟨H0, -, hH⟩ := hp.hb
  have h0 := (inc Ω).comp_memLp' h.mφ
  have h1 := reg_src hΩ hp.hc hH h.ms h0 p.P (-p.A) 0 0
  have h2 := reg_src hΩ hp.hc hH h.ms h0 (-p.C) 0 (-p.B) (p.B * p.sB)
  constructor
  · convert h1 using 2 with t
    refine congrArg (mk Ω) (funext fun x => ?_)
    simp only [Function.comp_apply]
    ring
  · convert h2 using 2 with t
    refine congrArg (mk Ω) (funext fun x => ?_)
    simp only [Function.comp_apply]
    ring

/-- Subgradient inequality for the integral of a convex function. -/
private lemma reg_ineq {b B : ℝ → ℝ} (hd : ∀ r, HasDerivAt B (b r) r) (hb : Monotone b)
    {f g : HH Ω} (h : MemLp (fun x => b (f x)) 2 (𝓛 Ω))
    (hf : Integrable (fun x => B (f x)) (𝓛 Ω))
    (hg : Integrable (fun x => B (g x)) (𝓛 Ω)) :
    ⟪mk Ω fun x => b (f x), g - f⟫ ≤ (∫ x in Ω, B (g x)) - ∫ x in Ω, B (f x) := by
  rw [hh_inner, ← integral_sub hg hf]
  refine integral_mono_ae (cal_ii _ _) (hg.sub hf) ?_
  filter_upwards [mk_ae h, Lp.coeFn_sub g f] with x h5 h6
  rw [h5, h6]
  exact reg_sub hd hb _ _

/-- The convex part of the potential along the solution. -/
private lemma reg_pot (hp : Asm p) (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hsc : ContinuousOn (fun t => inc Ω (φ t)) (Icc 0 T)) : ∃ (Ψ : ℝ → ℝ) (M : ℝ),
    LowerSemicontinuousOn Ψ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ Ψ t ∧ Ψ t ≤ M) ∧
    ∀ a ∈ Icc 0 T, MemLp (fun x => p.b (inc Ω (φ a) x)) 2 (𝓛 Ω) → ∀ t ∈ Icc 0 T,
      ⟪mk Ω fun x => p.b (inc Ω (φ a) x), inc Ω (φ t) - inc Ω (φ a)⟫ ≤ Ψ t - Ψ a := by
  obtain ⟨K, hK⟩ := h.φb
  have hlam : 0 ≤ p.lam / 2 := div_nonneg hp.lam0 zero_le_two
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, ∀ r, B r = p.F r + p.lam / 2 * r ^ 2 := ⟨_, fun _ => rfl⟩
  have hBd : ∀ r, HasDerivAt B (p.b r) r := fun r => by
    have h1 := (hp.Fd r).add (((hasDerivAt_id r).pow 2).const_mul (p.lam / 2))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall hB)
    simp only [id]
    ring
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun r => (hBd r).continuousAt
  have hB0 : ∀ r, 0 ≤ B r := fun r => by
    rw [hB]
    exact add_nonneg (hp.Fpos r).le (mul_nonneg hlam (sq_nonneg _))
  have hsqi : ∀ f : HH Ω, Integrable (fun x => f x ^ 2) (𝓛 Ω) := fun f =>
    (Lp.memLp f).integrable_sq
  have hBi : ∀ t ∈ Icc 0 T, Integrable (fun x => B (inc Ω (φ t) x)) (𝓛 Ω) :=
    fun t ht => by
      simp_rw [hB]
      exact (hK t ht).2.1.add ((hsqi _).const_mul _)
  refine ⟨fun t => ∫ x in Ω, B (inc Ω (φ t) x), K + p.lam / 2 * K ^ 2,
    reg_fatou hBc hB0 hsc hBi, fun t ht => ⟨integral_nonneg fun x => hB0 _, ?_⟩,
    fun a ha h2 t ht => ?_⟩
  · have h1 : ∫ x in Ω, inc Ω (φ t) x ^ 2 = ‖inc Ω (φ t)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hh_inner]
      simp_rw [sq]
    have h2 := vv_nsq (φ t)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hK t ht).1 2
    simp_rw [hB]
    rw [integral_add (hK t ht).2.1 ((hsqi _).const_mul _), integral_const_mul, h1]
    exact add_le_add (hK t ht).2.2
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖gr Ω (φ t)‖]) hlam)
  · exact reg_ineq hBd hp.bm h2 (hBi a ha) (hBi t ht)

private theorem reg_phi (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s) : ContinuousOn φ (Icc 0 T) := by
  have mS := (reg_mem hΩ hp h).1
  have hG := gel hΩ.1
  have hj := inc_inj hΩ.1
  obtain ⟨K, hK⟩ := h.φb
  have hsc : ContinuousOn (fun t => inc Ω (φ t)) (Icc 0 T) := by
    have key := @reg_phiB (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
    exact @key (wri% hG) (wri% rellich hΩ) T K φ μ _ (inc Ω φ0) (wri% h.mμ) (wri% mS)
      (fun t ht => (hK t ht).1) (wri% h.φe)
  obtain ⟨Ψ, M, h1, h2, h3⟩ := reg_pot hp h hsc
  have mW : MemLp (fun r => μ r + p.lam • φ r + θ r) 2 (tm T) := by
    have key := @reg_memW (VV Ω) _ _
    exact @key T p.lam μ φ θ (wri% h.mμ) (wri% h.mφ) (wri% h.mθ)
  have h8 : ∀ᵐ a ∂tm T, ∀ t ∈ Icc 0 T, ⟪inc Ω (μ a + p.lam • φ a + θ a), inc Ω (φ t - φ a)⟫ ≤
      ⟪gr Ω (φ a), gr Ω (φ t - φ a)⟫ + (Ψ t - Ψ a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h.μe, h.bL.2] with a ha h4 h5 t ht
    have h7 := h3 a (Ioo_subset_Icc_self ha) h5 t ht
    have key := @reg_alg (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ (inc Ω) (gr Ω)
    exact @key (μ a) (φ a) (θ a) (φ t) _ p.lam _ (wri% h4 (φ t - φ a)) (wri% h7)
  have key := @reg_phiA (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
  exact @key (wri% hG) (wri% hj) T K M hT φ μ _ _ (inc Ω φ0) (wri% h.mμ)
    (wri% mS) (fun t ht => (hK t ht).1) (wri% h.φe) (wri% mW) (wri% hsc) Ψ h1 h2 (wri% h8)

private theorem reg_sig (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s) : ContinuousOn s (Icc 0 T) := by
  have := conv_finite hΩ.2.1
  obtain ⟨K, hK⟩ := h.sb
  have mS := (reg_mem hΩ hp h).2
  have hsM : ∀ t ∈ Icc 0 T, ‖s t‖ ≤
      measureUnivNNReal (𝓛 Ω) ^ (2 : ℝ≥0∞).toReal⁻¹ * |K| := fun t ht =>
    Lp.norm_le_of_ae_bound (abs_nonneg K)
      ((hK t ht).mono fun x hx => (Real.norm_eq_abs _).trans_le (hx.trans (le_abs_self K)))
  have key := @reg_sigA (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω)
  exact @key (wri% reg_dense hΩ) T _ hT σ _ s σ0 (wri% h.mσ) (wri% mS) hsM (wri% h.sσ)
    (wri% h.σe)

private theorem reg_h2 (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s) : ∃ w : Fin 3 → ℝ → VV Ω, ∀ i, MemLp (w i) 2 (tm T) ∧
      ∀ᵐ t ∂tm T, inc Ω (w i t) = gr Ω (φ t) i := by
  have _ := hp
  have _ := hT
  obtain ⟨C, hC, hreg⟩ := h2_reg hΩ
  have hj := inc_inj hΩ.1
  have ma : MemLp (fun t => inc Ω (μ t) + p.lam • inc Ω (φ t) + inc Ω (θ t) -
      mk Ω fun x => p.b (inc Ω (φ t) x)) 2 (tm T) := by
    have key := @reg_mema (HH Ω) (VV Ω) _ _ _ _ (inc Ω)
    exact @key T p.lam μ φ θ _ (wri% h.mμ) (wri% h.mφ) (wri% h.mθ) (wri% h.bL.1)
  have h1 : ∀ᵐ t ∂tm T, ∀ ζ : VV Ω, ⟪inc Ω (μ t) + p.lam • inc Ω (φ t) + inc Ω (θ t) -
      mk Ω fun x => p.b (inc Ω (φ t) x), inc Ω ζ⟫ = ⟪gr Ω (φ t), gr Ω ζ⟫ := by
    filter_upwards [h.μe] with t ht ζ
    have key := @reg_alg' (HH Ω) _ _
    exact @key (inc Ω (μ t)) (inc Ω (φ t)) (inc Ω (θ t)) _ (inc Ω ζ) p.lam _ (wri% ht ζ)
  have := msc_fact
  have h2 : SecondCountableTopology (HH Ω) := Lp.SecondCountableTopology
  have h3 : SecondCountableTopology (KK Ω) := PiLp.secondCountableTopology 2 _
  have h4 : SecondCountableTopology (WithLp 2 (HH Ω × KK Ω)) :=
    WithLp.secondCountableTopology 2 _ _
  have h5 : SecondCountableTopology (VV Ω) := TopologicalSpace.Subtype.secondCountableTopology _
  have s1 : TopologicalSpace.SeparableSpace (HH Ω) := inferInstance
  have s2 : TopologicalSpace.SeparableSpace (VV Ω) := inferInstance
  have key := @reg_h2A (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ (inc Ω) (gr Ω) s2 s1
  exact @key (wri% hj) T C hC 3 (fun i => PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i)
    hreg φ _ (wri% h.mφ) (wri% ma) (wri% h1)

end

/-! ### Weak balance equations -/

section

variable {Ω : Set (Sp 3)} {p : Par}
variable {T : ℝ} {φ0 : VV Ω} {θ0 : Sp 3 → ℝ} {σ0 : HH Ω} {φ μ θ l z σ : ℝ → VV Ω} {s : ℝ → HH Ω}

section Abs

variable {H V K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The right-hand side of the equation as a square integrable curve in `V`. -/
private theorem wbl_G (ι : V →L[ℝ] H) (γ : V →L[ℝ] K) {S : ℝ → H} {g : ℝ → K}
    (hg : MemLp g 2 (tm T)) (hS : MemLp S 2 (tm T)) : ∃ G : ℝ → V, MemLp G 2 (tm T) ∧
      ∀ t v, ⟪G t, v⟫ = -⟪g t, γ v⟫ + ⟪S t, ι v⟫ := by
  refine ⟨fun t => -(ContinuousLinearMap.adjoint γ (g t)) +
    ContinuousLinearMap.adjoint ι (S t), ?_, fun t v => ?_⟩
  · exact ((ContinuousLinearMap.adjoint γ).comp_memLp' hg).neg.add
      ((ContinuousLinearMap.adjoint ι).comp_memLp' hS)
  · rw [inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]

private theorem wbl_abs (ι : V →L[ℝ] H) (γ : V →L[ℝ] K) (hT : 0 < T) {y S : ℝ → H} {g : ℝ → K}
    {y0 : H} (hy : MemLp y 2 (tm T)) (hg : MemLp g 2 (tm T)) (hS : MemLp S 2 (tm T))
    (h : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪y t - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪g r, γ v⟫ + ⟪S r, ι v⟫)) {W W' : ℝ → V}
    (hW : Prim T (W 0) W W') (hWT : W T = 0) :
    -(∫ t, ⟪y t, ι (W' t)⟫ ∂tm T) + (∫ t, ⟪g t, γ (W t)⟫ ∂tm T) -
      (∫ t, ⟪S t, ι (W t)⟫ ∂tm T) = ⟪y0, ι (W 0)⟫ := by
  obtain ⟨G, hG, hG'⟩ := wbl_G ι γ hg hS
  have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hY : Prim T (0 : V) (fun t => ∫ r in (0 : ℝ)..t, G r) G := ⟨hG, fun t _ => by simp⟩
  have hWm : MemLp W 2 (tm T) := cont_memLp (prim_cont hW)
  have hd : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪∫ r in (0 : ℝ)..t, G r, v⟫ = ⟪y t - y0, ι v⟫ := by
    intro t ht v
    rw [h t ht v, real_inner_comm, ← innerSL_apply_apply ℝ,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ (ii_memLp hG ht)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    exact (real_inner_comm _ _).trans (hG' r v)
  have key := prim_inner hY hW hTm
  rw [hWT, inner_zero_right, inner_zero_left, zero_add, ← tm_int hT.le] at key
  have i1 : Integrable (fun t => ⟪g t, γ (W t)⟫) (tm T) := wlb_int hg (γ.comp_memLp' hWm)
  have i2 : Integrable (fun t => ⟪S t, ι (W t)⟫) (tm T) := wlb_int hS (ι.comp_memLp' hWm)
  have i3 : Integrable (fun t => ⟪y t, ι (W' t)⟫) (tm T) := wlb_int hy (ι.comp_memLp' hW.mem)
  have i4 : Integrable (fun t => ⟪y0, ι (W' t)⟫) (tm T) :=
    wlb_int (memLp_const y0) (ι.comp_memLp' hW.mem)
  have e4 : ∫ t, ⟪y0, ι (W' t)⟫ ∂tm T = -⟪y0, ι (W 0)⟫ := by
    have h1 := (prim_clm hW ((innerSL ℝ y0).comp ι)).eq T hTm
    rw [hWT, map_zero, ← tm_int hT.le] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have key2 : (0 : ℝ) = ∫ t, (((-⟪g t, γ (W t)⟫ + ⟪S t, ι (W t)⟫) +
      ⟪y t, ι (W' t)⟫) - ⟪y0, ι (W' t)⟫) ∂tm T := by
    refine key.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hG' t, hd t (Ioo_subset_Icc_self ht), inner_sub_left]
    ring
  have s1 := integral_sub ((i1.neg.add i2).add i3) i4
  have s2 := integral_add (i1.neg.add i2) i3
  have s3 := integral_add i1.neg i2
  have s4 := integral_neg (μ := tm T) fun t => ⟪g t, γ (W t)⟫
  simp only [Pi.add_apply, Pi.neg_apply] at s1 s2 s3
  linarith

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace K] in
private theorem wbl_dabs (ι : V →L[ℝ] H) (γ : V →L[ℝ] K) (hT : 0 < T) {y S : ℝ → H} {g : ℝ → K}
    {y0 : H} (hy : MemLp y 2 (tm T)) (hg : MemLp g 2 (tm T)) (hS : MemLp S 2 (tm T))
    (h : ∀ t ∈ Icc 0 T, ∀ v : V, ⟪y t - y0, ι v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪g r, γ v⟫ + ⟪S r, ι v⟫)) (v : V) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη' : HasCompactSupport η) (hη'' : tsupport η ⊆ Ioo 0 T) :
    Integrable (fun t => ⟪y t, ι v⟫ * deriv η t) (tm T) ∧
    Integrable (fun t => (-⟪g t, γ v⟫ + ⟪S t, ι v⟫) * η t) (tm T) ∧
    ∫ t, ⟪y t, ι v⟫ * deriv η t ∂tm T = -∫ t, (-⟪g t, γ v⟫ + ⟪S t, ι v⟫) * η t ∂tm T := by
  have a1 : MemLp (fun t => ⟪g t, γ v⟫) 2 (tm T) := hg.inner_const _
  have a2 : MemLp (fun t => ⟪S t, ι v⟫) 2 (tm T) := hS.inner_const _
  have hF : MemLp (fun t => -⟪g t, γ v⟫ + ⟪S t, ι v⟫) 2 (tm T) :=
    a1.neg.add a2
  have hyv : MemLp (fun t => ⟪y t, ι v⟫) 2 (tm T) := hy.inner_const _
  have hdc : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have m1 : MemLp η 2 (tm T) :=
    (hη.continuous.memLp_of_hasCompactSupport hη').restrict _
  have m2 : MemLp (deriv η) 2 (tm T) := cont_memLp hdc.continuousOn
  have i1 : Integrable (fun t => ⟪y t, ι v⟫ * deriv η t) (tm T) := hyv.integrable_mul m2
  have i2 : Integrable (fun t => (-⟪g t, γ v⟫ + ⟪S t, ι v⟫) * η t) (tm T) :=
    hF.integrable_mul m1
  refine ⟨i1, i2, ?_⟩
  have h0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl _ (hη'' hm).1
  have h1 : η T = 0 := image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl _ (hη'' hm).2
  have p1 : Prim T ⟪y0, ι v⟫ (fun t => ⟪y t, ι v⟫) fun t => -⟪g t, γ v⟫ + ⟪S t, ι v⟫ :=
    ⟨hF, fun t ht => by rw [← h t ht v, inner_sub_left, add_sub_cancel]⟩
  have p2 : Prim T (η 0) η (deriv η) := ⟨m2, fun t _ => by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.differentiable (by simp) x)
      (hdc.intervalIntegrable _ _), add_sub_cancel]⟩
  have key := prim_inner p1 p2 ⟨hT.le, le_rfl⟩
  rw [h0, h1, inner_zero_right, inner_zero_right, zero_add, ← tm_int hT.le] at key
  have key2 : (0 : ℝ) = ∫ t, ((-⟪g t, γ v⟫ + ⟪S t, ι v⟫) * η t +
      ⟪y t, ι v⟫ * deriv η t) ∂tm T :=
    key.trans (integral_congr_ae (.of_forall fun t => by simp [mul_comm]))
  rw [integral_add i2 i1] at key2
  linarith

end Abs

/-- Restriction to `Ω` as a bounded operator on continuous functions on the closure. -/
private theorem wbl_J (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) [CompactSpace (closure Ω)] :
    ∃ J : C(closure Ω, ℝ) →L[ℝ] HH Ω, ∀ u : Sp 3 → ℝ, ∀ hu : Continuous u,
      J ⟨fun x => u x, hu.comp continuous_subtype_val⟩ = mk Ω u := by
  have := conv_finite hb
  let E : C(closure Ω, ℝ) → Sp 3 → ℝ := fun f => Function.extend Subtype.val f 0
  have hE : ∀ f (x : closure Ω), E f x = f x := fun f x =>
    Subtype.val_injective.extend_apply _ _ _
  have hmem : ∀ᵐ x ∂𝓛 Ω, x ∈ closure Ω := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using subset_closure hx
  have hm : ∀ f, MemLp (E f) 2 (𝓛 Ω) := fun f => by
    refine MemLp.of_bound ((MeasurableEmbedding.subtype_coe
      isClosed_closure.measurableSet).measurable_extend f.continuous.measurable
        measurable_const).aestronglyMeasurable ‖f‖ ?_
    filter_upwards [hmem] with x hx
    exact (congrArg norm (hE f ⟨x, hx⟩)).le.trans (f.norm_coe_le_norm _)
  let J0 : C(closure Ω, ℝ) →ₗ[ℝ] HH Ω :=
    { toFun := fun f => mk Ω (E f)
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [hmem, mk_ae (hm (f + g)), mk_ae (hm f), mk_ae (hm g),
          Lp.coeFn_add (mk Ω (E f)) (mk Ω (E g))] with x hx h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, hE _ ⟨x, hx⟩, hE _ ⟨x, hx⟩, hE _ ⟨x, hx⟩]
        rfl
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [hmem, mk_ae (hm (c • f)), mk_ae (hm f),
          Lp.coeFn_smul c (mk Ω (E f))] with x hx h1 h2 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, hE _ ⟨x, hx⟩, hE _ ⟨x, hx⟩]
        rfl }
  have hone : ∀ f, ‖J0 f‖ ≤ ‖one Ω‖ * ‖f‖ := fun f => by
    have h := (mk_mono (f := E f) (g := one Ω) (c := ‖f‖) (hm f).aestronglyMeasurable ?_).2
    · rwa [abs_of_nonneg (norm_nonneg _), mul_comm] at h
    · filter_upwards [hmem, mk_ae (Ω := Ω) (memLp_const (1 : ℝ))] with x hx h1
      rw [one, h1, abs_one, mul_one]
      exact (congrArg norm (hE f ⟨x, hx⟩)).le.trans (f.norm_coe_le_norm _)
  refine ⟨J0.mkContinuous _ hone, fun u hu => ?_⟩
  refine (J0.mkContinuous_apply _ hone _).trans (mk_congr ?_)
  filter_upwards [hmem] with x hx
  exact hE _ ⟨x, hx⟩

/-- A continuous function of time and space is a continuous curve in `L²(Ω)`. -/
private theorem wbl_cont (hΩ : Dm Ω) {u : ℝ × Sp 3 → ℝ} (hu : Continuous u) :
    Continuous fun t => mk Ω fun x => u (t, x) := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ.2.1.isCompact_closure
  obtain ⟨J, hJ⟩ := wbl_J hΩ.2.1 hΩ.1
  let U : C(ℝ, C(closure Ω, ℝ)) := ContinuousMap.curry ⟨fun w => u (w.1, w.2), by fun_prop⟩
  refine (J.continuous.comp U.continuous).congr fun t => ?_
  exact hJ (fun x => u (t, x)) (by fun_prop)

/-- The time derivative of a smooth function, integrated in `L²(Ω)`. -/
private theorem wbl_ftc (hΩ : Dm Ω) {u v : ℝ × Sp 3 → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t x, HasDerivAt (fun r => u (r, x)) (v (t, x)) t) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, (mk Ω fun x => v (r, x)) =
      (mk Ω fun x => u (t, x)) - mk Ω fun x => u (0, x) := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ.2.1.isCompact_closure
  obtain ⟨J, hJ⟩ := wbl_J hΩ.2.1 hΩ.1
  let U : C(ℝ, C(closure Ω, ℝ)) := ContinuousMap.curry ⟨fun w => u (w.1, w.2), by fun_prop⟩
  let D : C(ℝ, C(closure Ω, ℝ)) := ContinuousMap.curry ⟨fun w => v (w.1, w.2), by fun_prop⟩
  have h1 : ∀ r, (mk Ω fun x => v (r, x)) = J (D r) := fun r =>
    (hJ (fun x => v (r, x)) (by fun_prop)).symm
  have h2 : ∀ r, (mk Ω fun x => u (r, x)) = J (U r) := fun r =>
    (hJ (fun x => u (r, x)) (by fun_prop)).symm
  have hi : IntervalIntegrable D volume 0 t := D.continuous.intervalIntegrable _ _
  simp only [h1, h2]
  rw [ContinuousLinearMap.intervalIntegral_comp_comm J hi, ← map_sub]
  congr 1
  ext x
  have h3 := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hi
  refine h3.symm.trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => u (r, (x : Sp 3)))
    (fun r _ => h r x) ((ContinuousMap.evalCLM ℝ x).continuous.comp D.continuous
      |>.intervalIntegrable _ _)

/-- Smooth functions of time and space are absolutely continuous curves in `H¹(Ω)`. -/
private theorem wbl_curve (hΩ : Dm Ω) {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    ∃ W W' : ℝ → VV Ω, Prim T (W 0) W W' ∧
      (∀ t, inc Ω (W t) = mk Ω fun x => ξ (t, x)) ∧
      (∀ t, ∀ᵐ x ∂𝓛 Ω, inc Ω (W t) x = ξ (t, x)) ∧
      (∀ t, ∀ᵐ x ∂𝓛 Ω, inc Ω (W' t) x = dT ξ t x) ∧
      ∀ t i, ∀ᵐ x ∂𝓛 Ω, gr Ω (W t) i x = dX ξ t i x := by
  have hξ' : ContDiff ℝ ∞ fun w : ℝ × Sp 3 => dT ξ w.1 w.2 :=
    (hξ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose W _ hW2 hW3 using tst_vv hΩ hξ
  choose W' _ hW2' hW3' using tst_vv hΩ hξ'
  have e : ∀ {f : Sp 3 → ℝ} {v : HH Ω}, (∀ᵐ x ∂𝓛 Ω, v x = f x) → v = mk Ω f :=
    fun {f v} h => (mk_coe v).symm.trans (mk_congr h)
  have hc : Continuous W' := by
    refine continuous_induced_rng.2 ?_
    refine (WithLp.prod_continuous_toLp 2 (HH Ω) (KK Ω)).comp
      (f := fun t => (inc Ω (W' t), gr Ω (W' t))) (Continuous.prodMk ?_ ?_)
    · exact (wbl_cont hΩ hξ'.continuous).congr fun t => (e (hW2' t)).symm
    · refine (PiLp.continuous_toLp 2 _).comp (f := fun t i => gr Ω (W' t) i)
        (continuous_pi fun i => ?_)
      exact (wbl_cont hΩ (u := fun w => dX (fun w : ℝ × Sp 3 => dT ξ w.1 w.2) w.1 i w.2)
        ((hξ'.continuous_fderiv (by simp)).clm_apply continuous_const)).congr
          fun t => (e (hW3' t i)).symm
  refine ⟨W, W', ⟨cont_memLp hc.continuousOn, fun t _ => ?_⟩, fun t => e (hW2 t),
    hW2, hW2', hW3⟩
  apply inc_inj hΩ.1
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm (inc Ω)
    (hc.intervalIntegrable _ _), e (hW2 t), e (hW2 0)]
  rw [intervalIntegral.integral_congr (g := fun r => mk Ω fun x => dT ξ r x) fun r _ => e (hW2' r),
    wbl_ftc hΩ hξ.continuous hξ'.continuous fun r x => ?_, add_sub_cancel]
  exact (hξ.differentiable (by simp) (r, x)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))

private theorem wbl_kk (g : KK Ω) (v : VV Ω) {f : Fin 3 → Sp 3 → ℝ}
    (h : ∀ i, ∀ᵐ x ∂𝓛 Ω, gr Ω v i x = f i x) :
    ⟪g, gr Ω v⟫ = ∫ x in Ω, ∑ i, g i x * f i x := by
  rw [PiLp.inner_apply]
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => g i x * gr Ω v i x) (𝓛 Ω) :=
    fun i _ => (Lp.memLp (g i)).integrable_mul (Lp.memLp (gr Ω v i))
  refine (Finset.sum_congr rfl fun i _ => hh_inner (g i) (gr Ω v i)).trans
    ((integral_finsetSum _ hi).symm.trans (integral_congr_ae ?_))
  filter_upwards [ae_all_iff.2 h] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

private theorem wbl_hh (g : HH Ω) (v : VV Ω) {f : Sp 3 → ℝ}
    (h : ∀ᵐ x ∂𝓛 Ω, inc Ω v x = f x) : ⟪g, inc Ω v⟫ = ∫ x in Ω, g x * f x := by
  rw [hh_inner]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The time-integrated equation, tested with smooth functions of time and space. -/
private theorem wbl (hΩ : Dm Ω) (hT : 0 < T) {y S : ℝ → HH Ω} {g : ℝ → KK Ω} {y0 : HH Ω}
    (hy : MemLp y 2 (tm T)) (hg : MemLp g 2 (tm T)) (hS : MemLp S 2 (tm T))
    (h : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪y t - y0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪g r, gr Ω v⟫ + ⟪S r, inc Ω v⟫)) {ξ : ℝ × Sp 3 → ℝ} (hξ : Tt Ω T ξ) :
    -(∫ t, (∫ x in Ω, y t x * dT ξ t x) ∂tm T) +
      (∫ t, (∫ x in Ω, ∑ i, g t i x * dX ξ t i x) ∂tm T) -
      (∫ t, (∫ x in Ω, S t x * ξ (t, x)) ∂tm T) = ∫ x in Ω, y0 x * ξ (0, x) := by
  obtain ⟨W, W', hW, e1, a1, a2, a3⟩ := wbl_curve (T := T) hΩ hξ.1
  have hWT : W T = 0 := by
    apply inc_inj hΩ.1
    rw [e1, map_zero, ← mk_coe (0 : HH Ω)]
    refine mk_congr ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, Lp.coeFn_zero ℝ 2 (𝓛 Ω)]
      with x hx h0
    rw [h0, hξ.2 x (subset_closure hx), Pi.zero_apply]
  have key := @wbl_abs T (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ _ _ _ (inc Ω) (gr Ω) hT y S g y0
    hy hg hS (by with_reducible_and_instances exact h) W W' hW hWT
  rw [wbl_hh y0 (W 0) (a1 0), integral_congr_ae (.of_forall fun t => wbl_kk (g t) (W t) (a3 t)),
    integral_congr_ae (.of_forall fun t => wbl_hh (S t) (W t) (a1 t)),
    integral_congr_ae (.of_forall fun t => wbl_hh (y t) (W' t) (a2 t))] at key
  exact key

/-- Weak time derivative in the dual space. -/
private theorem wbl_dual (hT : 0 < T) {y S : ℝ → HH Ω} {g : ℝ → KK Ω} {y0 : HH Ω}
    (hy : MemLp y 2 (tm T)) (hg : MemLp g 2 (tm T)) (hS : MemLp S 2 (tm T))
    (h : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪y t - y0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪g r, gr Ω v⟫ + ⟪S r, inc Ω v⟫)) (v : VV Ω) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη' : HasCompactSupport η) (hη'' : tsupport η ⊆ Ioo 0 T) :
    Integrable (fun t => ⟪y t, inc Ω v⟫ * deriv η t) (tm T) ∧
    Integrable (fun t => (-⟪g t, gr Ω v⟫ + ⟪S t, inc Ω v⟫) * η t) (tm T) ∧
    ∫ t, ⟪y t, inc Ω v⟫ * deriv η t ∂tm T =
      -∫ t, (-⟪g t, gr Ω v⟫ + ⟪S t, inc Ω v⟫) * η t ∂tm T := by
  have key := @wbl_dabs T (HH Ω) (VV Ω) (KK Ω) _ _ _ _ _ _ (inc Ω) (gr Ω) hT y S g y0
    hy hg hS
  refine key ?_ v hη hη' hη''
  with_reducible_and_instances exact h

end

/-! ### The domain and the space `H¹(Ω)` -/

section

variable {Ω : Set (Sp 3)} {p : Par} {T : ℝ}

/-- The first coordinate of a chart has a nonzero derivative. -/
private lemma bri_ne {e : OpenPartialHomeomorph (Sp 3) (Sp 3)} {x : Sp 3} (hx : x ∈ e.source)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) {ρ : Sp 3 → ℝ}
    (hρ : ρ =ᶠ[𝓝 x] fun y => -(e y) 0) : fderiv ℝ ρ x ≠ 0 := by
  have hx' : e x ∈ e.target := e.map_source hx
  have h1 : HasFDerivAt e (fderiv ℝ e x) x :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (e x) :=
    ((he'.contDiffAt (e.open_target.mem_nhds hx')).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => -(e y) 0)
      (-((EuclideanSpace.proj (0 : Fin 3) : Sp 3 →L[ℝ] ℝ).comp (fderiv ℝ e x))) x :=
    ((EuclideanSpace.proj (0 : Fin 3) : Sp 3 →L[ℝ] ℝ).hasFDerivAt.comp x h1).neg
  have h4 : HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
    refine HasFDerivAt.comp (e x) ?_ h2
    rw [e.left_inv hx]
    exact h1
  have h5 : (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ (Sp 3) := by
    refine h4.unique ((hasFDerivAt_id (e x)).congr_of_eventuallyEq ?_)
    filter_upwards [e.open_target.mem_nhds hx'] with y hy using e.right_inv hy
  intro h
  rw [hρ.fderiv_eq, h3.fderiv, neg_eq_zero] at h
  have h6 := DFunLike.congr_fun h (fderiv ℝ e.symm (e x) (EuclideanSpace.single 0 1))
  have h7 := DFunLike.congr_fun h5 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h6 h7
  rw [h7] at h6
  simp at h6

private theorem dmn (h1 : IsOpen Ω) (h2 : Bornology.IsBounded Ω) (h3 : HasSmoothBoundary Ω) :
    Dm Ω := by
  refine ⟨h1, h2, fun x₀ hx₀ => ?_⟩
  obtain ⟨e, hx, he, he', -, hΩ⟩ := h3 x₀ hx₀
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_source.mem_nhds hx)
  let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hρ : ∀ y ∈ closedBall x₀ (r / 2), -(χ y * (e y) 0) = -(e y) 0 := fun y hy => by
    rw [χ.one_of_mem_closedBall hy, one_mul]
  have hb : ball x₀ (r / 2) ⊆ e.source :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (half_le_self hr.le))).trans hrs
  refine ⟨r / 2, half_pos hr, fun y => -(χ y * (e y) 0), ?_, bri_ne hx he he' ?_, ?_⟩
  · refine ContDiff.neg (contDiff_iff_contDiffAt.2 fun y => ?_)
    by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      refine χ.contDiff.contDiffAt.mul ?_
      have h4 : ContDiffAt ℝ 3 e y := (he.contDiffAt (e.open_source.mem_nhds (hrs hy))).of_le
        (WithTop.coe_le_coe.2 le_top)
      exact (EuclideanSpace.proj (0 : Fin 3) : Sp 3 →L[ℝ] ℝ).contDiff.contDiffAt.comp y h4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hr)] with y hy using hρ y hy
  · ext y
    refine and_comm.trans (and_congr_right fun hy => ?_)
    change _ ↔ -(χ y * (e y) 0) < 0
    rw [hΩ y (hb hy), hρ y (Metric.ball_subset_closedBall hy), neg_lt_zero]

/-- `L²(Ω) × L²(Ω)³` with the Hilbert norm and with the product norm. -/
private noncomputable def bri_eq (Ω : Set (Sp 3)) :
    WithLp 2 (HH Ω × KK Ω) ≃L[ℝ] GradientGraph Ω :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (HH Ω) (KK Ω)).trans
    ((ContinuousLinearEquiv.refl ℝ (HH Ω)).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => HH Ω)) :
    WithLp 2 (HH Ω × KK Ω) ≃L[ℝ] HH Ω × (Fin 3 → HH Ω))

private lemma bri_mem (w : WithLp 2 (HH Ω × KK Ω)) :
    w ∈ gradSub Ω ↔ bri_eq Ω w ∈ sobolevGraph Ω := by
  have hmk : ∀ {f : Sp 3 → ℝ} (h : MemLp f 2 (𝓛 Ω)), mk Ω f = h.toLp f :=
    fun h => by rw [mk, dite_eq_left h]
  have h1 : w ∈ gradSub Ω ↔ ∀ i (f : Sp 3 → ℝ),
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω) →
        ⟪mk Ω (spatialDeriv i f), w.fst⟫ + ⟪mk Ω f, w.snd i⟫ = 0 := by
    simp only [gradSub, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    rfl
  have h2 : bri_eq Ω w ∈ sobolevGraph Ω ↔ ∀ (f : Sp 3 → ℝ),
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω) →
        ∀ (hf : MemLp f 2 (𝓛 Ω)) i
          (hdf : MemLp (spatialDeriv i f) 2 (𝓛 Ω)),
          ⟪hdf.toLp (spatialDeriv i f), w.fst⟫ + ⟪hf.toLp f, w.snd i⟫ = 0 := by
    simp only [sobolevGraph, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  rw [h1, h2]
  constructor
  · intro h f hf hf2 i hdf
    rw [← hmk hf2, ← hmk hdf]
    exact h i f hf
  · intro h i f hf
    have h3 : MemLp f 2 (𝓛 Ω) ∧ ∀ i, MemLp (spatialDeriv i f) 2
        (𝓛 Ω) := test_memLp (Ω := Ω) hf.1 hf.2.1
    have h4 := h f hf h3.1 i (h3.2 i)
    rw [← hmk h3.1, ← hmk (h3.2 i)] at h4
    exact h4

private theorem bri (Ω : Set (Sp 3)) : ∃ e : VV Ω ≃L[ℝ] H1 Ω, (∀ v, valueMap Ω (e v) = inc Ω v) ∧
    ∀ v i, (e v).val.snd i = gr Ω v i := by
  refine ⟨(bri_eq Ω).ofSubmodules (gradSub Ω) (sobolevGraph Ω) ?_, fun v => rfl, fun v i => rfl⟩
  ext w
  refine ⟨?_, fun hw => ⟨(bri_eq Ω).symm w, ?_, (bri_eq Ω).apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (bri_mem v).1 hv
  · refine (bri_mem _).2 ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hw

private theorem fld (hΩ : Dm Ω) {e : VV Ω ≃L[ℝ] H1 Ω} (he : ∀ v, valueMap Ω (e v) = inc Ω v)
    (he' : ∀ v i, (e v).val.snd i = gr Ω v i) {y : ℝ → VV Ω} (hy : MemLp y 2 (tm T)) :
    ∃ f : SobolevField Ω T, f.lift = (fun t => e (y t)) ∧ MemLp f.lift 2 (timeMeasure T) := by
  have hm := hy.aestronglyMeasurable
  obtain ⟨f, hf, hf'⟩ := cyl_rep hΩ ((inc Ω).continuous.comp_aestronglyMeasurable hm)
  have h1 : ∀ i, AEStronglyMeasurable (fun t => gr Ω (y t) i) (tm T) := fun i =>
    ((PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i).comp (gr Ω) : VV Ω →L[ℝ] HH Ω).continuous
      |>.comp_aestronglyMeasurable hm
  choose g hg hg' using fun i => cyl_rep hΩ (h1 i)
  refine ⟨⟨f, g, fun t => e (y t), hf, hg, .of_forall fun t => ?_,
    fun i => .of_forall fun t => ?_⟩, rfl, ?_⟩
  · rw [he]
    exact hf' t
  · rw [he']
    exact hg' i t
  · exact (e : VV Ω →L[ℝ] H1 Ω).comp_memLp' hy

end

/-! ### The weak equations on the cylinder -/

section

/-- A field that represents the trajectory `y`. -/
private def Rp (Ω : Set (Sp 3)) (T : ℝ) (f : SobolevField Ω T) (y : ℝ → VV Ω) : Prop :=
  (∀ᵐ t ∂tm T, (fun x => f.value (t, x)) =ᵐ[𝓛 Ω] inc Ω (y t)) ∧
    ∀ i, ∀ᵐ t ∂tm T, (fun x => f.gradient i (t, x)) =ᵐ[𝓛 Ω] gr Ω (y t) i

end

section

variable {Ω : Set (Sp 3)} {p : Par} {T : ℝ}

variable {φ0 : VV Ω} {θ0 : Sp 3 → ℝ} {σ0 : HH Ω} {φ μ θ l z σ : ℝ → VV Ω} {s : ℝ → HH Ω}
  {f g k n : SobolevField Ω T}

private lemma fib_kk {y : ℝ → VV Ω} (hy : MemLp y 2 (tm T)) (i : Fin 3) :
    MemLp (fun t => gr Ω (y t) i) 2 (tm T) :=
  ((PiLp.proj 2 (fun _ : Fin 3 => HH Ω) i).comp (gr Ω) : VV Ω →L[ℝ] HH Ω).comp_memLp' hy

private lemma fib_cT {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) : Continuous (testTimeDeriv ξ) :=
  (hξ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma fib_cX {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (i : Fin 3) :
    Continuous fun z : ℝ × Sp 3 => fderiv ℝ ξ z (0, EuclideanSpace.single i 1) :=
  (hξ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Integrals of a flux against the gradient of a test function. -/
private lemma fib_flux (hΩ : Dm Ω) {y : ℝ → VV Ω} (hy : MemLp y 2 (tm T))
    {J : Fin 3 → ℝ × Sp 3 → ℝ} (hJ : ∀ i, AEStronglyMeasurable (J i) (cylinderMeasure Ω T))
    (hJy : ∀ i, ∀ᵐ t ∂tm T, (fun x => J i (t, x)) =ᵐ[𝓛 Ω] gr Ω (y t) i)
    {ξ : ℝ × Sp 3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    Integrable (fluxTest J ξ) (cylinderMeasure Ω T) ∧
      ∫ z, fluxTest J ξ z ∂cylinderMeasure Ω T =
        ∫ t, (∫ x in Ω, ∑ i, gr Ω (y t) i x * dX ξ t i x) ∂tm T := by
  have h1 : Integrable (fluxTest J ξ) (cylinderMeasure Ω T) :=
    integrable_finsetSum _ fun i _ => (cyl_int hΩ (fib_kk hy i) (hJ i) (hJy i) (fib_cX hξ i)).1
  refine ⟨h1, (integral_prod (μ := tm T) (ν := 𝓛 Ω) _ h1).trans
    (integral_congr_ae ?_)⟩
  filter_upwards [ae_all_iff.2 hJy] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 ht] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [← hx i]; rfl

/-- The weak balance equation on the cylinder from the equation in integrated form. -/
private lemma fib_wb (hΩ : Dm Ω) (hT : 0 < T) {y S : ℝ → HH Ω} {m : ℝ → VV Ω} {y0 : HH Ω}
    (hy : MemLp y 2 (tm T)) (hm : MemLp m 2 (tm T)) (hS : MemLp S 2 (tm T))
    (h : ∀ t ∈ Icc 0 T, ∀ v : VV Ω, ⟪y t - y0, inc Ω v⟫ =
      ∫ r in (0 : ℝ)..t, (-⟪gr Ω (m r), gr Ω v⟫ + ⟪S r, inc Ω v⟫)) {u S' : ℝ × Sp 3 → ℝ}
    {J : Fin 3 → ℝ × Sp 3 → ℝ} (hu : AEStronglyMeasurable u (cylinderMeasure Ω T))
    (huy : ∀ᵐ t ∂tm T, (fun x => u (t, x)) =ᵐ[𝓛 Ω] y t)
    (hJ : ∀ i, AEStronglyMeasurable (J i) (cylinderMeasure Ω T))
    (hJm : ∀ i, ∀ᵐ t ∂tm T, (fun x => J i (t, x)) =ᵐ[𝓛 Ω] gr Ω (m t) i)
    (hS' : AEStronglyMeasurable S' (cylinderMeasure Ω T))
    (hSS : ∀ᵐ t ∂tm T, (fun x => S' (t, x)) =ᵐ[𝓛 Ω] S t) :
    WeakBalance Ω T u J S' y0 := by
  intro ξ hξ
  obtain ⟨a1, a2⟩ := cyl_int hΩ hy hu huy (fib_cT hξ.1)
  obtain ⟨b1, b2⟩ := fib_flux hΩ hm hJ hJm hξ.1
  obtain ⟨c1, c2⟩ := cyl_int hΩ hS hS' hSS hξ.1.continuous
  obtain ⟨w, -, hw, -⟩ := tst_vv hΩ hξ.1 0
  have h1 := wbl hΩ hT hy (((gr Ω).comp_memLp' hm)) hS h hξ
  refine ⟨a1, b1, c1, ?_, ?_⟩
  · have h2 : MemLp (fun x => ξ (0, x)) 2 (𝓛 Ω) := (Lp.memLp (inc Ω w)).ae_eq hw
    exact (Lp.memLp y0).integrable_mul h2
  · refine Eq.trans ?_ h1
    refine Eq.trans ?_ (congr_arg₂ (· - ·) (congr_arg₂ (· + ·) (congr_arg Neg.neg a2) b2) c2)
    simp only [neg_mul]
    exact (integral_sub (a1.neg.add b1) c1).trans
      (congr_arg (· - _) ((integral_add a1.neg b1).trans (congr_arg (· + _) (integral_neg _))))

/-- Products of `L²` functions with bounded continuous functions. -/
private lemma fib_bd {a c : Sp 3 → ℝ} (ha : MemLp a 2 (𝓛 Ω)) {q : ℝ → ℝ}
    (hq : Continuous q) (hb : ∃ H, 0 ≤ H ∧ ∀ r, |q r| ≤ H)
    (hc : AEStronglyMeasurable c (𝓛 Ω)) :
    MemLp (fun x => a x * q (c x)) 2 (𝓛 Ω) := by
  obtain ⟨H, -, hH⟩ := hb
  refine ha.of_le_mul (c := H)
    (ha.aestronglyMeasurable.mul (hq.comp_aestronglyMeasurable hc)) (.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hH _) (norm_nonneg _)

private lemma fib_sf (hΩ : Dm Ω) (hp : Asm p) (a b : HH Ω) :
    Sf p Ω a b =ᵐ[𝓛 Ω] (fun x => (p.P * a x - p.A) * p.h (b x)) ∧
    Ss p Ω a b =ᵐ[𝓛 Ω]
      fun x => -p.C * a x * p.h (b x) + p.B * (p.sB - a x) := by
  have := conv_finite hΩ.2.1
  have h1 := Lp.memLp a
  have h2 := (Lp.memLp b).aestronglyMeasurable
  exact ⟨mk_ae (fib_bd ((h1.const_mul p.P).sub (memLp_const p.A)) hp.hc hp.hb h2),
    mk_ae ((fib_bd (h1.const_mul (-p.C)) hp.hc hp.hb h2).add
      (((memLp_const p.sB).sub h1).const_mul p.B))⟩

private theorem fin_bal (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hf : Rp Ω T f φ) (hg : Rp Ω T g μ) (hn : Rp Ω T n σ) :
    WeakBalance Ω T f.value g.gradient (fun z => (p.P * n.value z - p.A) * p.h (f.value z))
      (inc Ω φ0) ∧
    WeakBalance Ω T n.value n.gradient
      (fun z => -p.C * n.value z * p.h (f.value z) + p.B * (p.sB - n.value z)) σ0 := by
  obtain ⟨s1, s2⟩ := reg_mem hΩ hp h
  have hns : ∀ᵐ t ∂tm T, (fun x => n.value (t, x)) =ᵐ[𝓛 Ω] s t := by
    filter_upwards [hn.1, h.sσ] with t h1 h2
    rw [h2]
    exact h1
  have hh := hp.hc.comp_aestronglyMeasurable f.value_measurable
  constructor
  · refine fib_wb hΩ hT ((inc Ω).comp_memLp' h.mφ) h.mμ s1 h.φe f.value_measurable hf.1
      g.gradient_measurable hg.2
      (((n.value_measurable.const_mul p.P).sub aestronglyMeasurable_const).mul hh) ?_
    filter_upwards [hns, hf.1] with t h1 h2
    filter_upwards [h1, h2, (fib_sf hΩ hp (s t) (inc Ω (φ t))).1] with x h1 h2 h3
    rw [h3, ← h1, ← h2]
  · refine fib_wb hΩ hT h.ms h.mσ s2 h.σe n.value_measurable hns
      n.gradient_measurable hn.2 (((n.value_measurable.const_mul (-p.C)).mul hh).add
        ((aestronglyMeasurable_const.sub n.value_measurable).const_mul p.B)) ?_
    filter_upwards [hns, hf.1] with t h1 h2
    filter_upwards [h1, h2, (fib_sf hΩ hp (s t) (inc Ω (φ t))).2] with x h1 h2 h3
    rw [h3, ← h1, ← h2]

/-- Inner products of gradients as integrals. -/
private lemma fib_gg (a b : KK Ω) :
    Integrable (fun x => ∑ i, a i x * b i x) (𝓛 Ω) ∧
      ⟪a, b⟫ = ∫ x in Ω, ∑ i, a i x * b i x := by
  have h1 : ∀ i ∈ Finset.univ, Integrable (fun x => a i x * b i x) (𝓛 Ω) :=
    fun i _ => (Lp.memLp (a i)).integrable_mul (Lp.memLp (b i))
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  rw [PiLp.inner_apply, integral_finsetSum _ h1]
  exact Finset.sum_congr rfl fun i _ => hh_inner (a i) (b i)

/-- The chemical potential at a fixed time, tested with a function on the domain. -/
private lemma fib_sl {m W w : HH Ω} {a c : KK Ω} (h : ⟪m, w⟫ = ⟪a, c⟫ + ⟪W, w⟫)
    {m' W' w' : Sp 3 → ℝ} {a' c' : Fin 3 → Sp 3 → ℝ} (h1 : m' =ᵐ[𝓛 Ω] m)
    (h2 : ∀ i, a' i =ᵐ[𝓛 Ω] a i) (h3 : W' =ᵐ[𝓛 Ω] W)
    (h4 : ∀ᵐ x ∂𝓛 Ω, w x = w' x)
    (h5 : ∀ i, ∀ᵐ x ∂𝓛 Ω, c i x = c' i x) :
    ∫ x in Ω, (m' x * w' x - ∑ i, a' i x * c' i x - W' x * w' x) = 0 := by
  have i1 : Integrable (fun x => m x * w x) (𝓛 Ω) :=
    (Lp.memLp m).integrable_mul (Lp.memLp w)
  obtain ⟨i2, e2⟩ := fib_gg a c
  have i3 : Integrable (fun x => W x * w x) (𝓛 Ω) :=
    (Lp.memLp W).integrable_mul (Lp.memLp w)
  have h6 : ∫ x in Ω, (m x * w x - ∑ i, a i x * c i x - W x * w x) = 0 := by
    have i4 : Integrable (fun x => m x * w x - ∑ i, a i x * c i x) (𝓛 Ω) := i1.sub i2
    rw [integral_sub i4 i3, integral_sub i1 i2, ← hh_inner, ← hh_inner, ← e2, h]
    ring
  refine Eq.trans (integral_congr_ae ?_) h6
  filter_upwards [h1, ae_all_iff.2 h2, h3, h4, ae_all_iff.2 h5] with x h1 h2 h3 h4 h5
  rw [h1, h3, h4, Finset.sum_congr rfl fun i _ => by rw [h2 i, ← h5 i]]

/-- Slices of the right-hand side of the equation of the chemical potential. -/
private lemma fib_ws (lam : ℝ) {b : ℝ → ℝ} {u v : HH Ω} {u' v' : Sp 3 → ℝ}
    (h1 : u' =ᵐ[𝓛 Ω] u) (h2 : v' =ᵐ[𝓛 Ω] v)
    (h3 : MemLp (fun x => b (u x)) 2 (𝓛 Ω)) :
    (fun x => b (u' x) - lam * u' x - v' x) =ᵐ[𝓛 Ω]
      ((mk Ω fun x => b (u x)) - lam • u - v : HH Ω) := by
  filter_upwards [h1, h2, mk_ae h3, Lp.coeFn_sub ((mk Ω fun x => b (u x)) - lam • u) v,
    Lp.coeFn_sub (mk Ω fun x => b (u x)) (lam • u), Lp.coeFn_smul lam u] with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h6, h3, Pi.smul_apply, smul_eq_mul, h1, h2]

private theorem fin_chem (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hf : Rp Ω T f φ) (hg : Rp Ω T g μ) (hk : Rp Ω T k θ) :
    WeakChemicalPotential Ω T p.lam p.b f g k := by
  intro ξ hξ
  have _ := hT
  have mφ : MemLp (fun t => inc Ω (φ t)) 2 (tm T) := (inc Ω).comp_memLp' h.mφ
  have mμ : MemLp (fun t => inc Ω (μ t)) 2 (tm T) := (inc Ω).comp_memLp' h.mμ
  have mθ : MemLp (fun t => inc Ω (θ t)) 2 (tm T) := (inc Ω).comp_memLp' h.mθ
  obtain ⟨a1, -⟩ := cyl_int hΩ mμ g.value_measurable hg.1 hξ.1.continuous
  obtain ⟨b1, -⟩ := fib_flux hΩ h.mφ f.gradient_measurable hf.2 hξ.1
  have hWm : AEStronglyMeasurable (fun z => p.b (f.value z) - p.lam * f.value z - k.value z)
      (cylinderMeasure Ω T) :=
    (((b_cont hp).comp_aestronglyMeasurable f.value_measurable).sub
      (f.value_measurable.const_mul p.lam)).sub k.value_measurable
  have hWs : ∀ᵐ t ∂tm T, (fun x => p.b (f.value (t, x)) - p.lam * f.value (t, x) -
      k.value (t, x)) =ᵐ[𝓛 Ω]
      ((mk Ω fun x => p.b (inc Ω (φ t) x)) - p.lam • inc Ω (φ t) - inc Ω (θ t) : HH Ω) := by
    filter_upwards [hf.1, hk.1, h.bL.2] with t h1 h2 h3 using fib_ws p.lam h1 h2 h3
  obtain ⟨c1, -⟩ := cyl_int hΩ ((h.bL.1.sub (mφ.const_smul p.lam)).sub mθ) hWm hWs
    hξ.1.continuous
  refine ⟨a1, b1, c1, ?_⟩
  refine (integral_prod (μ := tm T) (ν := 𝓛 Ω) _ ((a1.sub b1).sub c1)).trans ?_
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hg.1, ae_all_iff.2 hf.2, hWs, h.μe] with t h1 h2 h3 h4
  obtain ⟨w, -, hw, hw'⟩ := tst_vv hΩ hξ.1 t
  exact fib_sl (h4 w) h1 h2 h3 hw hw'

/-- Functionals `v ↦ ⟪x, A v⟫` depend linearly and continuously on `x`. -/
private lemma fib_L {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] X) :
    ∃ G : X →L[ℝ] (V →L[ℝ] ℝ), ∀ x v, G x v = ⟪x, A v⟫ :=
  ⟨((ContinuousLinearMap.compL ℝ V X ℝ).flip A).comp (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ),
    fun _ _ => rfl⟩

private theorem fin_dual (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    {e : VV Ω ≃L[ℝ] H1 Ω} (he : ∀ v, valueMap Ω (e v) = inc Ω v)
    (he' : ∀ v i, (e v).val.snd i = gr Ω v i) :
    InH1Dual Ω T (fun t => e (φ t)) ∧ InL2H2 Ω T (fun t => e (φ t)) := by
  have hinc : MemLp (fun t => inc Ω (φ t)) 2 (tm T) := (inc Ω).comp_memLp' h.mφ
  have hgr : MemLp (fun t => gr Ω (μ t)) 2 (tm T) := (gr Ω).comp_memLp' h.mμ
  constructor
  · obtain ⟨G0, hG0⟩ := fib_L ((inc Ω).comp (e.symm : H1 Ω →L[ℝ] VV Ω))
    obtain ⟨G1, hG1⟩ := fib_L ((gr Ω).comp (e.symm : H1 Ω →L[ℝ] VV Ω))
    have h0 : ∀ (u : VV Ω) (v : H1 Ω), dualValue Ω (e u) v = ⟪inc Ω u, inc Ω (e.symm v)⟫ := by
      intro u v
      rw [← he u, ← he (e.symm v), e.apply_symm_apply]
      rfl
    have h1 : (fun t => dualValue Ω (e (φ t))) = fun t => G0 (inc Ω (φ t)) :=
      funext fun t => ContinuousLinearMap.ext fun v => (h0 _ v).trans (hG0 _ v).symm
    obtain ⟨s1, -⟩ := reg_mem hΩ hp h
    refine ⟨by rw [h1]; exact G0.comp_memLp' hinc,
      fun t => -G1 (gr Ω (μ t)) + G0 (Sf p Ω (s t) (inc Ω (φ t))),
      (G1.comp_memLp' hgr).neg.add (G0.comp_memLp' s1), fun v η h2 h3 h4 => ?_⟩
    have h5 := wbl_dual hT hinc hgr s1 h.φe (e.symm v) h2 h3 h4
    have h6 : ∀ t, (-G1 (gr Ω (μ t)) + G0 (Sf p Ω (s t) (inc Ω (φ t)))) v =
        -⟪gr Ω (μ t), gr Ω (e.symm v)⟫ + ⟪Sf p Ω (s t) (inc Ω (φ t)), inc Ω (e.symm v)⟫ :=
      fun t => congr_arg₂ (-· + ·) (hG1 _ v) (hG0 _ v)
    simp only [h0, h6]
    exact h5
  · obtain ⟨w, hw⟩ := reg_h2 hΩ hp hT h
    refine ⟨(e : VV Ω →L[ℝ] H1 Ω).comp_memLp' h.mφ, fun i t => e (w i t), fun i =>
      ⟨(e : VV Ω →L[ℝ] H1 Ω).comp_memLp' (hw i).1, ?_⟩⟩
    filter_upwards [(hw i).2] with t ht
    exact (he (w i t)).trans (ht.trans (he' (φ t) i).symm)

end

/-! ### The entropy inequality and the integrability classes -/

section

variable {Ω : Set (Sp 3)} {p : Par} {T : ℝ}
variable {φ0 : VV Ω} {θ0 : Sp 3 → ℝ} {σ0 : HH Ω} {φ μ θ l z σ : ℝ → VV Ω} {s : ℝ → HH Ω}
  {f g k n : SobolevField Ω T}

/-- Pointwise properties on the cylinder from the slices. -/
private theorem fie_ae {P : ℝ → Prop} (hP : MeasurableSet {r | P r}) {u : ℝ × Sp 3 → ℝ}
    (hu : AEStronglyMeasurable u ((tm T).prod (𝓛 Ω)))
    (h : ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, P (u (t, x))) :
    ∀ᵐ y ∂(tm T).prod (𝓛 Ω), P (u y) := by
  have h1 := hu.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ y ∂(tm T).prod (𝓛 Ω), y ∈ hu.mk u ⁻¹' {r | P r} := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hu.stronglyMeasurable_mk.measurable hP)).2 ?_
    filter_upwards [h, h2] with t ht h2t
    filter_upwards [ht, h2t] with x hx h2x
    change P (hu.mk u (t, x))
    rwa [← h2x]
  filter_upwards [h1, h3] with y hy hy'
  rw [hy]
  exact hy'

/-- Square integrability on the cylinder from the trajectory. -/
private theorem fie_l2 {y : ℝ → HH Ω} (hy : MemLp y 2 (tm T)) {F : ℝ × Sp 3 → ℝ}
    (hF : AEStronglyMeasurable F ((tm T).prod (𝓛 Ω)))
    (h : ∀ᵐ t ∂tm T, (fun x => F (t, x)) =ᵐ[𝓛 Ω] y t) :
    MemLp F 2 ((tm T).prod (𝓛 Ω)) := by
  refine (memLp_two_iff_integrable_sq hF).2 (cyl_one (hF.pow 2) ?_ ?_ ?_)
  · exact .of_forall fun t => .of_forall fun x => sq_nonneg _
  · filter_upwards [h] with t ht
    exact ((memLp_congr_ae ht).2 (Lp.memLp (y t))).integrable_sq
  · refine hy.norm.integrable_sq.congr ?_
    filter_upwards [h] with t ht
    rw [← real_inner_self_eq_norm_sq, hh_inner]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [show F (t, x) = y t x from hx, sq]

private theorem fie_inc {y : ℝ → VV Ω} (hy : MemLp y 2 (tm T)) :
    MemLp (fun t => inc Ω (y t)) 2 (tm T) := (inc Ω).comp_memLp' hy

/-- Products with continuous functions. -/
private theorem fie_mb (hΩ : Dm Ω) {F ψ : ℝ × Sp 3 → ℝ}
    (hF : Integrable F ((tm T).prod (𝓛 Ω))) (hψ : Continuous ψ) :
    Integrable (fun y => F y * ψ y) ((tm T).prod (𝓛 Ω)) := by
  have hc : IsCompact (Icc 0 T ×ˢ closure Ω) := isCompact_Icc.prod hΩ.2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  refine hF.mul_bdd (c := C) hψ.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.1.measurableSet)] with y hy
  exact hC y ⟨Ioo_subset_Icc_self hy.1, subset_closure hy.2⟩

private theorem fie_sq {q k : ℝ} (hk : 0 < k) : k ^ q = k ^ (q / 2) * k ^ (q / 2) := by
  rw [← Real.rpow_add hk, add_halves]

private theorem fie_a {q k : ℝ} (hq : q ≠ 0) (hk : 0 < k) (G : ℝ) :
    conductivity q k * G / k =
      G / k + 2 / q * k ^ (q / 2) * (q / 2 * k ^ (q / 2) * (G / k)) := by
  change (1 + k ^ q) * G / k = _
  rw [fie_sq hk]
  field_simp

private theorem fie_b {q k : ℝ} (hq : q ≠ 0) (hk : 0 < k) (G : Fin 3 → ℝ) :
    conductivity q k * (∑ i, G i ^ 2) / k ^ 2 =
      ∑ i, (G i / k) ^ 2 + 4 / q ^ 2 * ∑ i, (q / 2 * k ^ (q / 2) * (G i / k)) ^ 2 := by
  change (1 + k ^ q) * _ / k ^ 2 = _
  rw [fie_sq hk]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- Pointwise form of the chain rules. -/
private theorem fie_pt {q K L Z : ℝ} {G A B : Fin 3 → ℝ} (h1 : K = Real.exp L)
    (h2 : Z = Real.exp (q / 2 * L)) (h3 : ∀ i, G i = deriv Real.exp L * A i ∧
      B i = deriv (fun r => Real.exp (q / 2 * r)) L * A i) :
    0 < K ∧ Real.log K = L ∧ K = Real.exp L ∧ K ^ (q / 2) = Z ∧
      ∀ i, G i / K = A i ∧ q / 2 * K ^ (q / 2) * (G i / K) = B i := by
  have e3 : K ^ (q / 2) = Z := by rw [h1, h2, ← Real.exp_mul, mul_comm]
  have e4 : ∀ i, G i / K = A i := fun i => by
    rw [(h3 i).1, Real.deriv_exp, h1, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have e5 : deriv (fun r => Real.exp (q / 2 * r)) L = q / 2 * Real.exp (q / 2 * L) := by
    have := (((hasDerivAt_id L).const_mul (q / 2)).exp).deriv
    simp only [id, mul_one] at this
    rw [this, mul_comm]
  refine ⟨h1 ▸ Real.exp_pos _, by rw [h1, Real.log_exp], h1, e3, fun i => ⟨e4 i, ?_⟩⟩
  rw [e4 i, (h3 i).2, e5, e3, h2]

private theorem fie_q {q K x : ℝ} {G A B : Fin 3 → ℝ} (hq : q ≠ 0) (hk : 0 < K)
    (h : ∀ i, G i / K = A i ∧ q / 2 * K ^ (q / 2) * (G i / K) = B i) :
    conductivity q K * (∑ i, G i ^ 2) / K ^ 2 * x =
      (∑ i, A i ^ 2 + 4 / q ^ 2 * ∑ i, B i ^ 2) * x := by
  rw [fie_b hq hk, Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h i).2,
    Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h i).1]

private theorem fie_j {q K Z : ℝ} {G A B X : Fin 3 → ℝ} (hq : q ≠ 0) (hk : 0 < K)
    (hZ : K ^ (q / 2) = Z)
    (h : ∀ i, G i / K = A i ∧ q / 2 * K ^ (q / 2) * (G i / K) = B i) :
    ∑ i, conductivity q K * G i / K * X i = ∑ i, (A i + 2 / q * Z * B i) * X i :=
  Finset.sum_congr rfl fun i _ => by rw [fie_a hq hk, (h i).2, (h i).1, hZ]

private theorem fie_sl (hΩ : Dm Ω) (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s) (hk : Rp Ω T k θ) :
    ∀ᵐ t ∂tm T, ∀ᵐ x ∂𝓛 Ω, 0 < k.value (t, x) ∧
      Real.log (k.value (t, x)) = inc Ω (l t) x ∧
      k.value (t, x) = Real.exp (inc Ω (l t) x) ∧
      k.value (t, x) ^ (p.q / 2) = inc Ω (z t) x ∧
      ∀ i, k.gradient i (t, x) / k.value (t, x) = gr Ω (l t) i x ∧
        p.q / 2 * k.value (t, x) ^ (p.q / 2) * (k.gradient i (t, x) / k.value (t, x)) =
          gr Ω (z t) i x := by
  filter_upwards [h.θl, hk.1, ae_all_iff.2 hk.2] with t ht h1 h2
  have a := fun i => chn_loc hΩ (f := Real.exp) Real.contDiff_exp (ht.mono fun x hx => hx.1) i
  have b := fun i => chn_loc hΩ (f := fun r => Real.exp (p.q / 2 * r)) (by fun_prop)
    (ht.mono fun x hx => hx.2) i
  filter_upwards [ht, h1, ae_all_iff.2 h2, ae_all_iff.2 a, ae_all_iff.2 b] with x hx e1 e2 a b
  exact fie_pt (e1.trans hx.1) hx.2 fun i => ⟨(e2 i).trans (a i), b i⟩

private theorem fie_int (hΩ : Dm Ω) (hp : Asm p) (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hf : Rp Ω T f φ) (hg : Rp Ω T g μ) (hk : Rp Ω T k θ) :
    Integrable (fun y => Real.log (k.value y) + f.value y) (cylinderMeasure Ω T) ∧
    (∀ i, Integrable (entropyFlux Ω T p.q k i) (cylinderMeasure Ω T)) ∧
    Integrable (fun y => (∑ i, (g.gradient i y) ^ 2) / k.value y) (cylinderMeasure Ω T) ∧
    Integrable (fun y => conductivity p.q (k.value y) * (∑ i, (k.gradient i y) ^ 2) /
      (k.value y) ^ 2) (cylinderMeasure Ω T) := by
  have := phv_fin hΩ
  have hq : p.q ≠ 0 := by linarith [hp.q2]
  have hs := fie_sl hΩ h hk
  have mk' : AEStronglyMeasurable k.value ((tm T).prod (𝓛 Ω)) := k.value_measurable
  have mg : ∀ i, AEStronglyMeasurable (k.gradient i) ((tm T).prod (𝓛 Ω)) :=
    k.gradient_measurable
  have mm : ∀ i, AEStronglyMeasurable (g.gradient i) ((tm T).prod (𝓛 Ω)) :=
    g.gradient_measurable
  have mz : AEStronglyMeasurable (fun y => k.value y ^ (p.q / 2))
      ((tm T).prod (𝓛 Ω)) := (mk'.aemeasurable.pow_const _).aestronglyMeasurable
  have ml : ∀ i, AEStronglyMeasurable (fun y => k.gradient i y / k.value y)
      ((tm T).prod (𝓛 Ω)) := fun i =>
    ((mg i).aemeasurable.div mk'.aemeasurable).aestronglyMeasurable
  have pos : ∀ᵐ y ∂(tm T).prod (𝓛 Ω), 0 < k.value y :=
    fie_ae measurableSet_Ioi mk' (hs.mono fun t ht => ht.mono fun x hx => hx.1)
  have hL := fie_l2 (F := fun y => Real.log (k.value y)) (fie_inc h.ml)
    (Real.measurable_log.comp_aemeasurable mk'.aemeasurable).aestronglyMeasurable
    (hs.mono fun t ht => ht.mono fun x hx => hx.2.1)
  have hF := fie_l2 (fie_inc h.mφ) f.value_measurable hf.1
  have hZ := fie_l2 (F := fun y => k.value y ^ (p.q / 2)) (fie_inc h.mz) mz
    (hs.mono fun t ht => ht.mono fun x hx => hx.2.2.2.1)
  have hl := fun i => fie_l2 (F := fun y => k.gradient i y / k.value y) (fib_kk h.ml i) (ml i)
    (hs.mono fun t ht => ht.mono fun x hx => (hx.2.2.2.2 i).1)
  have hz := fun i => fie_l2 (F := fun y => p.q / 2 * k.value y ^ (p.q / 2) *
      (k.gradient i y / k.value y)) (fib_kk h.mz i) ((mz.const_mul _).mul (ml i))
    (hs.mono fun t ht => ht.mono fun x hx => (hx.2.2.2.2 i).2)
  refine ⟨(hL.add hF).integrable (by norm_num), fun i => ?_, ?_, ?_⟩
  · have h1 := ((hl i).integrable (by norm_num)).add
      ((hZ.integrable_mul (hz i)).const_mul (2 / p.q))
    refine h1.congr ?_
    filter_upwards [pos] with y hy
    refine Eq.trans ?_ (fie_a hq hy (k.gradient i y)).symm
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · have e : ∀ᵐ t ∂tm T, (fun x => (∑ i, (g.gradient i (t, x)) ^ 2) / k.value (t, x))
        =ᵐ[𝓛 Ω]
          fun x => Real.exp (-inc Ω (l t) x) * ∑ i, gr Ω (μ t) i x ^ 2 := by
      filter_upwards [hs, ae_all_iff.2 hg.2] with t ht h2
      filter_upwards [ht, ae_all_iff.2 h2] with x hx h2
      rw [hx.2.2.1, Real.exp_neg, div_eq_inv_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h2 i))
    refine cyl_one ?_ ?_ ?_ ?_
    · exact ((Finset.aemeasurable_fun_sum _ fun i _ => (mm i).aemeasurable.pow_const 2).div
        mk'.aemeasurable).aestronglyMeasurable
    · filter_upwards [hs] with t ht
      filter_upwards [ht] with x hx
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hx.1.le
    · filter_upwards [e, h.pr.1] with t e1 e2 using e2.congr e1.symm
    · exact h.pr.2.congr (e.mono fun t ht => (integral_congr_ae ht).symm)
  · have h1 := (integrable_finsetSum Finset.univ fun i _ => (hl i).integrable_sq).add
      ((integrable_finsetSum Finset.univ fun i _ => (hz i).integrable_sq).const_mul (4 / p.q ^ 2))
    refine h1.congr ?_
    filter_upwards [pos] with y hy
    exact (fie_b hq hy fun i => k.gradient i y).symm

/-- The integrals of the entropy inequality over a slice. -/
private theorem fie_s (hq : p.q ≠ 0) (ξ : ℝ × Sp 3 → ℝ) {t : ℝ}
    (hs : ∀ᵐ x ∂𝓛 Ω, 0 < k.value (t, x) ∧
      Real.log (k.value (t, x)) = inc Ω (l t) x ∧
      k.value (t, x) = Real.exp (inc Ω (l t) x) ∧
      k.value (t, x) ^ (p.q / 2) = inc Ω (z t) x ∧
      ∀ i, k.gradient i (t, x) / k.value (t, x) = gr Ω (l t) i x ∧
        p.q / 2 * k.value (t, x) ^ (p.q / 2) * (k.gradient i (t, x) / k.value (t, x)) =
          gr Ω (z t) i x)
    (h1 : (fun x => f.value (t, x)) =ᵐ[𝓛 Ω] inc Ω (φ t))
    (h2 : ∀ i, (fun x => g.gradient i (t, x)) =ᵐ[𝓛 Ω] gr Ω (μ t) i) :
    (∫ x in Ω, -(Real.log (k.value (t, x)) + f.value (t, x)) * testTimeDeriv ξ (t, x) =
      -∫ x in Ω, (inc Ω (l t) x + inc Ω (φ t) x) * dT ξ t x) ∧
    (∫ x in Ω, fluxTest (entropyFlux Ω T p.q k) ξ (t, x) =
      JJ Ω p.q (l t) (z t) (dX ξ t)) ∧
    (∫ x in Ω, (∑ i, (g.gradient i (t, x)) ^ 2) / k.value (t, x) * ξ (t, x) =
      ∫ x in Ω, Real.exp (-inc Ω (l t) x) * (∑ i, gr Ω (μ t) i x ^ 2) * ξ (t, x)) ∧
    (∫ x in Ω, conductivity p.q (k.value (t, x)) * (∑ i, (k.gradient i (t, x)) ^ 2) /
      (k.value (t, x)) ^ 2 * ξ (t, x) = PP Ω p.q (l t) (z t) fun x => ξ (t, x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hs, h1] with x hx h1
    rw [hx.2.1, show f.value (t, x) = _ from h1, neg_mul]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    exact fie_j hq hx.1 hx.2.2.2.1 hx.2.2.2.2
  · refine integral_congr_ae ?_
    filter_upwards [hs, ae_all_iff.2 h2] with x hx h2
    have e : ∑ i, (g.gradient i (t, x)) ^ 2 = ∑ i, gr Ω (μ t) i x ^ 2 :=
      Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h2 i)
    rw [e, hx.2.2.1, Real.exp_neg, div_eq_inv_mul]
  · refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    exact fie_q hq hx.1 hx.2.2.2.2

/-- Fubini's theorem for the terms of the entropy inequality. -/
private theorem fie_split (hΩ : Dm Ω) {A B D P Q : ℝ × Sp 3 → ℝ}
    (hA : Integrable A ((tm T).prod (𝓛 Ω)))
    (hB : Integrable B ((tm T).prod (𝓛 Ω)))
    (hP : Integrable P ((tm T).prod (𝓛 Ω)))
    (hQ : Integrable Q ((tm T).prod (𝓛 Ω))) (hD : ∀ y, D y = P y + Q y) :
    ∫ y, A y + B y - D y ∂(tm T).prod (𝓛 Ω) =
      ∫ t, ((∫ x in Ω, A (t, x)) + (∫ x in Ω, B (t, x)) - (∫ x in Ω, Q (t, x)) -
        ∫ x in Ω, P (t, x)) ∂tm T := by
  have := phv_fin hΩ
  simp only [hD]
  refine (integral_prod _ ((hA.add hB).sub (hP.add hQ))).trans (integral_congr_ae ?_)
  filter_upwards [hA.prod_right_ae, hB.prod_right_ae, hP.prod_right_ae, hQ.prod_right_ae]
    with t a b c d
  have e1 := integral_sub (a.add b) (c.add d)
  have e2 := integral_add a b
  have e3 := integral_add c d
  refine e1.trans ((congrArg₂ (· - ·) e2 e3).trans ?_)
  ring

private theorem fin_ent (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hf : Rp Ω T f φ) (hg : Rp Ω T g μ) (hk : Rp Ω T k θ)
    (hθl : Integrable (fun x => Real.log (θ0 x)) (𝓛 Ω)) :
    EntropyInequality Ω T p.q f g k (inc Ω φ0) θ0 := by
  have _ := hT
  have := phv_fin hΩ
  have hq : p.q ≠ 0 := by linarith [hp.q2]
  obtain ⟨i1, i2, i3, i4⟩ := fie_int hΩ hp h hf hg hk
  refine ⟨i1, i2, i3.add i4, fun ξ hξ hξ0 => ?_⟩
  have cT : Continuous (testTimeDeriv ξ) :=
    (hξ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cX : ∀ i : Fin 3, Continuous fun y => fderiv ℝ ξ y (0, EuclideanSpace.single i 1) :=
    fun i => (hξ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have j1 := fie_mb hΩ i1 cT
  have j2 : Integrable (fluxTest (entropyFlux Ω T p.q k) ξ)
      ((tm T).prod (𝓛 Ω)) :=
    integrable_finsetSum _ fun i _ => fie_mb hΩ (i2 i) (cX i)
  have j3 := fie_mb hΩ i3 hξ.1.continuous
  have j4 := fie_mb hΩ i4 hξ.1.continuous
  have j5 : Integrable (fun y => entropyProduction Ω T p.q g k y * ξ y)
      ((tm T).prod (𝓛 Ω)) := fie_mb hΩ (i3.add i4) hξ.1.continuous
  have j1' : Integrable (fun y => -(Real.log (k.value y) + f.value y) * testTimeDeriv ξ y)
      ((tm T).prod (𝓛 Ω)) := by
    simpa only [neg_mul] using j1.fun_neg
  have j0 : Integrable (fun x => (Real.log (θ0 x) + inc Ω φ0 x) * ξ (0, x))
      (𝓛 Ω) := by
    have c0 : Continuous fun x : Sp 3 => ξ (0, x) := hξ.1.continuous.comp (by fun_prop)
    obtain ⟨C, hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn c0.continuousOn
    refine (hθl.add ((Lp.memLp (inc Ω φ0)).integrable (by norm_num))).mul_bdd (c := C)
      c0.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    exact hC x (subset_closure hx)
  refine ⟨j1, j2, j5, j0, (h.ent ξ ⟨hξ, hξ0⟩).trans_eq ?_⟩
  refine Eq.trans (integral_congr_ae ?_)
    (fie_split hΩ j1' j2 j3 j4 fun y => add_mul _ _ (ξ y)).symm
  filter_upwards [fie_sl hΩ h hk, hf.1, ae_all_iff.2 hg.2] with t hs h1 h2
  obtain ⟨s1, s2, s3, s4⟩ := fie_s hq ξ hs h1 h2
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) s1 s2) s4) s3).symm

private theorem fin_reg (hΩ : Dm Ω) (hp : Asm p) (hT : 0 < T)
    (h : Lim p Ω T φ0 θ0 σ0 φ μ θ l z σ s)
    (hf : Rp Ω T f φ) (hk : Rp Ω T k θ) (hn : Rp Ω T n σ) :
    MixedLp Ω T 2 2 (fun z => p.b (f.value z)) ∧ MixedLp Ω T ∞ 1 k.value ∧
    MixedLp Ω T (ofReal p.q) (ofReal (3 * p.q)) k.value ∧
    (∀ᵐ z ∂cylinderMeasure Ω T, 0 < k.value z) ∧ MemLp n.value ∞ (cylinderMeasure Ω T) := by
  have _ := hT
  have := phv_fin hΩ
  have hs := fie_sl hΩ h hk
  have mk' : AEStronglyMeasurable k.value ((tm T).prod (𝓛 Ω)) := k.value_measurable
  refine ⟨⟨(b_cont hp).comp_aestronglyMeasurable f.value_measurable, ?_, ?_⟩,
    ⟨mk', ?_, ?_⟩, ⟨mk', ?_⟩, ?_, ?_⟩
  · filter_upwards [hf.1, h.bL.2] with t h1 h2
    exact h2.ae_eq (h1.mono fun x hx => (congrArg p.b hx).symm)
  · refine h.bL.1.norm.ae_eq ?_
    filter_upwards [hf.1, h.bL.2] with t h1 h2
    rw [Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_ae ((mk_ae h2).trans ?_))
    exact h1.mono fun x hx => (congrArg p.b hx).symm
  · filter_upwards [hk.1] with t h1
    exact ((memLp_congr_ae h1).2 (Lp.memLp (inc Ω (θ t)))).mono_exponent (by norm_num)
  · obtain ⟨K, hK⟩ := h.θ1
    have e : ∀ᵐ t ∂tm T, ∫ x in Ω, ‖k.value (t, x)‖ =
        (eLpNorm (fun x => k.value (t, x)) 1 (𝓛 Ω)).toReal := by
      filter_upwards [hk.1] with t h1
      have h2 : MemLp (fun x => k.value (t, x)) 1 (𝓛 Ω) :=
        ((memLp_congr_ae h1).2 (Lp.memLp (inc Ω (θ t)))).mono_exponent (by norm_num)
      have h3 := h2.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm h3, integral_norm_eq_lintegral_eNorm h3]
    refine MemLp.ae_eq e (memLp_top_of_bound mk'.norm.integral_prod_right' K ?_)
    filter_upwards [hK, hk.1, hs] with t h1 h2 h3
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
    filter_upwards [h2, h3] with x h2 h3
    rw [Real.norm_of_nonneg h3.1.le]
    exact h2
  · exact reg_z hΩ hp.q2 h.mz (u := fun t x => k.value (t, x))
      (hs.mono fun t ht => ht.mono fun x hx => ⟨hx.1, hx.2.2.2.1.symm⟩) mk'
  · exact fie_ae measurableSet_Ioi mk' (hs.mono fun t ht => ht.mono fun x hx => hx.1)
  · obtain ⟨K, hK⟩ := h.sb
    refine memLp_top_of_bound n.value_measurable K (fie_ae (P := fun r => ‖r‖ ≤ K)
      (measurableSet_le measurable_norm measurable_const) n.value_measurable ?_)
    filter_upwards [hn.1, h.sσ, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
    filter_upwards [h1, hK t (Ioo_subset_Icc_self h3)] with x h1 h4
    rw [show n.value (t, x) = _ from h1, ← h2]
    exact h4

end

/-! ### Assembly -/

section

/-- The nutrient has a continuous representative in `L²(Ω)`. -/
private theorem main_nut {Ω : Set (Sp 3)} {T : ℝ} {σ0 : HH Ω} {s : ℝ → HH Ω} {σ : ℝ → VV Ω}
    {e : VV Ω ≃L[ℝ] H1 Ω} (he : ∀ v, valueMap Ω (e v) = inc Ω v) {n : SobolevField Ω T}
    (hn : n.lift = fun t => e (σ t)) (h1 : ContinuousOn s (Icc 0 T)) (h2 : s 0 = σ0)
    (h3 : ∀ᵐ t ∂tm T, s t = inc Ω (σ t)) :
    ∃ v : ℝ → SpatialL2 Ω, ContinuousOn v (Icc 0 T) ∧ v 0 = σ0 ∧
      ∀ᵐ t ∂timeMeasure T, valueMap Ω (n.lift t) = v t := by
  refine ⟨s, h1, h2, ?_⟩
  rw [hn]
  have h4 : ∀ᵐ t ∂tm T, valueMap Ω (e (σ t)) = s t := by
    filter_upwards [h3] with t ht
    rw [he, ht]
  exact h4

/-- Fields with a given lift represent the trajectory. -/
private theorem main_rp {Ω : Set (Sp 3)} {T : ℝ} {e : VV Ω ≃L[ℝ] H1 Ω}
    (he : ∀ v, valueMap Ω (e v) = inc Ω v) (he' : ∀ v i, (e v).val.snd i = gr Ω v i)
    {f : SobolevField Ω T} {y : ℝ → VV Ω} (hf : f.lift = fun t => e (y t)) : Rp Ω T f y := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := f.value_lift
    simp only [hf, he] at h1
    exact h1
  · have h1 := f.gradient_lift i
    simp only [hf, he'] at h1
    exact h1

/-- Existence for data given by a parameter structure. -/
private theorem main_ex {Ω : Set (Sp 3)} (hΩ : Dm Ω) {p : Par} (hp : Asm p) {T : ℝ} (hT : 0 < T)
    (φ₀ : H1 Ω) (θ₀ : Sp 3 → ℝ) (σ₀ : HH Ω)
    (h1 : Integrable (fun x => p.F (valueMap Ω φ₀ x)) (𝓛 Ω))
    (h2 : ∀ᵐ x ∂𝓛 Ω, 0 < θ₀ x) (h3 : Integrable θ₀ (𝓛 Ω))
    (h4 : Integrable (fun x => Real.log (θ₀ x)) (𝓛 Ω))
    (h5 : ∀ᵐ x ∂𝓛 Ω, 0 ≤ σ₀ x ∧ σ₀ x ≤ 1) :
    ∃ φ μ θ σ : SobolevField Ω T, IsWeakEntropySolution Ω T p.P p.A p.B p.C p.sB p.lam p.q p.b p.h
      φ₀ θ₀ σ₀ φ μ θ σ := by
  obtain ⟨e, he, he'⟩ := bri Ω
  obtain ⟨φ0, rfl⟩ := e.surjective φ₀
  have hv0 : valueMap Ω (e φ0) = inc Ω φ0 := he φ0
  rw [hv0] at h1
  obtain ⟨φ, μ, θ, l, z, σ, s, hL⟩ := lim_ex hΩ hp hT φ0 θ₀ σ₀ h1 h2 h3 h4 h5
  obtain ⟨f, hf, hf2⟩ := fld hΩ he he' hL.mφ
  obtain ⟨g, hg, hg2⟩ := fld hΩ he he' hL.mμ
  obtain ⟨k, hk, hk2⟩ := fld hΩ he he' hL.mθ
  obtain ⟨n, hn, hn2⟩ := fld hΩ he he' hL.mσ
  have rf := main_rp he he' hf
  have rg := main_rp he he' hg
  have rk := main_rp he he' hk
  have rn := main_rp he he' hn
  obtain ⟨b1, b2⟩ := fin_bal hΩ hp hT hL rf rg rn
  obtain ⟨r1, r2, r3, r4, r5⟩ := fin_reg hΩ hp hT hL rf rk rn
  obtain ⟨d1, d2⟩ := fin_dual hΩ hp hT hL he he'
  have c1 : ContinuousOn f.lift (Icc 0 T) := by
    rw [hf]
    exact e.continuous.comp_continuousOn (reg_phi hΩ hp hT hL)
  have c2 : f.lift 0 = e φ0 := by
    rw [hf]
    exact congrArg e hL.φi
  have ent := fin_ent hΩ hp hT hL rf rg rk h4
  rw [← hv0] at b1 ent
  rw [← hf] at d1 d2
  exact ⟨f, g, k, n, c1, d1, d2, r1, hg2, hk2, r2, r3, r4,
    main_nut he hn (reg_sig hΩ hp hT hL) hL.si hL.sσ, hn2, r5, c2, b1,
    fin_chem hΩ hp hT hL rf rg rk, b2, ent⟩

/-- The assumptions of the model. -/
private theorem main_asm (P A B C σB lam q cβ k φLower : ℝ) (F β h : ℝ → ℝ)
    (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hσB : 0 < σB ∧ σB < 1) (hlam : 0 ≤ lam)
    (hF_positive : ∀ r, 0 < F r)
    (hF_deriv : ∀ r, HasDerivAt F (β r - lam * r) r)
    (hβ_monotone : Monotone β) (hβ_zero : β 0 = 0)
    (hcβ : 0 < cβ) (hk : 0 < k)
    (hβ_upper : ∀ r, |β r| ≤ cβ * (1 + F r))
    (hβ_lower : ∀ r, k * |r| ≤ |β r|)
    (hh_C1 : ContDiff ℝ 1 h) (hh_monotone : Monotone h) (hh_one : ∀ r, 1 ≤ r → h r = 1)
    (hh_lower : ∀ r, r ≤ φLower → h r = h φLower)
    (hq : 2 ≤ q) : Asm ⟨P, A, B, C, σB, lam, q, F, β, h⟩ := by
  refine ⟨hP, hA, hB, hC, hσB, hlam, hq, hF_positive, hF_deriv, hβ_monotone, hβ_zero,
    ⟨max cβ (cβ / k), lt_max_of_lt_left hcβ, fun r => ?_⟩, hh_C1.continuous,
    ⟨max 1 |h φLower|, by positivity, fun r => ?_⟩⟩
  · have h1 : (0 : ℝ) ≤ 1 + F r := by linarith [hF_positive r]
    refine ⟨(hβ_upper r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1), ?_⟩
    have h2 : |r| ≤ cβ / k * (1 + F r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
      exact (hβ_lower r).trans (hβ_upper r)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1)
  · rw [abs_le]
    constructor
    · have h1 : h φLower ≤ h r := by
        rcases le_total r φLower with h2 | h2
        · exact (hh_lower r h2).ge
        · exact hh_monotone h2
      linarith [neg_abs_le (h φLower), le_max_right 1 |h φLower|]
    · have h1 : h r ≤ 1 := by
        rcases le_total r 1 with h2 | h2
        · exact (hh_monotone h2).trans (hh_one 1 le_rfl).le
        · exact (hh_one r h2).le
      exact h1.trans (le_max_left _ _)

end

end Aux

/-! ### The existence theorem -/

open MeasureTheory Set
open scoped ContDiff ENNReal

@[expose] public section

/-- Existence of a weak entropy solution of the non-isothermal Cahn–Hilliard tumor
model on every finite time interval. All advertised regularities are clauses of
`IsWeakEntropySolution`; the temperature equation is replaced by its entropy inequality.
Growth constants are positive. Initial `H¹` and `L²` data are represented by Sobolev
and Lebesgue equivalence classes; the nutrient bounds imply its `L²` membership on a
volume-one domain. Initial temperature enters through the initial entropy term.

Source: Erica Ipocoana, "On a non-isothermal Cahn-Hilliard model for tumor growth"
(2021), Section 2, system (3.1)–(3.4), Section 3.2, Definition 3.1 and Theorem 3.1,
https://doi.org/10.48550/arXiv.2102.13615. -/
theorem exists_weakEntropySolution (Ω : Set Space)
    (hΩ_open : IsOpen Ω) (hΩ_bounded : Bornology.IsBounded Ω)
    (hΩ_smooth : HasSmoothBoundary Ω) (hΩ_volume : volume Ω = 1)
    (P A B C σB lam q cβ k φLower : ℝ) (F β h : ℝ → ℝ)
    (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hσB : 0 < σB ∧ σB < 1) (hlam : 0 ≤ lam)
    (hF_positive : ∀ r, 0 < F r)
    (hF_deriv : ∀ r, HasDerivAt F (β r - lam * r) r)
    (hβ_monotone : Monotone β) (hβ_zero : β 0 = 0)
    (hcβ : 0 < cβ) (hk : 0 < k)
    (hβ_upper : ∀ r, |β r| ≤ cβ * (1 + F r))
    (hβ_lower : ∀ r, k * |r| ≤ |β r|)
    (hh_C1 : ContDiff ℝ 1 h) (hh_monotone : Monotone h)
    (hh_minus_one : h (-1) = 0) (hh_one : ∀ r, 1 ≤ r → h r = 1)
    (hφLower : φLower ≤ -1) (hh_lower : ∀ r, r ≤ φLower → h r = h φLower)
    (hq : 2 ≤ q) (φ₀ : H1 Ω) (θ₀ : Space → ℝ) (σ₀ : SpatialL2 Ω)
    (hφ₀_potential : Integrable (fun x => F (valueMap Ω φ₀ x)) (spatialMeasure Ω))
    (hθ₀_positive : ∀ᵐ x ∂spatialMeasure Ω, 0 < θ₀ x)
    (hθ₀_L1 : Integrable θ₀ (spatialMeasure Ω))
    (hlogθ₀_L1 : Integrable (fun x => Real.log (θ₀ x)) (spatialMeasure Ω))
    (hσ₀_bounds : ∀ᵐ x ∂spatialMeasure Ω, 0 ≤ σ₀ x ∧ σ₀ x ≤ 1) :
    ∀ T : ℝ, 0 < T → ∃ φ μ θ σ : SobolevField Ω T,
      IsWeakEntropySolution Ω T P A B C σB lam q β h φ₀ θ₀ σ₀ φ μ θ σ := by
  intro T hT
  have _ := And.intro hΩ_volume (And.intro hφLower hh_minus_one)
  have hp := main_asm P A B C σB lam q cβ k φLower F β h hP hA hB hC hσB hlam hF_positive hF_deriv
    hβ_monotone hβ_zero hcβ hk hβ_upper hβ_lower hh_C1 hh_monotone hh_one hh_lower hq
  exact main_ex (dmn hΩ_open hΩ_bounded hΩ_smooth) hp hT φ₀ θ₀ σ₀ hφ₀_potential hθ₀_positive
    hθ₀_L1 hlogθ₀_L1 hσ₀_bounds

end

end WantedExt.Biology.WeakEntropyTumorWanted
