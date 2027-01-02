/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Nonconstant steady states of chemotaxis–consumption with nutrient boundary inflow

The stationary chemotaxis–consumption problem with constant nutrient inflow across the
boundary, its Boltzmann reduction to a nonlocal Neumann problem, and the existence and
uniqueness of positive classical steady states above a mass threshold (for every positive
mass on a ball, where the states are radially symmetric with increasing convex profiles).
-/

@[expose] public section

namespace WantedExt.Biology.ChemotaxisConsumptionInflowWanted

open MeasureTheory Metric Set

/-- Divergence of a vector field, as the trace of its Jacobian. -/
noncomputable def divergence {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap

/-- The derivative of `V` within `s` at `x`, evaluated on the vector `ν x`. It uses the values of
`V` on `s` and its value at `x`. For `x ∈ ∂Ω`, `s = closure Ω` and `ν x` the outward unit normal,
this is the normal derivative `∂_ν V` of a function differentiable up to the boundary. -/
noncomputable def normalDerivWithin {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderivWithin ℝ V s x (ν x)

/-- Within-set second derivative of `f` on `s`. -/
noncomputable def secondFDerivWithin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  fderivWithin ℝ (fun y => fderivWithin ℝ f s y) s x

/-- Outward unit normal data on the boundary of `Ω`. For a domain with `C^{2,α}` boundary
the outward unit normal exists; the interior and exterior tangent balls below pin `vec x`
to be the outward unit normal at each boundary point `x`. -/
structure OutwardUnitNormal {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The outward unit normal vector field (used on `∂Ω`). -/
  vec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Unit length on the boundary. -/
  unit : ∀ x ∈ frontier Ω, ‖vec x‖ = 1
  /-- Exterior tangent ball: a ball tangent to `∂Ω` at `x` from the outside avoids `Ω`. -/
  exteriorBall : ∀ x ∈ frontier Ω, ∃ r > 0, Disjoint (ball (x + r • vec x) r) Ω
  /-- Interior tangent ball: a ball tangent to `∂Ω` at `x` from the inside lies in `Ω`. -/
  interiorBall : ∀ x ∈ frontier Ω, ∃ r > 0, ball (x - r • vec x) r ⊆ Ω

/-- `C^{2,α}` regularity on `s`: twice continuously differentiable with Hölder-`α`
second derivatives, all within `s`. -/
noncomputable def IsC2HolderOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (α : NNReal) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∃ C : NNReal, HolderOnWith C α (secondFDerivWithin f s) s

/-- `C^{2,α}` boundary regularity: near each boundary point, `Ω` is locally the strict
subgraph of a `C^{2,α}` function over the tangent hyperplane. -/
def HasC2HolderBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (α : NNReal) : Prop :=
  ∀ x0 ∈ frontier Ω, ∃ (w : EuclideanSpace ℝ (Fin n)) (_ : ‖w‖ = 1) (r : ℝ)
    (_ : 0 < r) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsC2HolderOn ψ (ball 0 r) α ∧
      (∀ y ∈ ball x0 r,
        (y ∈ Ω ↔ inner ℝ (y - x0) w < ψ (y - x0 - inner ℝ (y - x0) w • w))) ∧
      (∀ y ∈ ball x0 r,
        (y ∈ frontier Ω ↔ inner ℝ (y - x0) w = ψ (y - x0 - inner ℝ (y - x0) w • w)))

/-- The stationary chemotaxis–consumption system: `0 = ∇·(∇U - U∇V)` and `0 = ΔV - UV`
in `Ω`, with `∂_ν U - U∂_ν V = 0` and `∂_ν V = vbar` on `∂Ω`. Interior equations are
at interior points (where `closure Ω` is a neighbourhood); boundary normal derivatives
are within `closure Ω`. -/
noncomputable def SolvesStationarySystem {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vbar : ℝ) (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 = divergence (fun y => gradient U y - U y • gradient V y) x)
    ∧ (∀ x ∈ Ω, 0 = Laplacian.laplacian V x - U x * V x)
    ∧ (∀ x ∈ frontier Ω,
        normalDerivWithin U (closure Ω) ν x - U x * normalDerivWithin V (closure Ω) ν x = 0)
    ∧ (∀ x ∈ frontier Ω, normalDerivWithin V (closure Ω) ν x = vbar)

/-- The bacterial mass constraint `∫_Ω U = M`. -/
noncomputable def HasMassConstraint {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) : Prop :=
  ∫ x in Ω, U x ∂volume = M

/-- Both components strictly positive on `s`. -/
def IsPositiveOn {n : ℕ} (U V : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ s, 0 < U x ∧ 0 < V x

/-- A positive classical solution: `(U, V) ∈ (C^2(Ω̄))^2` solving the stationary system
with the mass constraint and both components positive on `Ω̄`. -/
noncomputable def IsPositiveClassicalSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vbar M : ℝ) (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (closure Ω) ∧ ContDiffOn ℝ 2 V (closure Ω) ∧
    SolvesStationarySystem Ω ν vbar U V ∧ HasMassConstraint Ω U M ∧
    IsPositiveOn U V (closure Ω)

/-- Nonconstant on `s`. -/
def IsNonconstantOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y

/-- The Boltzmann form `U = M e^V / ∫_Ω e^V` on the closure. -/
noncomputable def HasBoltzmannForm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (M : ℝ) (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ closure Ω, U x = M * Real.exp (V x) / ∫ y in Ω, Real.exp (V y)

/-- The nonlocal Neumann problem for `V`: `ΔV = (M / ∫_Ω e^V) V e^V` in `Ω` with
`∂_ν V = vbar` on `∂Ω` (normal derivative within `closure Ω`). -/
noncomputable def SolvesNonlocalProblem {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vbar M : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∈ Ω, Laplacian.laplacian V x =
    M / (∫ y in Ω, Real.exp (V y)) * V x * Real.exp (V x))
    ∧ (∀ x ∈ frontier Ω, normalDerivWithin V (closure Ω) ν x = vbar)

/-- Radially symmetric with increasing convex profiles: `U x = u ‖x‖` and `V x = v ‖x‖`
on the ball of radius `R`, with `u` and `v` increasing and convex on `[0, R)`. -/
def IsRadialIncreasingConvex {n : ℕ} (R : ℝ)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ u v : ℝ → ℝ, (∀ x ∈ ball 0 R, U x = u ‖x‖ ∧ V x = v ‖x‖) ∧
    MonotoneOn u (Ico 0 R) ∧ MonotoneOn v (Ico 0 R) ∧
    ConvexOn ℝ (Ico 0 R) u ∧ ConvexOn ℝ (Ico 0 R) v

/-- **Nonconstant steady states of chemotaxis–consumption with nutrient boundary inflow.**
Let `Ω ⊂ ℝⁿ` (`n ≥ 1`) be a bounded domain with `∂Ω ∈ C^{2,α}` (`α ∈ (0, 1)`) and let
`vbar > 0` be the constant nutrient inflow rate. Then there is `Lstar ≥ 0` such that for
every mass `M > Lstar` the stationary problem has a positive classical solution
`(U, V) ∈ (C^{2,α}(Ω̄))^2`, unique up to agreement on `Ω̄`, both components nonconstant.
It has the Boltzmann form `U = M e^V / ∫_Ω e^V`, where `V` solves the nonlocal Neumann
problem. If `Ω = B_R(0)` is a ball then `Lstar = 0`, so a positive steady state exists
for every mass `M > 0`; it is radially symmetric, and `U(r)` and `V(r)` are increasing
and convex in `r ∈ [0, R)`.

Source: F. Heihoff, P. Knosalla, "A chemotaxis-consumption model with boundary inflow
of a nutrient, steady states", arXiv:2607.08916, Theorem 1 (main result); Lemmas 4, 5,
8, 10 and 12 (local problem, monotonicity in the parameter, the mass function and its
radial limit). https://doi.org/10.48550/arXiv.2607.08916 -/
public theorem_wanted exists_unique_positive_steady_state {n : ℕ} (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩopen : IsOpen Ω) (hΩconn : IsConnected Ω) (hΩne : Ω.Nonempty)
    (hΩbdd : Bornology.IsBounded Ω)
    (α : NNReal) (hα0 : 0 < α) (hα1 : α < 1)
    (hΩC2α : HasC2HolderBoundary Ω α)
    (νdata : OutwardUnitNormal Ω)
    (vbar : ℝ) (hvbar : 0 < vbar) :
    ∃ Lstar : ℝ, 0 ≤ Lstar ∧
      (∀ M : ℝ, Lstar < M →
        ∃ UV : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
          IsPositiveClassicalSolution Ω νdata.vec vbar M UV.1 UV.2 ∧
            IsC2HolderOn UV.1 (closure Ω) α ∧ IsC2HolderOn UV.2 (closure Ω) α ∧
            HasBoltzmannForm Ω M UV.1 UV.2 ∧
            SolvesNonlocalProblem Ω νdata.vec vbar M UV.2 ∧
            IsNonconstantOn UV.1 (closure Ω) ∧ IsNonconstantOn UV.2 (closure Ω) ∧
            (∀ UV' : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
              IsPositiveClassicalSolution Ω νdata.vec vbar M UV'.1 UV'.2 ∧
                IsC2HolderOn UV'.1 (closure Ω) α ∧
                IsC2HolderOn UV'.2 (closure Ω) α →
              EqOn UV'.1 UV.1 (closure Ω) ∧ EqOn UV'.2 UV.2 (closure Ω))) ∧
      (∀ R : ℝ, 0 < R → Ω = ball 0 R → Lstar = 0 ∧ ∀ M : ℝ, 0 < M →
        ∃ U V : EuclideanSpace ℝ (Fin n) → ℝ,
          IsPositiveClassicalSolution Ω νdata.vec vbar M U V ∧
            IsC2HolderOn U (closure Ω) α ∧ IsC2HolderOn V (closure Ω) α ∧
            HasBoltzmannForm Ω M U V ∧
            SolvesNonlocalProblem Ω νdata.vec vbar M V ∧
            IsNonconstantOn U (closure Ω) ∧ IsNonconstantOn V (closure Ω) ∧
            IsRadialIncreasingConvex R U V)

end WantedExt.Biology.ChemotaxisConsumptionInflowWanted
