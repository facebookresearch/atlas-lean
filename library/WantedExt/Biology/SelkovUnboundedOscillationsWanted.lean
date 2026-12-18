/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Unbounded oscillations of the basic Selkov system -/

@[expose] public section

namespace WantedExt.Biology.SelkovUnboundedOscillationsWanted

open Filter Set
open scoped Topology
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- Strictly positive substrate and product concentrations. -/
def Positive (p : Plane) : Prop :=
  0 < p 0 ∧ 0 < p 1

/-- The basic Selkov vector field `(x, y) ↦ (1 - x y^γ, α y (x y^(γ-1) - 1))`, with parameter `α`
and real cooperativity exponent `γ` (real powers, meant for `y > 0`). -/
noncomputable def selkovField (α γ : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![1 - p 0 * Real.rpow (p 1) γ,
    α * p 1 * (p 0 * Real.rpow (p 1) (γ - 1) - 1)]

/-- A solution defined and positive for all forward times; negative times are unrestricted. -/
def IsForwardSolution (α γ : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurveOn z (fun _ p => selkovField α γ p) (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), Positive (z t)

/-- A nonconstant positive periodic solution with a strictly positive period. -/
def IsPeriodicSolution (α γ : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurve z (fun _ p => selkovField α γ p) ∧
    (∀ t, Positive (z t)) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧
    ∃ s t : ℝ, z s ≠ z t

/-- Lyapunov stability and local attraction to the orbit as a set, allowing phase shifts. -/
def IsOrbitallyAsymptoticallyStable (α γ : ℝ) (K : Set Plane) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℝ → Plane, IsForwardSolution α γ z →
      Metric.infDist (z 0) K < δ →
      ∀ t ∈ Ici (0 : ℝ), Metric.infDist (z t) K < ε) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → Plane, IsForwardSolution α γ z →
    Metric.infDist (z 0) K < δ →
    Tendsto (fun t => Metric.infDist (z t) K) atTop (nhds 0)

/-- For a positive curve, these arbitrarily late threshold crossings express coordinate
liminf zero and limsup positive infinity, separately for both coordinates. -/
def Oscillates (z : ℝ → Plane) : Prop :=
  (∀ (i : Fin 2) (ε : ℝ), 0 < ε → ∀ T : ℝ, ∃ t : ℝ,
    0 ≤ t ∧ T ≤ t ∧ z t i < ε) ∧
  ∀ (i : Fin 2) (R T : ℝ), ∃ t : ℝ, 0 ≤ t ∧ T ≤ t ∧ R < z t i

/-- Eventually the substrate increases and the product decreases, with limits infinity
and zero respectively. Monotonicity is required on one common forward tail. -/
def EscapesMonotonically (z : ℝ → Plane) : Prop :=
  (∃ T : ℝ, 0 ≤ T ∧
    MonotoneOn (fun t => z t 0) (Ici T) ∧ AntitoneOn (fun t => z t 1) (Ici T)) ∧
  Tendsto (fun t => z t 0) atTop atTop ∧
  Tendsto (fun t => z t 1) atTop (nhds 0)

/-- The one-sided limit of periodic-orbit diameters is infinity as `α` approaches `α₁`
from below, within the periodic regime. Quantification over all representatives makes
this independent of a choice of phase or parametrization. -/
def PeriodicDiameterDiverges (γ α₁ : ℝ) : Prop :=
  ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ,
    1 / (γ - 1) < α → α < α₁ → α₁ - δ < α →
    ∀ z : ℝ → Plane, IsPeriodicSolution α γ z → R < Metric.diam (range z)

/-- For every real cooperativity `γ > 1`, positive initial data for the basic Selkov
system admit positive global forward solutions. There is a unique `α₁ > α₀ = 1 / (γ - 1)`
with unbounded coordinate oscillations at `α₁`, a unique orbitally asymptotically stable
nonconstant periodic orbit for `α₀ < α < α₁`, and unbounded eventual monotone escape to
`x = +∞`, `y = 0` for every positive solution other than `(1, 1)` when `α > α₁`.
The periodic-orbit diameter tends to infinity as `α` approaches `α₁` from below.

Uniqueness of periodic solutions means equality of their images. Oscillations use
arbitrarily late threshold crossings rather than real-valued infinite limits.
The global forward-existence clause records the page's solution-domain background.
The imported Poincaré–Bendixson theorem is a prerequisite; no global smoothness of the
real-power vector field outside the positive quadrant is assumed here.

Sources: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis",
Journal of Mathematical Biology (2021), Eqs. (9)–(10), Proposition 1 and Theorem 2,
https://doi.org/10.1007/s00285-021-01560-y;
E. E. Selkov, "Self-oscillations in glycolysis. I. A simple kinetic model",
European Journal of Biochemistry (1968), https://doi.org/10.1111/j.1432-1033.1968.tb00175.x. -/
theorem_wanted selkov_unbounded_oscillations (γ : ℝ) (hγ : 1 < γ) :
    (∀ α : ℝ, 0 < α → ∀ p : Plane, Positive p →
      ∃ z : ℝ → Plane, z 0 = p ∧ IsForwardSolution α γ z) ∧
    ∃! α₁ : ℝ, 1 / (γ - 1) < α₁ ∧
      (∃ z : ℝ → Plane, IsForwardSolution α₁ γ z ∧ Oscillates z) ∧
      (∀ α : ℝ, 1 / (γ - 1) < α → α < α₁ →
        ∃ z : ℝ → Plane, IsPeriodicSolution α γ z ∧
          IsOrbitallyAsymptoticallyStable α γ (range z) ∧
          ∀ w : ℝ → Plane, IsPeriodicSolution α γ w → range w = range z) ∧
      (∀ α : ℝ, α₁ < α → ∀ z : ℝ → Plane, IsForwardSolution α γ z →
        z 0 ≠ WithLp.toLp 2 ![(1 : ℝ), 1] →
        ¬ Bornology.IsBounded (z '' Ici (0 : ℝ)) ∧ EscapesMonotonically z) ∧
      PeriodicDiameterDiverges γ α₁

end WantedExt.Biology.SelkovUnboundedOscillationsWanted
