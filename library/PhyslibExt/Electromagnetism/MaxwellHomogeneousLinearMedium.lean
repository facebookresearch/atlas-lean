/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Maxwell's equations in a homogeneous linear medium

The source-free Maxwell system for an electric field and a magnetic field intensity.

## i. Overview

The fields are continuously differentiable on the product of a spatial region and a time
interval. The two divergence equations and two curl equations use constant permittivity,
permeability and conductivity.

## ii. Key results

- `solvesMaxwell` specifies the domain, material parameters, regularity and field equations.

## iii. Table of contents

- A. Source-free fields

## iv. References

- ATLAS, *Maxwell's equations in a homogeneous linear medium*, rectangular waveguides.
-/

open Set

namespace WantedExt.Physics.MaxwellHomogeneousLinearMedium

/-! ## A. Source-free fields -/

/-- A pair of continuously differentiable fields `E, H : Ω × J → ℝ³` solves the
source-free Maxwell equations in a homogeneous isotropic linear medium of
permittivity `ε > 0`, permeability `μ > 0` and conductivity `σ ≥ 0` when
`∇ ⬝ E = 0`, `∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH` and `∇ ⨯ H = σ E + ε ∂ₜE` on
`Ω × J`, with `D = ε E`, `B = μ H` and conduction current `σ E` as constitutive
assumptions (no free charge or impressed current). Here `Ω` is open and `J` is an
open interval (`IsOpen J` and `J.OrdConnected`). -/
@[expose] public def solvesMaxwell
    (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < ε ∧ 0 < μ ∧ 0 ≤ σ ∧ IsOpen Ω ∧ IsOpen J ∧ J.OrdConnected ∧
  ContDiffOn ℝ 1 E (Ω ×ˢ J) ∧ ContDiffOn ℝ 1 H (Ω ×ˢ J) ∧
  ∀ x ∈ Ω, ∀ t ∈ J,
    Space.div (fun y => E (y, t)) x = 0 ∧
    Space.div (fun y => H (y, t)) x = 0 ∧
    Space.curl (fun y => E (y, t)) x = (-μ) • deriv (fun τ : ℝ => H (x, τ)) t ∧
    Space.curl (fun y => H (y, t)) x =
      σ • E (x, t) + ε • deriv (fun τ : ℝ => E (x, τ)) t

end WantedExt.Physics.MaxwellHomogeneousLinearMedium
