/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.KineticAdhesion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The adhesion averaging operator

The operator averages a vector field, extended by zero outside its domain, along the segments
from a point to the points of the sensing ball. It uses the prefactor `(r |Bᵣ|)⁻¹`, the open
ball and the zero direction at the origin of `adhesionVelocity`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace KineticAdhesion

variable {d : ℕ}

/-- The averaging operator `𝒯ᵣ` on vector fields over `Ω`, with sensing radius `r` and radial
profile `F`: the field `w` is extended by zero outside `Ω`, and
`𝒯ᵣw(x) = (r |Bᵣ|)⁻¹ ∫₀¹ ∫_{Bᵣ} F(|ξ|) ξ/|ξ| (ξ · w(x+sξ)) dξ ds`, where `Bᵣ` is the open
Euclidean ball of radius `r` about `0`. The direction at the origin is taken as zero. The formula
is evaluated at every `x`, and only the values of `w` on `Ω` enter it. The model uses `r > 0`;
the totalized expression returns zero for `r ≤ 0`.

Sources: M. Eckardt, K. J. Painter, C. Surulescu and A. Zhigun, Nonlocal and local models for
taxis in cell migration: a rigorous limit procedure, J. Math. Biol. 81 (2020), Section 3,
https://doi.org/10.1007/s00285-020-01536-4. -/
noncomputable def averagingOperator (Ω : Set (E d)) (r : ℝ) (F : ℝ → ℝ) (w : E d → E d)
    (x : E d) : E d :=
  (r * volume.real (ball (0 : E d) r))⁻¹ •
    ∫ s in (0 : ℝ)..1, ∫ ξ in ball (0 : E d) r,
      (⟪ξ, Ω.indicator w (x + s • ξ)⟫ * F ‖ξ‖) • (‖ξ‖⁻¹ • ξ)

end KineticAdhesion
