/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The mixed value and slope eigenproblem on `[0, π / 2]`

For a real parameter `μ`, this file defines

* `IsMixedEndpointEigenfunction μ y`: `y` is twice continuously differentiable on `[0, π / 2]`,
  satisfies `-y'' = μ y` on `(0, π / 2)`, vanishes at `0`, has left derivative `0` at `π / 2`,
  and is not identically zero on `[0, π / 2]`;
* `IsMixedEndpointEigenvalue μ`: such an eigenfunction exists.

## Implementation notes

The parameter is written `μ`, since `λ` is reserved in Lean. The function `y` is a function on
`ℝ`, and only its values on `[0, π / 2]` matter. At an interior point `[0, π / 2]` is a
neighbourhood, so `y` is twice continuously differentiable there and `deriv (deriv y)` is its
second derivative. The slope at `π / 2` is taken from the left as
`derivWithin y (Iio (π / 2)) (π / 2)`. Since `y` is differentiable within `[0, π / 2]` at `π / 2`,
and `[0, π / 2]` is a neighbourhood of `π / 2` within `Iio (π / 2)`, it is differentiable within
`Iio (π / 2)` there too: this value is the left derivative of `y` at `π / 2`, not the default value
`0` of `derivWithin` at a point of non-differentiability.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*][lebl2026diffyqs]
  (not read; unverified)
-/

@[expose] public section

open Real Set

namespace MathlibExt.Analysis.ODE

/-- **Eigenfunction of the mixed value and slope eigenproblem on the half-pi interval.** For a real
parameter $\mu$, a real function $y$, twice continuously differentiable on $[0, \pi/2]$, is an
eigenfunction at $\mu$ when it is not identically zero on $[0, \pi/2]$ and

$$
-y''(x) = \mu\, y(x) \quad (0 < x < \pi/2), \qquad y(0) = 0, \qquad y'(\pi/2) = 0,
$$

where the derivative at the right endpoint is taken from the left.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.1.1, (5.2), p. 274; §5.1.4, Example 5.1.4, p. 279) (not read; unverified)][lebl2026diffyqs]. -/
def IsMixedEndpointEigenfunction (μ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Icc 0 (π / 2)) ∧
    (∀ x ∈ Ioo 0 (π / 2), -deriv (deriv y) x = μ * y x) ∧
    y 0 = 0 ∧ derivWithin y (Iio (π / 2)) (π / 2) = 0 ∧
    ∃ x ∈ Icc 0 (π / 2), y x ≠ 0

/-- **Eigenvalue of the mixed value and slope eigenproblem on the half-pi interval.** A real
parameter $\mu$ is an eigenvalue when the problem

$$
-y''(x) = \mu\, y(x) \quad (0 < x < \pi/2), \qquad y(0) = 0, \qquad y'(\pi/2) = 0,
$$

with the derivative at $\pi/2$ taken from the left, has a solution $y$, twice continuously
differentiable on $[0, \pi/2]$, other than the identically zero function.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.1.1, (5.2), p. 274; §5.1.4, Example 5.1.4, p. 279) (not read; unverified)][lebl2026diffyqs]. -/
def IsMixedEndpointEigenvalue (μ : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, IsMixedEndpointEigenfunction μ y

end MathlibExt.Analysis.ODE
