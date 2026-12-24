/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Bessel's differential equation

For a real order `p`, Bessel's equation for a function `y` of the positive real variable `x` is
`x ^ 2 * y'' x + x * y' x + (x ^ 2 - p ^ 2) * y x = 0`.

## Main definitions

* `MathlibExt.Analysis.SpecialFunctions.SolvesBesselEquation`: a function solves Bessel's
  equation of order `p` on the positive real axis.

## Implementation notes

The function `y` is a real function on `ℝ`; only its values at positive arguments enter. Its first
and second derivatives are `deriv y` and `deriv (deriv y)`, and the definition asks that `y` and
`deriv y` be differentiable at every positive real number, so that both derivatives exist there.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§7.3.3, p. 347;
  §7.3.1, pp. 342–343) (not read; unverified)][leblDiffyQsV611]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.SpecialFunctions

/-- **Bessel's differential equation.** For a real order $p$, Bessel's equation for a real-valued
function $y$ of the positive real variable $x$ is

$$x^2 y''(x) + x y'(x) + (x^2 - p^2) y(x) = 0,$$

the derivatives being with respect to $x$. Here $y$ solves it when $y$ and its derivative $y'$
are differentiable at every $x > 0$, so that $y'(x)$ and $y''(x)$ exist, and the equation holds
for every $x > 0$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§7.3.3, p. 347;
§7.3.1, pp. 342–343) (not read; unverified)][leblDiffyQsV611]. -/
def SolvesBesselEquation (p : ℝ) (y : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ y (Ioi 0) ∧ DifferentiableOn ℝ (deriv y) (Ioi 0) ∧
    ∀ x > 0, x ^ 2 * deriv (deriv y) x + x * deriv y x + (x ^ 2 - p ^ 2) * y x = 0

end MathlibExt.Analysis.SpecialFunctions
