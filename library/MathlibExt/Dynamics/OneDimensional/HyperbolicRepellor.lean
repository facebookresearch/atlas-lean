/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Hyperbolic repellors of interval maps

A fixed point of a continuously differentiable self-map of a real interval is a hyperbolic
repellor when the derivative of the map there has absolute value greater than one. This file
defines the notion for any real function and any set of real numbers.

## Main definitions

* `IsHyperbolicRepellor I f p`: `p` is a point of `I` fixed by `f`, and the derivative of `f`
  within `I` at `p` has absolute value greater than one.

## Implementation notes

The map is a function on `ℝ`, and its derivative at `p` is taken within `I`, with
`derivWithin`, so that it depends only on the values of the map on `I`. At an included endpoint
of a nondegenerate interval it is the one-sided derivative of the restriction to `I`; at an
isolated point the selected derivative is zero. A derivative at `p` on the whole line would
depend on values off `I` and need not exist at an endpoint. The definition uses
no assumption that the formula does not need: it does not require `I` to be an interval, `f` to
map `I` into itself or `f` to be continuously differentiable on `I`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§11.7, p. 313)][teschl2012ode]: the definition.
-/

@[expose] public section

namespace MathlibExt.Dynamics.OneDimensional.HyperbolicRepellor

/-- **Hyperbolic repellor of an interval map.** Let $I$ be a set of real numbers and $f$ a real
function. A point $p$ is a hyperbolic repellor of $f$ on $I$ if $p \in I$, $f(p) = p$ and
$|f'(p)| > 1$, where $f'(p)$ is the derivative of $f$ at $p$ within $I$. At an included endpoint
of a nondegenerate interval $I$ this is the one-sided derivative. The selected derivative is $0$
at isolated points of $I$ and where $f$ has no derivative within $I$ at $p$.

Source: introduced here, for the hyperbolic repellors of [G. Teschl, *Ordinary Differential
Equations and Dynamical Systems* (§11.7, p. 313)][teschl2012ode], which are defined there for
continuously differentiable maps of a real interval into itself. -/
def IsHyperbolicRepellor (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : Prop :=
  p ∈ I ∧ f p = p ∧ 1 < |derivWithin f I p|

end MathlibExt.Dynamics.OneDimensional.HyperbolicRepellor
