/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Oscillation at the infinite endpoint

The equation $-u'' + qu = 0$ on the half-line $(0, \infty)$ is oscillatory at $+\infty$ when
some nonzero real $C^2$ solution has zeros beyond every bound.

## Main definitions

* `MathlibExt.Analysis.ODE.IsOscillatoryAtTop`: the equation $-u'' + qu = 0$ is oscillatory at
  $+\infty$.

## Implementation notes

The potential `q` and the solutions are functions on `ℝ`, of which only the values on
`Set.Ioi 0` are used. A solution is `C²` on the open set `Set.Ioi 0`, where `deriv (deriv u)` is
its second derivative.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§5.5, p. 173 (not read;
  unverified), and p. 174 (not read; unverified); §5.3, p. 153 (not read;
  unverified))][teschl2012ode]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Oscillation at the infinite endpoint.** Let $q : (0, \infty) \to \mathbb{R}$ be continuous.
The equation $-u'' + qu = 0$ is *oscillatory at* $+\infty$ if there exists a real $C^2$ solution
$u$ on $(0, \infty)$, not identically zero there, such that for every $R > 0$ some $x > R$
satisfies $u(x) = 0$. Otherwise, that is when the equation is not oscillatory at $+\infty$, it is
*nonoscillatory at* $+\infty$. The definition takes any function $q : \mathbb{R} \to \mathbb{R}$, of
which only the values on $(0, \infty)$ matter: it does not use that $q$ is continuous.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§5.5, p. 173, the
paragraph following Theorem 5.25 (not read; unverified), and p. 174, (5.109)–(5.110) (not read;
unverified); §5.3, p. 153, (5.43)–(5.45) (not read; unverified))][teschl2012ode]. -/
def IsOscillatoryAtTop (q : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ioi 0) ∧
    (∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + q x * u x = 0) ∧
    (∃ x ∈ Ioi (0 : ℝ), u x ≠ 0) ∧
    ∀ R > (0 : ℝ), ∃ x > R, u x = 0

end MathlibExt.Analysis.ODE
