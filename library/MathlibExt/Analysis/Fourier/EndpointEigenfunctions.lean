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
# Eigenfunctions with Neumann or periodic endpoint conditions

For `a < b` and a real parameter `μ`, this file defines, for the equation `y'' + μ y = 0` on
`(a, b)` with `y` twice continuously differentiable on `[a, b]`:

* `neumannEigenspace a b μ`: the solutions with `y'(a) = y'(b) = 0`;
* `periodicEigenspace a b μ`: the solutions with `y a = y b` and `y'(a) = y'(b)`;
* `IsNeumannEigenfunction a b μ y`, `IsPeriodicEigenfunction a b μ y`: a solution that is not
  identically zero on `[a, b]`;
* `IsNeumannEigenvalue a b μ`, `IsPeriodicEigenvalue a b μ`: such an eigenfunction exists.

## Implementation notes

The parameter is written `μ`, since `λ` is reserved in Lean. The standing data `a < b` is part of
each eigenspace. A function `y` is a function on `ℝ`, and only its values on `[a, b]` matter. At an
interior point `[a, b]` is a neighbourhood, so `deriv (deriv y)` is the second derivative there.
The derivatives at the ends are taken from inside with Mathlib's derivative within a set,
`derivWithin y (Ioi a) a` and `derivWithin y (Iio b) b` (see `HasDerivWithinAt`). Since `y` is
differentiable within `[a, b]` at both ends, and `[a, b]` is a neighbourhood of `a` within `Ioi a`
and of `b` within `Iio b` when `a < b`, these are genuine one-sided derivatives, not the default
value `0` of `derivWithin` at a point of non-differentiability.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*][lebl2026diffyqs]
  (not read; unverified)
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.Fourier

/-- **Neumann eigenspace on an interval.** Fix $a < b$ and a real parameter $\mu$. The Neumann
eigenspace at $\mu$ consists of all real functions $y$ of class $C^2$ on $[a, b]$ satisfying
$y'' + \mu y = 0$ in the interior and

$$
y'(a) = y'(b) = 0,
$$

with the derivatives at the ends taken from inside the interval; it contains the zero function.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def neumannEigenspace (a b μ : ℝ) : Set (ℝ → ℝ) :=
  {y | a < b ∧ ContDiffOn ℝ 2 y (Icc a b) ∧
    (∀ x ∈ Ioo a b, deriv (deriv y) x + μ * y x = 0) ∧
    derivWithin y (Ioi a) a = 0 ∧ derivWithin y (Iio b) b = 0}

/-- **Neumann eigenfunction on an interval.** Fix $a < b$ and a real parameter $\mu$. A Neumann
eigenfunction at $\mu$ is a real function $y$ of class $C^2$ on $[a, b]$, not identically zero on
$[a, b]$, with $y'' + \mu y = 0$ in the interior and $y'(a) = y'(b) = 0$, the derivatives at the
ends taken from inside the interval.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def IsNeumannEigenfunction (a b μ : ℝ) (y : ℝ → ℝ) : Prop :=
  y ∈ neumannEigenspace a b μ ∧ ∃ x ∈ Icc a b, y x ≠ 0

/-- **Neumann eigenvalue on an interval.** Fix $a < b$. A real parameter $\mu$ is a Neumann
eigenvalue when the problem $y'' + \mu y = 0$ in the interior, $y'(a) = y'(b) = 0$ (derivatives
taken from inside), for $y$ of class $C^2$ on $[a, b]$, has a solution that is not identically
zero.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def IsNeumannEigenvalue (a b μ : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, IsNeumannEigenfunction a b μ y

/-- **Periodic eigenspace on an interval.** Fix $a < b$ and a real parameter $\mu$. The periodic
eigenspace at $\mu$ consists of all real functions $y$ of class $C^2$ on $[a, b]$ satisfying
$y'' + \mu y = 0$ in the interior and

$$
y(a) = y(b), \qquad y'(a) = y'(b),
$$

with the derivatives at the ends taken from inside the interval; it contains the zero function.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def periodicEigenspace (a b μ : ℝ) : Set (ℝ → ℝ) :=
  {y | a < b ∧ ContDiffOn ℝ 2 y (Icc a b) ∧
    (∀ x ∈ Ioo a b, deriv (deriv y) x + μ * y x = 0) ∧
    y a = y b ∧ derivWithin y (Ioi a) a = derivWithin y (Iio b) b}

/-- **Periodic eigenfunction on an interval.** Fix $a < b$ and a real parameter $\mu$. A periodic
eigenfunction at $\mu$ is a real function $y$ of class $C^2$ on $[a, b]$, not identically zero on
$[a, b]$, with $y'' + \mu y = 0$ in the interior, $y(a) = y(b)$ and $y'(a) = y'(b)$, the
derivatives at the ends taken from inside the interval.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def IsPeriodicEigenfunction (a b μ : ℝ) (y : ℝ → ℝ) : Prop :=
  y ∈ periodicEigenspace a b μ ∧ ∃ x ∈ Icc a b, y x ≠ 0

/-- **Periodic eigenvalue on an interval.** Fix $a < b$. A real parameter $\mu$ is a periodic
eigenvalue when the problem $y'' + \mu y = 0$ in the interior, $y(a) = y(b)$, $y'(a) = y'(b)$
(derivatives taken from inside), for $y$ of class $C^2$ on $[a, b]$, has a solution that is not
identically zero.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.1.2, (4.2)–(4.3), p. 190) (not read; unverified)][lebl2026diffyqs]. -/
def IsPeriodicEigenvalue (a b μ : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, IsPeriodicEigenfunction a b μ y

end MathlibExt.Analysis.Fourier
