/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Scalar linear ordinary differential equations

For an open interval `I ⊆ ℝ`, an order `n ≥ 1` and coefficients `a : Fin (n + 1) → ℝ → ℝ`, this
file defines

* `IsScalarLinearODE I n a`: the data of a linear equation `∑ j, a j t * y⁽ʲ⁾ t = g t` of order
  `n` on `I`, whose leading coefficient `a n` is not identically zero on `I`;
* `IsScalarLinearODESolution I n a g y`: `y` is differentiable `n` times on `I` and satisfies
  `∑ j, a j t * y⁽ʲ⁾ t = g t` at every `t ∈ I`;
* `IsHomogeneousScalarLinearODESolution I n a y`: `y` solves the associated homogeneous equation,
  with the same coefficients and right-hand side `0`.

## Implementation notes

A linear equation is one that can be written as `∑ j, a j t * y⁽ʲ⁾ t = g t`, so it is given here
by its coefficients and right-hand side; the right-hand side may be any function and only enters
the solutions. Coefficients, right-hand side and unknown are functions on `ℝ`, and only their
values on `I` matter. An open interval is an open order-connected set, possibly unbounded; it is
nonempty, since the leading coefficient does not vanish identically on it.

The `j`-th derivative is `iteratedDeriv j y`, with `iteratedDeriv (m + 1) y = deriv
(iteratedDeriv m y)`. A solution has `iteratedDeriv m y` differentiable on `I` for every `m < n`,
and `I` is open, so on `I` each `iteratedDeriv j y` with `j ≤ n` is the genuine `j`-th derivative
of `y`; continuity of the `n`-th derivative is not asked.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*][lebl2026diffyqs]
  (not read; unverified)
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Scalar linear ordinary differential equation.** Let $I \subseteq \mathbb{R}$ be an open
interval, $n \ge 1$, and $a_0, \dots, a_n : I \to \mathbb{R}$ with $a_n$ not identically zero on
$I$. With a right-hand side $g : I \to \mathbb{R}$, these coefficients give the linear equation of
order $n$

$$
\sum_{j=0}^{n} a_j(t)\, y^{(j)}(t) = g(t)
$$

for a real unknown $y$ on $I$, where $y^{(0)} = y$ and $y^{(j)}$ is the $j$-th derivative. A
differential equation is linear when it can be written in this form, so the equation is given by
its coefficients and right-hand side, which depend only on $t$; any right-hand side may be taken.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§0.2.2, p. 10; §0.3, pp. 17–19) (not read; unverified)][lebl2026diffyqs]. -/
def IsScalarLinearODE (I : Set ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ 1 ≤ n ∧ ∃ t ∈ I, a (Fin.last n) t ≠ 0

/-- **Solution of a scalar linear ordinary differential equation.** Let $I \subseteq \mathbb{R}$
be an open interval, $n \ge 1$, and $a_0, \dots, a_n, g : I \to \mathbb{R}$ with $a_n$ not
identically zero on $I$. A solution of the linear equation of order $n$

$$
\sum_{j=0}^{n} a_j(t)\, y^{(j)}(t) = g(t)
$$

is a real function $y$ on $I$, differentiable $n$ times there, that satisfies the equation at
every $t \in I$; here $y^{(0)} = y$ and $y^{(j)}$ is the $j$-th derivative of $y$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§0.2.2, p. 10; §0.3, pp. 17–19) (not read; unverified)][lebl2026diffyqs]. -/
def IsScalarLinearODESolution (I : Set ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (g y : ℝ → ℝ) :
    Prop :=
  IsScalarLinearODE I n a ∧ (∀ m < n, DifferentiableOn ℝ (iteratedDeriv m y) I) ∧
    ∀ t ∈ I, ∑ j : Fin (n + 1), a j t * iteratedDeriv j y t = g t

/-- **Solution of the associated homogeneous equation.** Let $I \subseteq \mathbb{R}$ be an open
interval, $n \ge 1$, and $a_0, \dots, a_n : I \to \mathbb{R}$ with $a_n$ not identically zero on
$I$. The homogeneous equation associated with a linear equation of order $n$ with these
coefficients has the same coefficients and right-hand side zero. A solution of it is a real
function $y$ on $I$, differentiable $n$ times there, with

$$
\sum_{j=0}^{n} a_j(t)\, y^{(j)}(t) = 0 \qquad (t \in I).
$$

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§0.2.2, p. 10; §0.3, pp. 17–19) (not read; unverified)][lebl2026diffyqs]. -/
def IsHomogeneousScalarLinearODESolution (I : Set ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) : Prop :=
  IsScalarLinearODESolution I n a 0 y

end MathlibExt.Analysis.ODE
