/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Coordinate difference quotients on an open set

For a function $u : \mathbb{R}^n \to \mathbb{R}$, a real step $h$ and a point $x \in \mathbb{R}^n$,
the coordinate difference quotients of $u$ at $x$ are $D^h_j u(x) = (u(x + h e_j) - u(x))/h$ for
$0 \le j < n$, and $D^h u(x)$ is the vector of them. This module defines $D^h u$.

## Main definitions

* `coordDiffQuotient`: the vector $D^h u(x) = (D^h_0 u(x), \dots, D^h_{n-1} u(x))$.

## Implementation notes

The source states the quotients for $u$ locally integrable on an open set $\Omega$, at points of an
open set whose closure is compact and contained in $\Omega$, and for steps $h$ with $0 < |h|$ below
the distance from that set to the boundary of $\Omega$; on all of $\mathbb{R}^n$, for every
$h \ne 0$. The formula needs none of these conditions, so the definition takes every function,
every step and every point, with division by $0$ read as $0$.

## References

* [J. Kinnunen, *Sobolev Spaces* (§2.5, Definition 2.31 and the remark after it,
  p. 51)][kinnunen2026sobolev]
-/

@[expose] public section

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

namespace MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

/-- **Coordinate difference quotients on an open set.** Let $n$ be a natural number, let
$\mathbb{R}^n$ carry the Euclidean norm, let $u : \mathbb{R}^n \to \mathbb{R}$ be a function and
let $h$ be a real number. At a point $x \in \mathbb{R}^n$, the coordinate difference quotients of
$u$ with step $h$ are

$$
D^h_j u(x) = \frac{u(x + h e_j) - u(x)}{h}, \qquad j = 0, \dots, n - 1,
$$

where the coordinates of $\mathbb{R}^n$ are indexed from $0$ to $n - 1$, $e_j$ is the coordinate
unit vector with $1$ in coordinate $j$ and $0$ elsewhere, and
$D^h u(x) = (D^h_0 u(x), \dots, D^h_{n-1} u(x)) \in \mathbb{R}^n$. Every coordinate uses the same
scalar step $h$. Division by $0$ is read as $0$, so $D^0 u(x) = 0$.

Source: introduced here, for the difference quotients of
[J. Kinnunen, *Sobolev Spaces* (§2.5, Definition 2.31 and the remark after it,
p. 51)][kinnunen2026sobolev], which are stated there for $u$ locally integrable on an open set
$\Omega$, at points of an open set whose closure is compact and contained in $\Omega$, and for
steps $h$ with $0 < |h|$ below the distance from that set to the boundary of $\Omega$; on all of
$\mathbb{R}^n$, for every $h \ne 0$. -/
noncomputable def coordDiffQuotient (n : ℕ) (u : Rn n → ℝ) (h : ℝ) (x : Rn n) : Rn n :=
  WithLp.toLp 2 fun j => (u (x + h • EuclideanSpace.single j (1 : ℝ)) - u x) / h

-- Coordinate `j : Fin n` of `coordDiffQuotient` is the quotient `(u (x + h e_j) - u x) / h`.
theorem coordDiffQuotient_apply (n : ℕ) (u : Rn n → ℝ) (h : ℝ) (x : Rn n) (j : Fin n) :
    coordDiffQuotient n u h x j = (u (x + h • EuclideanSpace.single j (1 : ℝ)) - u x) / h :=
  rfl

end MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
