/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
public import MathlibExt.NumberTheory.GaussWantzel

/-!
# Coordinates of constructible points
-/

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

open MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel (IsConstructible)

/-- **Coordinates of constructible points.** Petrunin states that for real numbers $x$ and $y$,
the point $(x,y)$ is constructible from $(0,0)$ and $(1,0)$ by straightedge and compass if and
only if both coordinates lie in the smallest subfield of $\mathbb{R}$ containing $\mathbb{Q}$
and closed under square roots of nonnegative elements (Chapter 19 §C, Theorem 19.8)
(not read; unverified).

In this formulation, a construction uses finitely many exact moves, with no freely chosen
points, limits or approximations. The coordinate condition uses the existing field of
constructible real numbers rather than defining a second field in terms of points.

Source: [A. Petrunin, *Euclidean plane and its relatives: a minimalist introduction*
(Chapter 19 §C, Theorem 19.8)][petrunin2025euclidean] (not read; unverified).

Source: [A. Akopyan and R. Fedorov, *Two circles and only a straightedge*
(§2 and Remark 5(iv))][akopyan2017circles] (not read; unverified). -/
public theorem_wanted mem_constructiblePoints_unit_iff (x y : ℝ) :
    !₂[x, y] ∈ constructiblePoints {!₂[0, 0], !₂[1, 0]} (by simp) ↔
      IsConstructible x ∧ IsConstructible y

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
