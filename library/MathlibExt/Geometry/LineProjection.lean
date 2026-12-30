/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal line projection of a path

For a vector $u \in \mathbb{R}^d$ and a continuous path $c : [a, b] \to \mathbb{R}^d$, the path
$P_u c : [a, b] \to \mathbb{R}^d$ is given by $(P_u c)(t) = (u \cdot c(t))\, u$. When $u$ is a
unit vector, $(P_u c)(t)$ is the orthogonal projection of $c(t)$ to the line through the origin
in direction $u$ (`MathlibExt.Geometry.LineProjection.lineProjection_apply_eq_starProjection`).

## Main definitions

* `MathlibExt.Geometry.LineProjection.lineProjection`: the path $t \mapsto (u \cdot c(t))\, u$ for
  every vector $u$; for a unit vector $u$ it is the orthogonal projection of $c$ onto the line
  through the origin in direction $u$
  (`MathlibExt.Geometry.LineProjection.lineProjection_apply_eq_starProjection`).

## Implementation notes

Paths are continuous maps `C(Set.Icc a b, EuclideanSpace ℝ (Fin d))`. The definition is stated for
every dimension `d`, all real `a` and `b` and every vector `u`; the page takes $d \in \{2, 3\}$,
$a \le b$ and $u$ a unit vector.

## References

* [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and surfaces*
  (§2F, the projection notation and Theorem 2.17, p. 22; the projection notation before Advanced
  Exercise 2.19, p. 23)][petrunin2025curves].
-/

public section

open scoped InnerProductSpace

namespace MathlibExt.Geometry.LineProjection

variable {d : ℕ} {a b : ℝ}

/-- **Orthogonal line projection of a path.** For a vector $u \in \mathbb{R}^d$ and a continuous
path $c : [a, b] \to \mathbb{R}^d$, the continuous path $P_u c : [a, b] \to \mathbb{R}^d$ with
$(P_u c)(t) = (u \cdot c(t))\, u$ for every $t \in [a, b]$, where $\cdot$ is the Euclidean inner
product. The page takes $d \in \{2, 3\}$, $a \le b$ and $u$ a unit vector, and then $P_u c$ is the
orthogonal projection of $c$ onto the line through the origin in direction $u$
(`lineProjection_apply_eq_starProjection`).

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and surfaces*
(§2F, the projection notation and Theorem 2.17, p. 22, for plane curves; the projection notation
before Advanced Exercise 2.19, p. 23, for space curves)][petrunin2025curves]; the paths on
$[a, b]$ and the formula for every $t$ are as on the ATLAS roadmap page *Orthogonal line
projection of a path*. -/
noncomputable def lineProjection (u : EuclideanSpace ℝ (Fin d))
    (c : C(Set.Icc a b, EuclideanSpace ℝ (Fin d))) : C(Set.Icc a b, EuclideanSpace ℝ (Fin d)) where
  toFun t := ⟪u, c t⟫_ℝ • u
  continuous_toFun := by fun_prop

/-- For any `u`, `lineProjection u c t` equals `⟪u, c t⟫ • u`. -/
theorem lineProjection_apply (u : EuclideanSpace ℝ (Fin d))
    (c : C(Set.Icc a b, EuclideanSpace ℝ (Fin d))) (t : Set.Icc a b) :
    lineProjection u c t = ⟪u, c t⟫_ℝ • u := by
  rw [lineProjection]
  rfl

/-- For a unit vector `u`, `lineProjection u c` sends `t` to the orthogonal projection of `c t`
onto the line spanned by `u`. This is a corollary of Mathlib's
`Submodule.starProjection_unit_singleton`, applied to `c t`. -/
theorem lineProjection_apply_eq_starProjection {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : C(Set.Icc a b, EuclideanSpace ℝ (Fin d))) (t : Set.Icc a b) :
    lineProjection u c t = (ℝ ∙ u).starProjection (c t) := by
  rw [lineProjection_apply, Submodule.starProjection_unit_singleton ℝ hu]

end MathlibExt.Geometry.LineProjection
