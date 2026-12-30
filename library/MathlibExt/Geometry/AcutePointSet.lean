/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Acute point sets

A set of points in the Euclidean space `ℝ^d` is acute when every angle that three of its distinct
points determine is less than a right angle.

## Main definitions

- `EuclideanGeometry.IsAcuteSet`: a set `S` in `EuclideanSpace ℝ (Fin d)` is acute.

## Conventions

- `∠ x y z` is `EuclideanGeometry.angle x y z`, the unoriented angle at `y` between `x - y` and
  `z - y`, with values in `[0, π]`.
-/

public section

namespace EuclideanGeometry

/-- **Acute point set.** A set $S$ in Euclidean space $\mathbb{R}^d$ is *acute* if every ordered
triple of distinct points $x, y, z$ in $S$ satisfies $\angle xyz < \pi/2$. Here $\angle xyz$ is the
angle at $y$ between $x - y$ and $z - y$; the condition tests all three vertices of each triangle.
A set with fewer than three points is acute, since it contains no such triple; for $d = 0$ this is
every set.

Source: as defined on the repository page `acute-point-sets.md` in the folder
`graph/roadmap/Geometry/discrete-geometry/part-04/obtuse-angles-among-points-in-high-dimension/`,
which credits [B. Gerencsér and V. Harangi, *Acute sets of exponentially optimal size* (§1,
p. 1)][gerencserHarangi2019acute] (not read; unverified). -/
@[expose] def IsAcuteSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → ∠ x y z < Real.pi / 2

end EuclideanGeometry
