/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.PolygonalWorkspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Rotate
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Monotone polygonal chains, monotone polygons and interior cusps

Use the existing filled-polygon model. A nonzero direction vector gives a scalar coordinate of
projection onto a line parallel to it. Changing the line's origin or multiplying the coordinate
by a positive constant does not change the order. A boundary split is literal: the two cyclic
arcs exhaust the original boundary, and can both be walked from the low endpoint to the high
endpoint without going backwards in that coordinate. Equal projections are allowed.

At a nonstraight corner, the sum of the two incident displacement vectors points into the smaller
sector between the incident rays. A reflex corner of the filled polygon has that sector on the
exterior side. This local test does not depend on which way the boundary was listed.

## References

* J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987,
  Chapter 1, §1.3.2, “Monotone Polygons”, pp. 14–15.
  <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/Art_Gallery_Chapter_1.pdf>
* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 5, “Monotone Polygons”, pp. 31–32.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.MonotonePolygons

open Cslib.Planning.MotionPlanning (plane)
open Cslib.Planning.MotionPlanning.PolygonalWorkspace (Poly)

/-- A scalar coordinate along the direction `d`, without normalizing `d`. -/
noncomputable def project (d v : plane) : ℝ := inner ℝ v d

/-- The positive direction of the `y`-axis. -/
noncomputable def vertical : plane := EuclideanSpace.single 1 1

/-- Projection in the positive vertical direction is the height coordinate. -/
theorem project_vertical (v : plane) : project vertical v = v 1 := by
  simp [project, vertical, EuclideanSpace.inner_single_right]

/-- The projected vertices are weakly increasing when read in list order. -/
def IncreasingAlong (d : plane) (vertices : List plane) : Prop :=
  vertices.Pairwise fun v w ↦ project d v ≤ project d w

/-- A polygonal chain is monotone along a nonzero direction if its projections are weakly
increasing or weakly decreasing in the given order. Consecutive vertices may project equally. -/
def IsMonotoneChain (d : plane) (vertices : List plane) : Prop :=
  d ≠ 0 ∧ (IncreasingAlong d vertices ∨ IncreasingAlong d vertices.reverse)

/-- For a nonzero direction `d`, the cyclic list can be cut at distinct vertices `a` and `b`
so that both arcs, walked from `a` to `b`, have weakly increasing projection. Reversing the
second arc accounts for walking it against the original cyclic order. -/
def IsMonotoneBoundary (d : plane) (vertices : List plane) : Prop :=
  d ≠ 0 ∧ ∃ (offset : ℕ) (a b : plane) (front back : List plane),
    a ≠ b ∧ vertices.rotate offset = a :: (front ++ (b :: back)) ∧
      IncreasingAlong d (a :: (front ++ [b])) ∧
      IncreasingAlong d (a :: (back.reverse ++ [b]))

/-- A simple polygon is monotone along a nonzero direction `d` if its entire cyclic boundary
splits into two chains monotone in the projected coordinate. -/
def IsMonotone (P : Poly) (d : plane) : Prop := IsMonotoneBoundary d P.vertices

/-- A simple polygon is `y`-monotone when its boundary admits a split monotone in height. -/
def IsYMonotone (P : Poly) : Prop := IsMonotone P vertical

/-- The smaller sector of the noncollinear corner at `v` is on the exterior side of `region`:
points sufficiently near `v` on its interior ray toward `(a - v) + (b - v)` lie outside the
filled region. For a corner of a simple polygon this is the reflex case, where the interior
angle is greater than π. Collinear corners do not qualify. -/
def ReflexCorner (region : Set plane) (a v b : plane) : Prop :=
  ¬ Collinear ℝ ({a, v, b} : Set plane) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, v + t • ((a - v) + (b - v)) ∉ region

/-- The middle height is weakly above both neighboring heights or weakly below both. -/
def HeightExtremum (a v b : ℝ) : Prop := (a ≤ v ∧ b ≤ v) ∨ (v ≤ a ∧ v ≤ b)

/-- A reflex vertex whose two cyclic neighbors are both no higher or both no lower. A neighbor
at exactly the same height may count on either side. -/
def IsInteriorCusp (P : Poly) (i : Fin P.vertices.length) : Prop :=
  let next := finRotate P.vertices.length
  let a := P.vertices.get (next.symm i)
  let v := P.vertices.get i
  let b := P.vertices.get (next i)
  ReflexCorner P.region a v b ∧ HeightExtremum (a 1) (v 1) (b 1)

end Cslib.Algorithms.Lean.Geometry.MonotonePolygons
