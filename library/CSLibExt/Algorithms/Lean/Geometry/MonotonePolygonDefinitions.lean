/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Monotone polygons on vertex sequences

A polygon is a vertex sequence `v : Fin n → ℝ × ℝ`, and a line is given by a point `o` and a
direction `d`. `Definitions` records four predicates (monotone chain, monotone polygon,
`y`-monotone polygon, interior cusp) by their defining equivalences, and
`monotonePolygonDefinitions` defines them. Chains are compared by the coordinates of the
orthogonal projections of their vertices (`projectionCoordinate`), the boundary of a polygon is
split into a forward chain and a backward chain from one vertex (`forwardChain`,
`backwardChain`), and reflex vertices are detected by the sign of the turn relative to the
signed shoelace area (`signedArea2`, `IsReflexVertex`).

## References

* [J. O'Rourke, *Art Gallery Theorems and Algorithms*
  (§1.3.2, "Monotone Polygons", p. 14)][orourke1987artgallery]
* [D. M. Mount, *CMSC 754: Computational Geometry*
  (Lecture 5, "Monotone Polygons", p. 31)][mount2020cmsc754]
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.MonotonePolygons

open MathlibExt.Geometry.SegmentVisibilityShared
open Cslib.Algorithms.Lean.Geometry (cross)

/-- Coordinate of the orthogonal projection onto the line `o + ℝ • d`, for `d ≠ 0`.
The projected point is `o + projectionCoordinate o d p • d`. -/
noncomputable def projectionCoordinate (o d p : ℝ × ℝ) : ℝ :=
  ((p.1 - o.1) * d.1 + (p.2 - o.2) * d.2) / (d.1 ^ 2 + d.2 ^ 2)

/-- The first `k` boundary edges, starting at `a`, in the given cyclic order. -/
def forwardChain {n : ℕ} (v : Fin n → ℝ × ℝ) (a : Fin n) (k : ℕ) :
    Fin (k + 1) → ℝ × ℝ :=
  fun j => v ((finRotate n)^[j.val] a)

/-- The first `k` boundary edges, starting at `a`, in the reverse cyclic order. -/
def backwardChain {n : ℕ} (v : Fin n → ℝ × ℝ) (a : Fin n) (k : ℕ) :
    Fin (k + 1) → ℝ × ℝ :=
  fun j => v (((finRotate n).symm)^[j.val] a)

/-- Twice the signed shoelace area of the closed vertex sequence `v`: the sum over `i` of the
cross product `cross (vᵢ, vᵢ₊₁)`, indices taken modulo `n`. -/
noncomputable def signedArea2 {n : ℕ} (v : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, cross (v i) (v (finRotate n i))

/-- Vertex `i` of `v` passes the reflex test when
`signedArea2 v · cross (vᵢ − vᵢ₋₁, vᵢ₊₁ − vᵢ) < 0` (indices modulo `n`): the turn at `vᵢ` has
the sign opposite to the shoelace area. For a simple polygon this test is meant to pick out the
reflex vertices (interior angle greater than `π`); this declaration does not prove that. -/
noncomputable def IsReflexVertex {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  signedArea2 v *
    cross (v i - v ((finRotate n).symm i)) (v (finRotate n i) - v i) < 0

/-- The four predicates of the definitions of monotone polygons. A chain `p` is monotone along
the line through `o` with direction `d ≠ 0` when the coordinates of its vertices' orthogonal
projections onto that line are weakly increasing or weakly decreasing. A polygon `v` is monotone
along that line when it is simple and some two of its vertices split its boundary into two such
chains. It is `y`-monotone when it is monotone along the `y`-axis. An interior cusp is a vertex
of a simple polygon that passes the reflex test and whose two neighbours are both no higher, or
both no lower, than it. -/
structure Definitions where
  chainMonotone : ∀ {k : ℕ}, (Fin k → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  polygonMonotone : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  yMonotone : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → Prop
  interiorCusp : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → Fin n → Prop
  chainMonotone_iff : ∀ {k : ℕ} (p : Fin k → ℝ × ℝ) (o d : ℝ × ℝ), d ≠ 0 →
    (chainMonotone p o d ↔
      Monotone (fun j => projectionCoordinate o d (p j)) ∨
      Antitone (fun j => projectionCoordinate o d (p j)))
  polygonMonotone_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ) (o d : ℝ × ℝ), d ≠ 0 →
    (polygonMonotone v o d ↔ IsSimplePolygon v ∧
      ∃ (a : Fin n) (k : ℕ), 0 < k ∧ k < n ∧
        chainMonotone (forwardChain v a k) o d ∧
        chainMonotone (backwardChain v a (n - k)) o d)
  yMonotone_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ),
    (yMonotone v ↔ polygonMonotone v (0, 0) (0, 1))
  interiorCusp_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n),
    (interiorCusp v i ↔ IsSimplePolygon v ∧ IsReflexVertex v i ∧
      (((v ((finRotate n).symm i)).2 ≤ (v i).2 ∧ (v (finRotate n i)).2 ≤ (v i).2) ∨
       ((v i).2 ≤ (v ((finRotate n).symm i)).2 ∧ (v i).2 ≤ (v (finRotate n i)).2)))

/-- **Monotone polygons.** The four predicates of `Definitions`. A line is represented by a
point `o` and a direction `d`, and either orientation along it is allowed; every predicate below
that takes a line is false for `d = 0`, which gives no line.

* A chain `p : Fin k → ℝ × ℝ` is monotone along the line when `d ≠ 0` and the coordinates
  `projectionCoordinate o d (p j)` of the orthogonal projections of its vertices are weakly
  increasing or weakly decreasing in `j`. Consecutive vertices may project to the same point.
* A polygon `v : Fin n → ℝ × ℝ` is monotone along the line when it is simple
  (`IsSimplePolygon v`) and, for some vertex `a` and some `k` with `0 < k < n`, the forward chain
  of `k` edges from `a` and the backward chain of `n - k` edges from `a` are both monotone along
  it. These two chains have the same start and end vertices and together traverse the entire
  boundary.
* A polygon is `y`-monotone when it is monotone along the line through `(0, 0)` with direction
  `(0, 1)`.
* Vertex `i` of `v` is an interior cusp when `v` is simple, `i` passes the reflex test
  `IsReflexVertex v i` (the turn at `v i` has the sign opposite to the shoelace area), and the
  two neighbouring vertices are both no higher, or both no lower, than `v i`. A neighbour at the
  same height counts on either side.

Source: [J. O'Rourke, *Art Gallery Theorems and Algorithms* (§1.3.2, "Monotone Polygons",
p. 14)][orourke1987artgallery] defines monotone chains by the order of the projections of their
vertices onto a line, with adjacent vertices allowed to project to the same point; monotone
polygons as those partitioned into two chains monotone with respect to the same line; and
interior cusps as reflex vertices that are local extrema in height, whose height condition this
definition reads as: neither neighbour is higher, or neither is lower. In the source, every
polygon is simple (§1.2.1, p. 2) and a reflex vertex has interior angle larger than 180°
(§1.2.1, p. 2). [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 5, "Monotone
Polygons", p. 31)][mount2020cmsc754] defines a simple polygon to be monotone with respect to a
line when its boundary splits into two polygonal curves monotone with respect to it, a curve
being monotone when every line orthogonal to the given line meets it in a connected set; this
definition uses the projection order of O'Rourke instead. The representation of a line by a
point and a direction, the value for `d = 0`, the description of the split by a vertex and an
edge count, and the shoelace reflex test are this definition's conventions; the reflex test is
not proved here to pick out the vertices with interior angle larger than 180°. -/
def monotonePolygonDefinitions : Definitions :=
  let chain : ∀ {k : ℕ}, (Fin k → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun p o d =>
    d ≠ 0 ∧ (Monotone (fun j => projectionCoordinate o d (p j)) ∨
      Antitone (fun j => projectionCoordinate o d (p j)))
  let polygon : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun {n} v o d =>
    IsSimplePolygon v ∧
      ∃ (a : Fin n) (k : ℕ), 0 < k ∧ k < n ∧
        chain (forwardChain v a k) o d ∧ chain (backwardChain v a (n - k)) o d
  { chainMonotone := chain
    polygonMonotone := polygon
    yMonotone := fun v => polygon v (0, 0) (0, 1)
    interiorCusp := fun {n} v i => IsSimplePolygon v ∧ IsReflexVertex v i ∧
      (((v ((finRotate n).symm i)).2 ≤ (v i).2 ∧ (v (finRotate n i)).2 ≤ (v i).2) ∨
       ((v i).2 ≤ (v ((finRotate n).symm i)).2 ∧ (v i).2 ≤ (v (finRotate n i)).2))
    chainMonotone_iff := fun _ _ _ hd => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
    polygonMonotone_iff := fun _ _ _ _ => Iff.rfl
    yMonotone_iff := fun _ => Iff.rfl
    interiorCusp_iff := fun _ _ => Iff.rfl }

end MathlibExt.Geometry.MonotonePolygons
