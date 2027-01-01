/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles

/-!
# Spherical great-circle arrangements

On the unit two-sphere, a finite family of distinct great circles is represented by its
set of two-dimensional linear planes in Euclidean three-space. The vertices are the points
on two or more circles. With at least two circles, the open edges on a circle are the
connected components after removing the vertices. The faces are the components of the
sphere with all the circles removed. An open edge is a boundary edge of a face if it lies
in the closure of that face. This representation distinguishes the two open semicircles
between antipodal vertices, even if they have exactly the same endpoints.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Geometry

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- A finite family of distinct great circles on the unit two-sphere, represented by the
two-dimensional linear planes that cut out the circles. No nonconcurrency or lower bound
on the number of circles is imposed.

Source: Eyal Ackerman, Kevin Buchin, Christian Knauer, Rom Pinchasi, and Günter Rote,
*There Are Not Too Many Magic Configurations*, Discrete & Computational Geometry 39 (2008),
3–16, §1, p. 6 (great circles as plane sections and ordinary intersections),
<https://doi.org/10.1007/s00454-007-9023-0>. -/
structure GreatCircleArrangement where
  /-- The finite set of distinct planes that generate the circles. -/
  planes : Finset (Submodule ℝ Space)
  /-- Each generating plane has real dimension two. -/
  finrank_eq_two : ∀ P ∈ planes, Module.finrank ℝ P = 2

namespace GreatCircleArrangement

/-- The generating planes whose great circles pass through `x`, with membership tested on the
unit sphere. A point outside the sphere lies on none of the circles. -/
def planesThrough (A : GreatCircleArrangement) (x : Space) : Finset (Submodule ℝ Space) := by
  classical
  exact A.planes.filter fun P => x ∈ SphereGreatCircles.greatCircleSet 1 P

/-- The vertices are points incident to at least two circles of the arrangement.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §1, p. 6, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def vertices (A : GreatCircleArrangement) : Set Space :=
  {x | 2 ≤ (A.planesThrough x).card}

/-- An ordinary vertex lies on exactly two circles of the arrangement, including no third
circle.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §1, p. 6, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def IsOrdinary (A : GreatCircleArrangement) (x : Space) : Prop :=
  (A.planesThrough x).card = 2

/-- The open edges, for an arrangement with at least two circles, are the nonempty connected
components of each circle with its vertices removed. For at most one circle there are no
edges in this convention.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §2, pp. 7–8 (edges and consecutive vertices),
<https://doi.org/10.1007/s00454-007-9023-0>. -/
def edges (A : GreatCircleArrangement) : Set (Set Space) :=
  {e | 2 ≤ A.planes.card ∧ ∃ P ∈ A.planes,
    let s := SphereGreatCircles.greatCircleSet 1 P \ A.vertices
    ∃ x ∈ s, e = connectedComponentIn s x}

/-- The arrangement's faces are the nonempty connected components of the part of the sphere
outside every circle. In particular, points outside the sphere are not in any face.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §2, p. 7 and Fig. 4, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def faces (A : GreatCircleArrangement) : Set (Set Space) :=
  let s := Metric.sphere (0 : Space) 1 \
    ⋃ P ∈ A.planes, SphereGreatCircles.greatCircleSet 1 P
  {F | ∃ x ∈ s, F = connectedComponentIn s x}

/-- The boundary edges of a face are the open edges contained in its closure. This tests the
whole open edge, not just one or both of its endpoint vertices. -/
def boundaryEdges (A : GreatCircleArrangement) (F : A.faces) : Set (Set Space) :=
  {e ∈ A.edges | e ⊆ closure F.val}

/-- The size of a face is the cardinality of its set of boundary edges, expressed as an extended
natural number so the definition does not require a finiteness proof. Triangles and
quadrangles have sizes three and four, respectively.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §2, p. 7, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def faceSize (A : GreatCircleArrangement) (F : A.faces) : ℕ∞ := (A.boundaryEdges F).encard

/-- Two distinct faces are adjacent if they have a common boundary edge.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §2, p. 7, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def Adjacent (A : GreatCircleArrangement) (F G : A.faces) : Prop :=
  F ≠ G ∧ ∃ e ∈ A.boundaryEdges F, e ∈ A.boundaryEdges G

/-- A circle of the arrangement is adjacent to a face if it contains one of the face's boundary
edges. Passing through a boundary vertex alone is not enough.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §2, p. 7, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def CircleAdjacent (A : GreatCircleArrangement) (P : A.planes) (F : A.faces) : Prop :=
  ∃ e ∈ A.boundaryEdges F, e ⊆ SphereGreatCircles.greatCircleSet 1 P.val

end GreatCircleArrangement
end MathlibExt.Geometry
