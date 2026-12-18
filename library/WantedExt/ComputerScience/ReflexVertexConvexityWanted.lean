/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.MonotonePolygonDefinitions
public import WantedExt.ComputerScience.PolygonTriangulationWanted

/-!
# The reflex test and local convexity of a polygon region

`MathlibExt.Geometry.MonotonePolygons.IsReflexVertex` tests a vertex of a polygon by the sign of
its turn relative to the signed shoelace area. This module states that, for a simple polygon with
its filled region, the test holds exactly when the region is not locally convex at the vertex,
the interpretation of a reflex vertex as one with interior angle greater than `π`.
-/

@[expose] public section

namespace MathlibExt.Geometry.MonotonePolygons

open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion)

/-- **The reflex test detects the vertices where a polygon region is not locally convex.** Let
`v` be the vertices of a simple polygon, in either orientation, and let `P` be its filled region
(`IsPolygonRegion v P`: a compact set with nonempty interior whose frontier is the polygon's
boundary). Then vertex `i` passes the reflex test `IsReflexVertex v i`, whose turn at `v i` has
the sign opposite to the shoelace area, exactly when `P` is not locally convex at `v i`: for every
`r > 0`, the intersection of `P` with the ball of radius `r` about `v i` is not convex. The balls
are those of the product metric of `ℝ × ℝ`, axis-parallel squares.

Near `v i`, the region coincides with the sector between the two edges at `v i`, which is convex
exactly when its angle is at most `π`; so the test picks out the vertices with interior angle
greater than `π`. A straight-through vertex, with angle `π`, is locally convex and fails the test.
No vertex is assumed to be in general position.

Source: J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987,
§1.2.1, p. 2 (reflex vertices, those with interior angle larger than 180°) and §1.3.2, p. 14
(interior cusps, defined through reflex vertices),
https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/Art_Gallery_Full_Book.pdf. The
source does not prove the characterization by local convexity. -/
public theorem_wanted isReflexVertex_iff_not_locallyConvex {n : ℕ} (v : Fin n → ℝ × ℝ)
    (P : Set (ℝ × ℝ)) (hP : IsPolygonRegion v P) (i : Fin n) :
    IsReflexVertex v i ↔ ∀ r > 0, ¬ Convex ℝ (P ∩ Metric.ball (v i) r)

end MathlibExt.Geometry.MonotonePolygons
