/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Geometry.ProperCrossingConflictGraph

/-!
# Plane partitions of complete convex geometric graphs

This file states that, for $2m$ points in convex position in the plane with $m \ge 2$ and no three
of them collinear, the proper-crossing conflict graph of the points has chromatic number $m$.
-/

public section

namespace WantedExt.Geometry.PlanePartitionConvexPositionWanted

open EuclideanGeometry MathlibExt.Geometry.ProperCrossingConflictGraphWanted

/-- **Plane partitions of complete convex geometric graphs.** Let $P$ consist of $n = 2m$ points in
convex position in the plane, with $m \ge 2$ and no three points collinear. The minimum number of
plane subgraphs partitioning the edges of the complete geometric graph on $P$ is $m$. Equivalently,
the proper-crossing conflict graph $X(P)$ has chromatic number $m$.

Here $P$ is a finite set of points of `ℝ²`; convex position is
`EuclideanGeometry.HasConvexNGon P.card ↑P`, and no three collinear is
`EuclideanGeometry.NonTrilinear`; $X(P)$ is `properCrossingConflictGraph P hP`, and its chromatic
number is `SimpleGraph.chromaticNumber`, in `ℕ∞`. Only the chromatic-number formulation is stated.

Source: as stated on the repository page
[Plane partitions of complete convex geometric graphs](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Geometry/discrete-geometry/open-problems-project/incidences-and-drawings/plane-partition-number-in-convex-position.md),
which credits [F. Bernhart and P. C. Kainen, *The book thickness of a graph* (§3, Theorems 3.3–3.4
and Fig. 1 (pp. 323–324))][bernhart1979book] (not read; unverified) and [P. Bose, F. Hurtado,
E. Rivera-Campo and D. R. Wood, *Partitions of complete geometric graphs into plane trees* (§2,
first two paragraphs and the cyclic-order observation)][bose2006planetrees]
(not read; unverified). -/
public theorem_wanted chromaticNumber_properCrossingConflictGraph_of_hasConvexNGon (m : ℕ)
    (hm : 2 ≤ m) (P : Finset ℝ²) (hcard : P.card = 2 * m) (hconv : HasConvexNGon P.card ↑P)
    (hP : NonTrilinear (↑P : Set ℝ²)) :
    (properCrossingConflictGraph P hP).1.chromaticNumber = m

end WantedExt.Geometry.PlanePartitionConvexPositionWanted
