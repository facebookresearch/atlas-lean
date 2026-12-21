/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import MathlibExt.Geometry.PolygonTriangulation

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.PolygonTriangulation

open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion diagonalAndTriangulationDefinitions)

/-- **A convex vertex of a monotone mountain cuts off an ear.** Let $P$ be the closed region
of a simple polygon with $n + 1 \ge 4$ vertices $p_0, \ldots, p_n$ in boundary order.
Suppose their $x$-coordinates strictly increase and every intermediate vertex lies strictly
above the line through the base $p_0 p_n$. The leftmost vertex farthest from this line is
an intermediate convex vertex. Here height is measured by twice the signed area of
$p_0 p_n p_i$, proportional to the distance from the line. At an intermediate vertex $p_i$,
convexity means an interior angle less than $\pi$, or equivalently a clockwise turn.
For every such convex vertex, the segment joining $p_{i-1}$ to $p_{i+1}$ is an internal
diagonal: its open segment lies in the interior of $P$.

Sources: [J. Erickson, *Computational Topology* (2023, §1.4, proof of the Diagonal Lemma,
pp. 7–8)][erickson2023simplepolygons] for the mountain, clockwise test, farthest vertex and
diagonal; [J. O'Rourke, *Art Gallery Theorems and Algorithms* (§1.3.1, proof of Theorem 1.2,
p. 12, and §1.3.2, Fig. 1.21b case, p. 22)][orourke1987artgallery] for the diagonal at a convex
corner whose triangle contains no other vertex. Erickson states the convexity of the farthest
vertex and the diagonal claim without proof, and neither source breaks ties among farthest
vertices; the leftmost choice is made here. -/
theorem_wanted monotoneMountain_exists_convex_and_isDiagonal {n : ℕ} (hn : 3 ≤ n)
    (p : Fin (n + 1) → ℝ × ℝ) (P : Set (ℝ × ℝ)) (hP : IsPolygonRegion p P)
    (hx : StrictMono fun i => (p i).1)
    (habove : ∀ i, 0 < i → i < Fin.last n → 0 < planarTurn (p 0) (p (Fin.last n)) (p i)) :
    let height := fun i => planarTurn (p 0) (p (Fin.last n)) (p i)
    let next := finRotate (n + 1)
    let convexAt := fun i => planarTurn (p (next.symm i)) (p i) (p (next i)) < 0
    (∃ i, 0 < i ∧ i < Fin.last n ∧ (∀ j, height j ≤ height i) ∧
      (∀ j, height j = height i → i ≤ j) ∧ convexAt i) ∧
    ∀ i, 0 < i → i < Fin.last n → convexAt i →
      (diagonalAndTriangulationDefinitions p P hP).IsDiagonal (next.symm i, next i)

end Cslib.Algorithms.Lean.Geometry.PolygonTriangulation
