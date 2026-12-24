/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import MathlibExt.Geometry.Convex.IntegerSquareGrid

/-! # A vertex bound for convex hulls of square integer-grid sets -/

@[expose] public section

namespace MathlibExt.Geometry

/-- **Few vertices on the convex hull of an integer-grid set.** There is an absolute real
constant `C > 0` such that for every integer `k ≥ 1` and every subset `s` of the real grid
`{0, …, k}²`, the real convex hull of `s` has at most `C * k^(2/3)` extreme points. Only
extreme points count, not intermediate lattice points on a straight side. The hull may be
empty, a point, a segment, or a two-dimensional polygon. The vertex set is finite by
`finite_extremePoints_convexHull_of_subset_integerSquareGrid`, so `Set.ncard` counts all vertices.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §2, p. 9:5 (proof of Lemma 10),
https://doi.org/10.4230/LIPIcs.GD.2024.9. This passage cites the lattice-polygon bound to
Matoušek's Exercise 2 and gives a constant from Bárány and Prodromou. The source does not prove
the bound or discuss degenerate hulls. The latter have at most two extreme points, so increasing
the absolute constant to at least 2 covers them. -/
public theorem_wanted latticeHullVertexBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ s : Set (ℝ × ℝ), s ⊆ integerSquareGrid k →
      (((convexHull ℝ s).extremePoints ℝ).ncard : ℝ) ≤ C * (k : ℝ) ^ (2 / 3 : ℝ)

end MathlibExt.Geometry
