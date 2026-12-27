/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Range

/-! # Square integer grids in the real plane -/

@[expose] public section

namespace MathlibExt.Geometry

/-- **Square integer grid.** The points of the real plane whose two coordinates belong to
`{0, …, k}`, including both endpoints on each axis. Each coordinate is the real cast of
an element of `Fin (k + 1)`.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §2, p. 9:5, for the `(k + 1)` by `(k + 1)` grid. Translate and
rescale it to have unit spacing and lower-left corner at the origin; the finite indices are this
formalization's representation. -/
def integerSquareGrid (k : ℕ) : Set (ℝ × ℝ) :=
  Set.range fun p : Fin (k + 1) × Fin (k + 1) ↦ ((p.1.val : ℝ), (p.2.val : ℝ))

/-- **Finiteness of the square integer grid.** The real points of `{0, …, k}²` form a finite set.

Source: derived here from finiteness of the product of the two index types. -/
theorem finite_integerSquareGrid (k : ℕ) : (integerSquareGrid k).Finite :=
  Set.finite_range _

/-- **Finiteness of hull vertices for a square integer-grid set.** The extreme points of the
real convex hull of a subset of `{0, …, k}²` are finite, without any nondegeneracy assumption.

Source: derived here from Mathlib's `extremePoints_convexHull_subset` and finiteness of the grid. -/
theorem finite_extremePoints_convexHull_of_subset_integerSquareGrid {k : ℕ} {s : Set (ℝ × ℝ)}
    (hs : s ⊆ integerSquareGrid k) : ((convexHull ℝ s).extremePoints ℝ).Finite :=
  ((finite_integerSquareGrid k).subset hs).subset extremePoints_convexHull_subset

end MathlibExt.Geometry
