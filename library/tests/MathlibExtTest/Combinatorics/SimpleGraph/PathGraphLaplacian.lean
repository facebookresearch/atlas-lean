/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PathGraphLaplacian
import Mathlib.Tactic.NormNum

/-!
# Tests for the quadratic form of the path-graph Laplacian

The Laplacian of the path graph on three vertices is the tridiagonal random-walk structure
matrix, and its quadratic form at a concrete vector, computed from the matrix entries, agrees
with the sum of squared consecutive differences.
-/

open Matrix SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.PathGraphLaplacian

/-- The Laplacian of the path graph on three vertices: `1` at the two ends of the diagonal,
`2` inside it and `-1` between neighbours. -/
lemma lapMatrix_pathGraph_three :
    (pathGraph 3).lapMatrix ℤ = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  decide

/-- The same matrix over `ℚ`. -/
lemma lapMatrix_pathGraph_three_rat :
    (pathGraph 3).lapMatrix ℚ = (!![1, -1, 0; -1, 2, -1; 0, -1, 1] : Matrix _ _ ℤ).map
      (Int.cast : ℤ → ℚ) := by
  rw [← lapMatrix_pathGraph_three]
  ext i j
  simp [lapMatrix, degMatrix, adjMatrix, diagonal_apply]

/-- At `x = (0, 1, 3)`, the quadratic form computed from the entries is `5`. -/
example : (![0, 1, 3] : Fin 3 → ℚ) ⬝ᵥ ((pathGraph 3).lapMatrix ℚ *ᵥ ![0, 1, 3]) = 5 := by
  rw [lapMatrix_pathGraph_three_rat]
  simp [dotProduct, mulVec, Fin.sum_univ_three]
  norm_num

/-- The same value from `dotProduct_lapMatrix_pathGraph_mulVec`: `(1 - 0)² + (3 - 1)² = 5`. -/
example : (![0, 1, 3] : Fin 3 → ℚ) ⬝ᵥ ((pathGraph 3).lapMatrix ℚ *ᵥ ![0, 1, 3]) = 5 := by
  rw [dotProduct_lapMatrix_pathGraph_mulVec]
  simp [Fin.sum_univ_two]
  norm_num

end MathlibExtTest.Combinatorics.SimpleGraph.PathGraphLaplacian
