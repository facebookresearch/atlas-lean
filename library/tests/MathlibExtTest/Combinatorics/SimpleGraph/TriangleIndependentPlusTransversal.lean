/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TriangleIndependentPlusTransversal

namespace MathlibExt.GraphTheory.TriangleIndependentPlusTransversalErdosProblem621Wanted

example : triangleIndependentPlusTransversal := triangleIndependentPlusTransversal_holds

/-- For a graph on three vertices the sum is at most `2`. The triangle has the sum `1 + 1`. -/
example (G : SimpleGraph (Fin 3)) :
    triangleIndependenceNumber G + triangleTransversalNumber G ≤ 2 := by
  have := triangleIndependentPlusTransversal_holds 3 G
  omega

/-- A graph without edges has the sum `0`. -/
example (n : ℕ) : triangleIndependenceNumber (⊥ : SimpleGraph (Fin n)) = 0 := by
  simp [triangleIndependenceNumber]

end MathlibExt.GraphTheory.TriangleIndependentPlusTransversalErdosProblem621Wanted
