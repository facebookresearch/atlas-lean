/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularMemNP

namespace CSLibExtTest.Complexity.NPComplete.MatrixDominationUpperTriangularMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatrixDomination
open MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

-- The empty matrix has no positions to dominate, but the budget must still be positive.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ k : ℕ,
      let x := bitEncode ((0, [], k) : MatrixDominationInstance)
      (∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ↔ 0 < k := by
  obtain ⟨p, V, hV, hv⟩ := matrixDominationUpperTriangular_mem_NP
  refine ⟨p, V, hV, fun k => ?_⟩
  dsimp only
  rw [← hv]
  have hf : MatrixDominationFeasible (0, [], k) := by
    refine ⟨∅, by simp, by simp, ?_⟩
    simp [Entry]
  have ht : UpperTriangular (0, [], k) := by simp [UpperTriangular, Entry]
  simp [matrixDominationUpperTriangularDec, ht, hf, WellFormed]

end CSLibExtTest.Complexity.NPComplete.MatrixDominationUpperTriangularMemNP
