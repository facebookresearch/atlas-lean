/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexMemNP

/-!
# Tree-convex feedback vertex set certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTreeConvex

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

example : feedbackVertexSetTreeConvexDec ∈ Cslib.Complexity.NP := feedbackVertexSetTreeConvex_mem_NP

-- A nonempty tree side is essential, but its isolated vertices cost no certificate space.
example : check 0 [] [] = false := by decide
example : check (2 ^ 80) [] [] = true := by decide
example : ¬IsTreeConvex (⊥ : SimpleGraph (Fin 0)) := by
  rintro ⟨X, -, T, ht, -⟩
  obtain ⟨x⟩ := ht.connected.nonempty
  exact Fin.elim0 x.val

private def square : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

-- Both outside vertices see the same tree edge, directed from 2 to 0.
private def rows : List Row := [(1, 0, 0, 0), (1, 2, 0, 1), (3, 2, 0, 1), (3, 0, 0, 0)]

example : WellFormed (4, square, 1) := by
  have wf : MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet.WellFormed (4, square, 1) := by
    unfold MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet.WellFormed
    decide
  exact ⟨wf, check_sound wf (R := rows) (by decide)⟩

example : raw (bitEncode ((4, square, 1) : FeedbackVertexSetInstance)) (bitEncode rows) = true := by
  rw [raw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Two roots in one neighbourhood do not certify connectivity.
example : check 3 [(1, 0), (1, 2)] [(1, 0, 0, 0), (1, 2, 2, 0)] = false := by decide

-- The two neighbourhoods cannot orient the shared tree edge in opposite directions.
example : check 4 square [(1, 0, 0, 0), (1, 2, 0, 1), (3, 2, 2, 0), (3, 0, 2, 1)] = false := by
  decide

-- No fabricated edge may bridge a gap, nor may one vertex appear on both sides.
example : check 3 [(1, 0)] [(1, 0, 2, 1), (1, 2, 2, 0)] = false := by decide
example : check 3 [(1, 0), (2, 1)] [(1, 0, 0, 0), (2, 1, 1, 0)] = false := by decide

example : feedbackVertexSetTreeConvexDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetTreeConvexDec, h]

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTreeConvex
