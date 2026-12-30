/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanarHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the 2-subdivision feedback vertex set reductions -/

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanar
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance)
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    feedbackVertexSetTwoSubdivisionPlanarDec :=
  satDec_polyManyOneRed_feedbackVertexSetTwoSubdivisionPlanar

-- A triangle becomes a nine-cycle. Each edge gets its own two vertices; K is unchanged.
example : transform (3, [(0, 1), (1, 2), (2, 0)], 1) =
    (9, [(0, 3), (3, 4), (4, 1), (1, 5), (5, 6), (6, 2), (2, 7), (7, 8), (8, 0)], 1) := rfl

-- The empty bit string is not an encoding, and the empty graph has no positive budget.
example : feedbackVertexSetTwoSubdivisionPlanarDec [] = false := rfl

example : feedbackVertexSetTwoSubdivisionPlanarDec
    (bitEncode ((0, [], 0) : FeedbackVertexSetInstance)) = false := by
  simp [feedbackVertexSetTwoSubdivisionPlanarDec, WellFormed]

-- But the zero-budget output of the first reduction is feasible and maps to a yes-instance.
example : feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode (transform (0, [], 0))) = true := by
  simp only [feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact singleton_yes

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision in
example : Cslib.Complexity.NPComplete feedbackVertexSetTwoSubdivisionDec :=
  .mk feedbackVertexSetTwoSubdivision_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_feedbackVertexSetTwoSubdivision)
