/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarDefs

/-! # Budget and decoding checks for planar feedback vertex set -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

open BitstringEncoding
open FeedbackVertexSet (FeedbackVertexSetInstance)

-- The empty graph is a forest, but the planar language forbids its zero budget.
example :
    feedbackVertexSetPlanarDec (bitEncode ((0, [], 0) : FeedbackVertexSetInstance)) = false := by
  simp [feedbackVertexSetPlanarDec, bitDecode_bitEncode, WellFormed]

-- Even a forest is rejected when the budget exceeds the vertex count.
example :
    feedbackVertexSetPlanarDec (bitEncode ((1, [], 2) : FeedbackVertexSetInstance)) = false := by
  simp [feedbackVertexSetPlanarDec, bitDecode_bitEncode, WellFormed]

example : feedbackVertexSetPlanarDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar
