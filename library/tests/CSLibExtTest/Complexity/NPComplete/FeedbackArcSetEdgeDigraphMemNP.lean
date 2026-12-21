/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphMemNP

/-! # The sparse edge-digraph verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open FeedbackArcSet (FeedbackArcSetInstance)

example : feedbackArcSetEdgeDigraphDec ∈ Cslib.Complexity.NP := feedbackArcSetEdgeDigraph_mem_NP

-- Only two of the 1024 vertices are incident to the cycle. One exception suffices.
private def cycleBits := bitEncode ((1024, [(0, 1), (1, 0)], 1) : FeedbackArcSetInstance)

private def cycleRows : List Row := [(0, 0, 0, 1), (1, 1, 1, 0)]

example : verify (cycleBits, bitEncode ((cycleRows, [(1, 0)]) : Witness)) = true := by decide

-- No backward arc accounted for.
example : verify (cycleBits, bitEncode ((cycleRows, []) : Witness)) = false := by decide

-- The proposed endpoints imply only one of the two required adjacencies.
example : verify (cycleBits, bitEncode (([(0, 0, 0, 1), (1, 1, 1, 2)], [(1, 0)]) : Witness)) =
    false := by decide

-- The two different payloads for 2 both give the arc (0, 2).
example : distinct (delimit [false, false] ++ delimit [false, false, true]) = false := by decide

example : verify (cycleBits, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
