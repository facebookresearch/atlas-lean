/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

open MetaMathlibExt.BitstringEncoding

example : feedbackVertexSetDirectedDegreeTwoDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetDirectedDegreeTwo_mem_NP

-- Only the tail needs a rank, even with many isolated vertices.
example : verify (bitEncode ((2 ^ 40, [(0, 1)], 1) : FeedbackVertexSetDirectedInstance),
    witness [(0, 1)] [] [(0, 0)]) = true := by decide

-- Deleting one tail breaks a two-cycle. Without deletion even conflicting ranks fail.
private abbrev cycle : FeedbackVertexSetDirectedInstance := (2, [(0, 1), (1, 0)], 1)

example : verify (bitEncode cycle, witness cycle.2.1 [0] [(1, 0)]) = true := by decide

example : verify (bitEncode cycle, witness cycle.2.1 [] [(0, 0), (1, 1), (0, 2)]) = false := by
  decide

-- A third outgoing arc fails independently of the proposed deletion.
private abbrev fork : FeedbackVertexSetDirectedInstance := (4, [(0, 1), (0, 2), (0, 3)], 1)

example : verify (bitEncode fork, witness fork.2.1 [0] []) = false := by decide

-- The payloads [false] and [false, true] both decode to 2. A noncanonical tail is accepted,
-- but a repeated arc with a different spelling is still a duplicate.
private def raw (arcs : List Bool) : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit arcs ++ bitEncode (1 : ℕ))

private def alt : List Bool := delimit (delimit [false] ++ bitEncode (0 : ℕ))

example : verify (raw alt, witness [(2, 0)] [2] []) = true := by decide

example : verify (raw (alt ++ bitEncode ([(2, 0)] : Edges)), witness [(2, 0), (2, 0)] [2] []) =
    false := by decide

example : verify ([true], witness [] [] []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
