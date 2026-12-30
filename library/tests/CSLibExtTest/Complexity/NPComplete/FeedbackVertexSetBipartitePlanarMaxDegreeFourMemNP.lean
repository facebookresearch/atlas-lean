/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFourMemNP

/-! # Tests for the bipartite planar feedback vertex set verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The `4`-cycle `0 - 1 - 2 - 3 - 0` with bound `k`. -/
private def square (k : ℕ) : FeedbackVertexSet.FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], k)

-- A bit string that decodes to no instance is rejected, whatever the certificate.
example (w : List Bool) : drawTest ([true], w) = false := rfl
-- So is a drawing certificate that decodes to no list of directed edges.
example : drawTest (bitEncode (square 1), [true]) = false := by decide +kernel
-- The verifier rejects as soon as the bipartite feedback vertex set verifier rejects.
example (V : List Bool × List Bool → Bool) (x w : List Bool) (h : V (x, firstFrame w) = false) :
    verify V (x, w) = false := by
  simp [verify, h]

example : feedbackVertexSetBipartitePlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetBipartitePlanarMaxDegreeFour_mem_NP

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
