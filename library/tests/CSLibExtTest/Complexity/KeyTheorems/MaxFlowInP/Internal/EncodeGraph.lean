/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.KeyTheorems.MaxFlowInP.Internal.EncodeGraph
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for max-flow bit-string graph encoding helpers

Tests covered in this file:
- `hasPathEdge` accepts a forward consecutive arc `(0, 1)` on the encoded path `[0, 1, 2]`.
- `hasPathEdge` rejects the reverse arc `(1, 0)` on the encoded path `[0, 1, 2]`.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.MaxFlowInP.Internal.EncodeGraph

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

/-- `hasPathEdge` accepts the forward consecutive arc `(0, 1)` on `[0, 1, 2]`. -/
example : hasPathEdge (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode ([0, 1, 2] : List ℕ)) =
    true := by
  decide +kernel

/-- `hasPathEdge` rejects the reverse arc `(1, 0)` on `[0, 1, 2]`. -/
example : hasPathEdge (bitEncode (1 : ℕ)) (bitEncode (0 : ℕ)) (bitEncode ([0, 1, 2] : List ℕ)) =
    false := by
  decide +kernel

end CSLibExtTest.Complexity.KeyTheorems.MaxFlowInP.Internal.EncodeGraph
