/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KClusteringSumMemNP

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open MetaMathlibExt.BitstringEncoding
open Clustering (ClusteringInstance)

example : kClusteringSumDec ∈ Cslib.Complexity.NP := kClusteringSum_mem_NP

private def input (k b : ℕ) := bitEncode (([[0, 3], [3, 0]], k, b) : ClusteringInstance)
private def together := bitEncode ([0, 0] : List ℕ)
private def apart := bitEncode ([0, 1] : List ℕ)

-- The one-block cost includes both ordered pairs. With two blocks it vanishes.
example : verify (input 1 6, together) = true := by decide +kernel
example : verify (input 1 5, together) = false := by decide +kernel
example : verify (input 2 1, apart) = true := by decide +kernel
example : verify (input 2 0, apart) = false := by decide +kernel

-- Missing blocks, out-of-range labels, too many blocks and a missing label.
example : verify (input 2 6, together) = false := by decide +kernel
example : verify (input 1 6, apart) = false := by decide +kernel
example : verify (input 3 6, apart) = false := by decide +kernel
example : verify (input 1 6, bitEncode ([0] : List ℕ)) = false := by decide +kernel

-- Even an affordable partition must use a square metric matrix.
example : verify (bitEncode (([[0, 0], [0, 0]], 2, 1) : ClusteringInstance), apart) = false := by
  decide +kernel
example : verify (bitEncode (([[0, 2], [3, 0]], 2, 1) : ClusteringInstance), apart) = false := by
  decide +kernel
example : verify (bitEncode (([[0, 3], [3]], 2, 1) : ClusteringInstance), apart) = false := by
  decide +kernel
example : verify (bitEncode (([[0, 1, 3], [1, 0, 1], [3, 1, 0]], 2, 2) : ClusteringInstance),
    bitEncode ([0, 0, 1] : List ℕ)) = false := by decide +kernel

-- Noncanonical payloads [false] and [false, false] stand for 2 and 4. The two
-- off-diagonal entries use different encodings of 2 but still give a symmetric matrix.
example : verify (delimit (delimit (delimit [] ++ delimit [false]) ++
    delimit (bitEncode ([2, 0] : List ℕ))) ++ (delimit [true] ++ [false, false]),
    together) = true := by decide +kernel

-- Incomplete frames on either side fail.
example : verify ([true], apart) = false := by decide +kernel
example : verify (input 1 6, [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
