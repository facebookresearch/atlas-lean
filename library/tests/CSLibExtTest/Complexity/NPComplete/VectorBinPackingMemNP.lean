/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.VectorBinPackingMemNP

/-!
# Checks for the VECTOR BIN PACKING verifier

Each check runs the verifier on bit strings: an encoded instance and an encoded certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.VectorBinPackingMemNP

open MetaMathlibExt.Complexity.NPComplete.VectorBinPacking MetaMathlibExt.BitstringEncoding

-- Two items `(1, 1)` in dimension `2`: each fills a bin, so exactly two bins are needed.
private def full : List (List (ℕ × ℕ)) := [[(1, 1), (1, 1)], [(1, 1), (1, 1)]]

-- Bins `0` and `1`, each with denominator `1` and numerator `1` for its own item.
private def apart : Cert :=
  ([0, 1], [0, 1], [0, 1], [[(1, [1, 0]), (1, [1, 0])], [(1, [0, 1]), (1, [0, 1])]])

-- At the exact budget `K = 2` the certificate is accepted.
example : verify (bitEncode ((2, full, 2) : VectorBinPackingInstance), bitEncode apart) = true := by
  decide +kernel

-- Just below it, `K = 1`, both items go to bin `0`: their numerators `1, 1` exceed the
-- denominator `1`, and the certificate is rejected.
example : verify (bitEncode ((2, full, 1) : VectorBinPackingInstance),
    bitEncode (([0, 0], [0, 1], [0, 1], [[(1, [1, 1]), (1, [1, 1])],
      [(1, [1, 1]), (1, [1, 1])]]) : Cert)) = false := by
  decide +kernel

-- Two items `(1/2, 1)` fit in one bin in coordinate `0` but not in coordinate `1`. A certificate
-- that lists coordinate `0` only, with exact sums for it, is rejected.
example : verify (bitEncode ((2, [[(1, 2), (1, 1)], [(1, 2), (1, 1)]], 1) :
      VectorBinPackingInstance),
    bitEncode (([0, 0], [0, 1], [0], [[(2, [1, 1])], [(2, [1, 1])]]) : Cert)) = false := by
  decide +kernel

-- With `K = 1`, the certificate that sends the second item to bin `1` is rejected, although its
-- numerators and denominators are exact.
example :
    verify (bitEncode ((2, full, 1) : VectorBinPackingInstance), bitEncode apart) = false := by
  decide +kernel

-- Malformed encodings are rejected: a truncated certificate, and an instance string that does not
-- decode.
example : verify (bitEncode ((2, full, 2) : VectorBinPackingInstance),
    (bitEncode apart).dropLast) = false := by
  decide +kernel

example : verify ([true], bitEncode apart) = false := by
  decide +kernel

-- With no items, the empty certificate is accepted whatever the dimension.
example : verify (bitEncode ((5, [], 1) : VectorBinPackingInstance),
    bitEncode (([], [], [], []) : Cert)) = true := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.VectorBinPackingMemNP
