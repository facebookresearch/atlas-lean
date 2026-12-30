/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for binary prefix reversal certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

private def instanceBits (s t : List ℕ) (k : ℕ) := bitEncode (s, t, k)

-- Reverse the first two letters of 010, then all three of 100.
private def twoFlips := frames [delimit [false, true] ++ [false], delimit [true, false, false]]

#guard verify (instanceBits [0, 1, 0] [0, 0, 1] 2, twoFlips)
#guard !verify (instanceBits [0, 1, 0] [0, 0, 1] 1, twoFlips)
#guard !verify (instanceBits [0, 1, 0] [1, 0, 0] 2, twoFlips)

-- A broken link: the second row starts with 010 rather than 100.
#guard !verify (instanceBits [0, 1, 0] [0, 1, 0] 2,
  frames [delimit [false, true] ++ [false], delimit [false, true, false]])

-- No flips, a zero budget, a missing symbol, and a nonbinary target.
#guard verify (instanceBits [0, 1] [0, 1] (2 ^ 40), [])
#guard !verify (instanceBits [0, 1] [0, 1] 0, [])
#guard !verify (instanceBits [1, 1] [1, 1] 2, [])
#guard !verify (instanceBits [0, 1] [0, 2] 2, [])

-- Invalid instance, truncated outer and inner frames, and a forbidden length-zero flip.
#guard !verify ([true], [])
#guard !verify (instanceBits [0, 1] [0, 1] 1, [true])
#guard !verify (instanceBits [0, 1] [1, 0] 1, frames [[true, false, true, true]])
#guard !verify (instanceBits [0, 1] [0, 1] 1, frames [delimit [] ++ [false, true]])

end CSLibExtTest.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP
