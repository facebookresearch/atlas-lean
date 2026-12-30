/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MatrixCoverMemNP
meta import CSLibExt.Computability.Complexity.Karp.PartitionReductions
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the matrix cover verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MatrixCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatrixCover

private def sample (K : ℕ × ℕ) : MatrixCoverInstance := (2, [[1, 2], [3, 4]], K)

-- Opposite signs give `1 - 2 - 3 + 4 = 0`; equal signs give `1 + 2 + 3 + 4 = 10`.
#guard verify (bitEncode (sample (0, 0)), bitEncode ([0, 1] : List ℕ))
#guard !verify (bitEncode (sample (0, 0)), bitEncode ([0, 0] : List ℕ))
#guard verify (bitEncode (sample (10, 0)), bitEncode ([1, 1] : List ℕ))
#guard !verify (bitEncode (sample (9, 0)), bitEncode ([1, 1] : List ℕ))

-- The bound `K = 0 - 1 = -1` is below both values.
#guard !verify (bitEncode (sample (0, 1)), bitEncode ([1, 0] : List ℕ))
#guard verify (bitEncode (sample (1, 1)), bitEncode ([1, 0] : List ℕ))

-- A sign other than `0` or `1`, or a certificate of the wrong length, is rejected.
#guard !verify (bitEncode (sample (10, 0)), bitEncode ([0, 2] : List ℕ))
#guard !verify (bitEncode (sample (10, 0)), bitEncode ([0] : List ℕ))
#guard !verify (bitEncode (sample (10, 0)), bitEncode ([0, 0, 0] : List ℕ))

-- A matrix that is not `n × n` is rejected, as are undecodable inputs.
#guard !verify (bitEncode ((2, [[1, 2], [3]], (10, 0)) : MatrixCoverInstance),
  bitEncode ([0, 0] : List ℕ))
#guard !verify (bitEncode ((1, [[1, 2]], (10, 0)) : MatrixCoverInstance),
  bitEncode ([0] : List ℕ))
#guard !verify ([true], [])

-- The empty matrix has form `0`.
#guard verify (bitEncode ((0, [], (0, 0)) : MatrixCoverInstance), bitEncode ([] : List ℕ))
#guard !verify (bitEncode ((0, [], (0, 1)) : MatrixCoverInstance), bitEncode ([] : List ℕ))

end CSLibExtTest.Complexity.NPComplete.MatrixCoverMemNP
