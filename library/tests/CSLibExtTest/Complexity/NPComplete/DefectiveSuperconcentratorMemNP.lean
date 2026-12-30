/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorMemNP
meta import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

namespace CSLibExtTest.Complexity.NPComplete.DefectiveSuperconcentratorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)

private def arcs : List (ℕ × ℕ) := [(0, 2), (1, 2), (2, 3), (2, 4)]
private def ranks : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 1), (3, 2), (4, 2)]
private def instanceBits (edges : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((2 ^ 64, edges, [0, 1], [3, 4]) : DefectiveSuperconcentratorInstance)
private def certificateBits (cut : List ℕ) : List Bool :=
  bitEncode (([0, 1], [3, 4], cut, [0, 1], ranks) : Certificate)

-- Run the typed check with the same paired decoding as `mem_NP_of_polyRaw`.
private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (delimit p.1 ++ p.2)).elim false check

-- Every path from an input to an output uses vertex 2. The binary vertex bound can be large.
#guard verify (instanceBits arcs, certificateBits [2])

-- An empty separator is too small to block these routes, and duplicated arcs are malformed.
#guard !verify (instanceBits arcs, certificateBits [])
#guard !verify (instanceBits ((0, 2) :: arcs), certificateBits [2])

-- An otherwise valid separator does not excuse an input cycle or a truncated encoding.
#guard !verify (instanceBits ((2, 0) :: arcs), certificateBits [2])
#guard !verify ([true], certificateBits [2])
#guard !verify (instanceBits arcs, [true])

end CSLibExtTest.Complexity.NPComplete.DefectiveSuperconcentratorMemNP
