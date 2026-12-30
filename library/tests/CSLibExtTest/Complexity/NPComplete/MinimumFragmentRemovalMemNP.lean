/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalMemNP
meta import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP
meta import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# MINIMUM FRAGMENT REMOVAL verifier tests

Labels are `(colour, deleted)`. These tests run the verifier on bit strings, including
malformed matrices and incomplete encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval (verify)

private def accepts (i : MinimumErrorCorrectionInstance) (c : List (Bool × Bool)) : Bool :=
  verify (bitEncode i, bitEncode c)

-- Each pair conflicts. Deleting the middle row leaves one edge to colour.
private def triangle (k : ℕ) : MinimumErrorCorrectionInstance := (2, [[0, 0], [0, 1], [1, 2]], k)

#guard accepts (triangle 1) [(false, false), (false, true), (true, false)]
#guard !accepts (triangle 0) [(false, false), (false, true), (true, false)]
#guard !accepts (triangle 1) [(true, false), (false, true), (true, false)]

-- A hole allows equal colours. Duplicate fragments still require separate labels.
#guard accepts (1, [[1], [2]], 0) [(false, false), (false, false)]
#guard !accepts (1, [[1], [1]], 0) [(false, false)]
#guard accepts (0, [[], []], 0) [(false, false), (false, false)]
#guard accepts (1000000, [], 0) []

-- The noncanonical width `[false]` decodes as 2, the actual width of the triangle.
#guard verify (delimit [false] ++ bitEncode (triangle 1).2,
  bitEncode [(false, false), (false, true), (true, false)])

-- Even deleted fragments must be well formed.
#guard !accepts (2, [[0]], 1) [(false, true)]
#guard !accepts (1, [[3]], 1) [(false, true)]
#guard !verify ([], [])
#guard !verify (bitEncode (triangle 1), [true])

end CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval
