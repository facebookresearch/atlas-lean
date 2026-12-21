/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesMemNP
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Deadline certificates for preemptive scheduling
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

open MetaMathlibExt.BitstringEncoding

-- The second job must use slot 1. The first can use slots 0 and 2, at total cost 7.
private def splitJob (k : ℕ) : Inst := ([(2, 0, 1), (1, 1, 2)], k)

#guard verify (bitEncode (splitJob 7), bitEncode [3, 2])
#guard !verify (bitEncode (splitJob 6), bitEncode [3, 2])
#guard !verify (bitEncode (splitJob 7), bitEncode [2, 2])
#guard !verify (bitEncode (splitJob 7), bitEncode [3])
#guard !verify (bitEncode (splitJob 7), [true])
#guard !verify ([true], [])

-- Ample capacity overall, but two jobs compete for the same single slot after release.
#guard !verify (bitEncode (([(1, 0, 1), (1, 5, 1), (1, 5, 1)], 20) : Inst), bitEncode [8, 6, 6])

-- Disconnected windows, a large binary processing time and the empty instance.
#guard verify (bitEncode (([(1, 0, 1), (1, 7, 1)], 9) : Inst), bitEncode [1, 8])
#guard verify (bitEncode (([(2 ^ 40, 0, 1)], 2 ^ 40) : Inst), bitEncode [2 ^ 40])
#guard verify (bitEncode (([], 1) : Inst), [])

example : preemptiveWeightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP :=
  preemptiveWeightedCompletionTimeWithReleaseTimes_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
