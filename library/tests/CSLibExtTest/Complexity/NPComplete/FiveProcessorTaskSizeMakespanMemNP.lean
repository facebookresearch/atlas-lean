/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP

/-!
# Tests of the five-processor scheduling verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
open MetaMathlibExt.Complexity.NPComplete.RCPSP (RCPSPInstance)

private def run (i : RCPSPInstance) (s : List ℕ) :=
  verify (bitEncode i, bitEncode s)

-- Exact capacity, empty instance, and consecutive half-open intervals.
example : run ([(2, 3), (1, 2)], [], 5, 2) [0, 1] = true := by decide +kernel
example : run ([], [], 5, 0) [] = true := by decide +kernel
example : run ([(2, 5), (1, 5)], [], 5, 3) [0, 2] = true := by decide +kernel

-- Overload at a nonzero start, late completion, or a missing start time.
example : run ([(2, 3), (1, 3)], [], 5, 2) [0, 1] = false := by decide +kernel
example : run ([(2, 5), (1, 5)], [], 5, 2) [0, 2] = false := by decide +kernel
example : run ([(1, 1)], [], 5, 1) [] = false := by decide +kernel

-- A precedence constraint or a malformed bitstring is rejected.
example : run ([(1, 1), (1, 1)], [(0, 1)], 5, 2) [0, 1] = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel
example : verify (bitEncode (([], [], 5, 0) : RCPSPInstance), [true]) = false := by decide +kernel

example : fiveProcessorTaskSizeMakespanDec ∈ Cslib.Complexity.NP :=
  fiveProcessorTaskSizeMakespan_mem_NP

end CSLibExtTest.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP
