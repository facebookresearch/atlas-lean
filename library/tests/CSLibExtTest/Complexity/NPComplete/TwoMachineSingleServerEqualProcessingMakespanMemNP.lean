/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanMemNP

/-!
# Checks for the two-machine makespan verifier

Each certificate row lists its tag, start, end of setup, completion and machine bit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

open BitstringEncoding

example : twoMachineSingleServerEqualProcessingMakespanDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerEqualProcessingMakespan_mem_NP

-- An empty setup inside a positive setup uses no server time.
example : verify (bitEncode (1, [2, 0], 3),
    bitEncode [(1, 0, 2, 3, false), (2, 1, 1, 2, true)]) = true := by decide

-- Processing on the same machine still conflicts.
example : verify (bitEncode (1, [2, 0], 3),
    bitEncode [(1, 0, 2, 3, false), (2, 1, 1, 2, false)]) = false := by decide

-- Two positive setups need the same server even on different machines.
example : verify (bitEncode (1, [1, 1], 2),
    bitEncode [(1, 0, 1, 2, false), (2, 0, 1, 2, true)]) = false := by decide

-- Repeating a tag cannot hide a server conflict from the pair check.
example : verify (bitEncode (1, [1, 1], 2),
    bitEncode [(1, 0, 1, 2, false), (1, 0, 1, 2, true)]) = false := by decide

-- A spurious completion at the deadline must fail even when the setup endpoint is right.
example : verify (bitEncode (2, [1], 2), bitEncode [(1, 0, 1, 2, false)]) = false := by decide

-- The noncanonical binary payload [false] also decodes to processing time two.
example : verify (delimit [false] ++ bitEncode ([0], 2),
    bitEncode [(1, 0, 0, 2, true)]) = true := by decide

example : verify (bitEncode (1, ([] : List ℕ), 0), []) = true := by decide
example : verify (bitEncode (0, ([] : List ℕ), 0), []) = false := by decide
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
