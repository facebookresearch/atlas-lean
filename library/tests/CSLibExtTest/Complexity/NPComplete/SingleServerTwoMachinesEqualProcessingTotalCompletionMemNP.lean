/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionMemNP

/-!
# Tests for the single-server total completion time verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open MetaMathlibExt.BitstringEncoding
open EqualCardinalityPartition (frames)

example : singleServerTwoMachinesEqualProcessingTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleServerTwoMachinesEqualProcessingTotalCompletion_mem_NP

example : verify (bitEncode (1, ([] : List ℕ), 0), []) = true := by decide
example : verify (bitEncode (0, ([] : List ℕ), 0), []) = false := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode (1, [0], 1), [true]) = false := by decide

-- The noncanonical payload [false] represents 2, both as processing time and as bound.
example : verify (delimit [false] ++ (delimit (bitEncode [0]) ++ [false]),
    frames [row 0 0 2 0 2 0]) = true := by decide

-- An otherwise valid table exceeds the budget by one.
example : verify (bitEncode (1, [2, 0], 4),
    frames [row 0 2 3 0 3 0, row 1 1 2 3 5 1]) = false := by decide

-- Zero setup on the second machine inside the first setup consumes no server time.
example : verify (bitEncode (1, [2, 0], 5),
    frames [row 0 2 3 0 3 0, row 1 1 2 3 5 1]) = true := by decide

-- The same intervals cannot share a machine, even with zero setup on the second job.
example : verify (bitEncode (1, [2, 0], 5),
    frames [row 0 2 3 0 3 0, row 1 1 2 3 5 0]) = false := by decide

-- Overlapping nonempty setups cannot share the server.
example : verify (bitEncode (1, [2, 1], 6),
    frames [row 0 2 3 0 3 0, row 1 2 3 3 6 1]) = false := by decide

-- A forged running total cannot make the schedule meet the bound.
example : verify (bitEncode (1, [2, 0], 4),
    frames [row 0 2 3 0 3 0, row 1 1 2 2 4 1]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
