/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionMemNP

/-! # Tests for the equal-setup single-server total completion verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

open BitstringEncoding (bitEncode)

example : singleServerTwoMachinesEqualSetupTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleServerTwoMachinesEqualSetupTotalCompletion_mem_NP

private def accepts (i : Input) (rs : List Row) : Bool := verify (bitEncode i, bitEncode rs)

-- The setups touch at time 2; processing on different machines can overlap.
private def schedule : List Row := [(0, 0, 2, 5, 5, 1), (1, 2, 4, 5, 10, 2)]

example : accepts (2, [3, 1], 10) schedule = true := by decide
example : accepts (2, [3, 1], 9) schedule = false := by decide
example : accepts (2, [3], 10) schedule = false := by decide

-- The machine is still processing the first job when the second setup starts.
example : accepts (2, [3, 1], 10) [(0, 0, 2, 5, 5, 1), (0, 2, 4, 5, 10, 2)] = false := by decide

-- Different machines still share the setup server.
example : accepts (2, [3, 1], 9) [(0, 0, 2, 5, 5, 1), (1, 1, 3, 4, 9, 2)] = false := by decide

-- A forged row label cannot exempt an overlapping pair, nor can a forged total pass the bound.
example : accepts (2, [3, 1], 9) [(0, 0, 2, 5, 5, 1), (1, 1, 3, 4, 9, 1)] = false := by decide
example : accepts (2, [3, 1], 9) [(0, 0, 2, 5, 5, 1), (1, 2, 4, 5, 9, 2)] = false := by decide

-- An empty machine interval can lie strictly inside another job's interval.
example : accepts (0, [3, 0], 4) [(0, 0, 0, 3, 3, 1), (0, 1, 1, 1, 4, 2)] = true := by decide
example : accepts (0, [0, 0], 0) [(0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 2)] = true := by decide
example : accepts (3, [], 0) [] = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode ((3, [], 0) : Input), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
