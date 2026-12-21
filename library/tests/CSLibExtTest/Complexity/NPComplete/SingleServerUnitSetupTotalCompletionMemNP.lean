/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionMemNP

/-!
# Tests for the single-server total completion verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open MetaMathlibExt.BitstringEncoding

example : singleServerUnitSetupTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleServerUnitSetupTotalCompletion_mem_NP

-- A zero-duration job still occupies its machine for one unit. The second job can start
-- exactly when the first finishes. The completion times are 1 and 3.
private def backToBack : List Row := [(0, 0, 1, 1, 1), (0, 1, 2, 3, 4)]

example : verify (bitEncode ((1, [0, 1], 4) : SingleServerUnitSetupTotalCompletionInstance),
    bitEncode backToBack) = true := by decide

example : check (1, [0, 1], 3) backToBack = false := by decide

-- Equal setup times on different machines still require the same server.
example : check (2, [0, 0], 2) [(0, 0, 1, 1, 1), (1, 0, 1, 1, 2)] = false := by decide

-- A forged second total must not let this pair pass as a diagonal pair.
example : check (2, [0, 0], 2) [(0, 0, 1, 1, 1), (1, 0, 1, 1, 1)] = false := by decide

-- Distinct setup times, but the first job is still processing on the same machine.
example : check (1, [2, 0], 5) [(0, 0, 1, 3, 3), (0, 1, 2, 2, 5)] = false := by decide

example : check (1, [], 0) [] = true := by decide
example : check (0, [], 0) [] = false := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode ((1, [], 0) : SingleServerUnitSetupTotalCompletionInstance),
    [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
