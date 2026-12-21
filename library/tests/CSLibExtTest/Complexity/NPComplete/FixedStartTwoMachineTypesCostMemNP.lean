/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostMemNP

/-! # Checks for the fixed-start schedule verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : fixedStartTwoMachineTypesCostDec ∈ Cslib.Complexity.NP :=
  fixedStartTwoMachineTypesCost_mem_NP

-- Two identical jobs need distinct machines. A third can reuse the fast machine exactly
-- at its previous job's finishing time. Rows are deliberately out of order.
private def jobs (budget : ℕ) : List Bool :=
  bitEncode (([(0, 3, 1), (0, 3, 1), (1, 3, 1)], 2, 5, budget) :
    FixedStartTwoMachineTypesCostInstance)

private def oneEach (rows : List (ℕ × ℕ)) : List Bool := bitEncode (1, 1, rows)

example : verify (jobs 7, oneEach [(2, 1), (0, 0), (1, 1)]) = true := by decide
example : verify (jobs 6, oneEach [(2, 1), (0, 0), (1, 1)]) = false := by decide
example : verify (jobs 7, oneEach [(2, 0), (0, 0), (1, 1)]) = false := by decide
example : verify (jobs 7, oneEach [(2, 1), (0, 0), (1, 0)]) = false := by decide

-- A repeated row cannot cover a missing job. Machine numbers must be in range.
example : verify (jobs 7, oneEach [(2, 1), (0, 0), (0, 0)]) = false := by decide
example : verify (jobs 7, oneEach [(2, 1), (0, 0), (1, 2)]) = false := by decide
example : verify (jobs 7, oneEach []) = false := by decide

-- Three slow machines cost six. The same rows cannot rescue an invalid processing time.
private def threeSlow := bitEncode ((3, 0, [(0, 1), (1, 0), (2, 2)]) : ℕ × ℕ × List (ℕ × ℕ))

example : verify (jobs 6, threeSlow) = true := by decide
example : verify (jobs 5, threeSlow) = false := by decide
example : verify (bitEncode (([(0, 3, 1), (0, 3, 1), (1, 3, 3)], 2, 5, 6) :
    FixedStartTwoMachineTypesCostInstance), threeSlow) = false := by decide

-- Empty schedules still require a well-formed input.
example : verify (bitEncode (([], 1, 2, 0) : FixedStartTwoMachineTypesCostInstance), []) =
    true := by decide
example : verify (bitEncode (([], 1, 1, 0) : FixedStartTwoMachineTypesCostInstance), []) =
    false := by decide
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
