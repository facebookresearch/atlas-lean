/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TotalDiscrepancyMemNP

/-!
# Tests for the TOTAL DISCREPANCY certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy

open BitstringEncoding

example : totalDiscrepancyDec ∈ Cslib.Complexity.NP := totalDiscrepancy_mem_NP

-- The first job starts at -3/2 and ends just as the second starts, at 7/2.
example : check ([(5, 1), (1, 4)], 1) (2, [(5, 4, 0, 1), (1, 10, 0, 2)]) = true := by decide

-- Identical jobs meeting at the preferred time attain the bound exactly.
example : check ([(1, 1), (1, 1)], 1) (2, [(1, 3, 1, 2), (1, 5, 1, 4)]) = true := by decide
-- Overlap, including a repeated row masquerading as a diagonal comparison.
example : check ([(1, 1), (1, 1)], 1) (2, [(1, 4, 0, 1), (1, 4, 0, 2)]) = false := by decide
example : check ([(1, 1), (1, 1)], 1) (2, [(1, 4, 0, 1), (1, 4, 0, 1)]) = false := by decide
-- Touching without meeting the cost bound; a false discrepancy; a false task count.
example : check ([(2, 1), (2, 1)], 1) (2, [(2, 2, 2, 3), (2, 6, 2, 6)]) = false := by decide
example : check ([(1, 1)], 1) (1, [(1, 3, 0, 1)]) = false := by decide
example : check ([(1, 1)], 1) (2, [(1, 4, 0, 1)]) = false := by decide
example : check ([(1, 1)], 1) (1, []) = false := by decide

-- Malformed instances and bit strings.
example : check ([], 1) (0, []) = false := by decide
example : check ([(0, 1)], 1) (1, [(0, 4, 0, 1)]) = false := by decide
example : check ([(1, 0)], 1) (1, [(1, 2, 0, 1)]) = false := by decide
example : check ([(1, 1)], 0) (1, [(1, 2, 0, 1)]) = false := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode (([(1, 1)], 1) : Input), [true]) = false := by decide
example : verify (bitEncode (([(5, 1)], 1) : Input),
    bitEncode ((1, [(5, 4, 0, 1)]) : Cert)) = true := by decide

-- A noncanonical binary payload for the bound 2 is also accepted.
example : verify (delimit (bitEncode ([(1, 1)] : List (ℕ × ℕ))) ++ [false],
    bitEncode ((1, [(1, 6, 0, 1)]) : Cert)) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy
