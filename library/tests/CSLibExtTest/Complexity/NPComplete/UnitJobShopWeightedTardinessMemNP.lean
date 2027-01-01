/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitJobShopWeightedTardinessMemNP

/-! # Checks of the weighted tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness

example : unitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  unitJobShopWeightedTardiness_mem_NP

private def pipeline (K : ℕ) : UnitJobShopWeightedTardinessInstance :=
  ((2, [[(1, 1), (1, 2)], [(1, 2)]], K), [(1, 3), (0, 2)])

private def first : Row := ((1, 2), (0, 3), [(1, 0), (2, 1)])
private def second : Row := ((2, 1), (3, 5), [(2, 0)])

-- Both machines can start at zero. The two jobs cost three and two respectively.
example : check (pipeline 5) [first, second] = true := by decide +kernel
example : check (pipeline 4) [first, second] = false := by decide +kernel

-- Local payments fit, but reusing the first job's budget cannot make the schedule cheaper.
example : check (pipeline 4) [first, ((2, 1), (2, 4), [(2, 0)])] = false := by decide +kernel

-- Moving the second job to time one creates a machine conflict despite enough budget.
example : check (pipeline 7) [first, ((2, 2), (3, 7), [(2, 1)])] = false := by decide +kernel

-- Labels must be positive, and two operations of one job cannot start together.
example : check (pipeline 5) [first, ((0, 1), (3, 5), [(2, 0)])] = false := by decide +kernel
example : check (pipeline 5) [((1, 2), (0, 3), [(1, 1), (2, 1)]), second] = false := by
  decide +kernel

-- A zero weight and an early finish each give zero expenditure.
example : check ((2, [[(1, 1)], [(1, 2)]], 0), [(0, 0), (9, 4)])
    [((1, 1), (0, 0), [(1, 0)]), ((2, 1), (0, 0), [(2, 0)])] = true := by decide +kernel

example : check ((2, [], 0), []) [] = true := by decide +kernel

-- Zipping must not silently drop an unmatched job, slot or payment row.
example : check ((pipeline 5).1, [(1, 3)]) [first] = false := by decide +kernel
example : check (pipeline 5) [((1, 2), (0, 3), [(1, 0)]), second] = false := by decide +kernel
example : check ((pipeline 5).1, [(1, 3)]) [first, second] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness
