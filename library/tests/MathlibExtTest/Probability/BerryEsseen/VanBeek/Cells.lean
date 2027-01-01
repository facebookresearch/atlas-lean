/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Cells

/-!
Check the first and last rows. In row 55 check the zero column,
both sides of the kernel transition and the final frequency column.
-/

namespace BerryEsseen.VanBeek

example : (∑ i ∈ Finset.range 100, cell 10 i) < 90000000 := row_sum_lt (by decide) (by decide)

example : (∑ i ∈ Finset.range 100, cell 69 i) < 90000000 := row_sum_lt (by decide) (by decide)

example : cell 55 0 = 1675 ∧ cell 55 49 = 1591590 ∧ cell 55 50 = 1501313 ∧
    cell 55 99 = 57724 := by decide +kernel

end BerryEsseen.VanBeek
