/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.CellBound

/-!
At the lower ratio boundary use the column containing zero.
At the upper boundary use the closed midpoint of the kernel ranges.
-/

namespace BerryEsseen.VanBeek

example : envelope (1 / 10) (1 / 200) ≤ (cell 10 0 : ℝ) / 1000000 := by
  apply envelope_le_cell <;> norm_num [hundredth]

example : envelope (7 / 10) (1 / 2) ≤ (cell 69 50 : ℝ) / 1000000 := by
  apply envelope_le_cell <;> norm_num [hundredth]

end BerryEsseen.VanBeek
