/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GridCutoffs

namespace Cslib.MachineLearning.GridCutoff.Tests

-- The flat-topped cutoff on the flat top (at `0` and `-1/2`), on a slope (at `3/2`), at the edge
-- of the support (at `-2`) and outside it (at `3`).
example : flatCutoff 0 = 1 := flatCutoff_of_abs_lt_one (by norm_num)
example : flatCutoff (-1 / 2) = 1 := flatCutoff_of_abs_lt_one (by norm_num [abs_of_neg])
example : flatCutoff (3 / 2) = 1 / 2 := by
  rw [flatCutoff_of_one_le_abs_of_abs_le_two (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])]
  norm_num [abs_of_pos]
example : flatCutoff (-2) = 0 := by
  rw [flatCutoff_of_one_le_abs_of_abs_le_two (by norm_num) (by norm_num)]
  norm_num
example : flatCutoff 3 = 0 := flatCutoff_of_two_lt_abs (by norm_num)

-- In dimension `1` with `N = 5`, the cutoff centred at `0` is `1` at the corner `0`.
example : gridCutoff 1 5 (fun _ => 0) (fun _ => 0) = 1 := by
  rw [gridCutoff_def]
  simp [flatCutoff_of_abs_lt_one]

-- In dimension `2` with `N = 1`, the cutoff centred at `(1, 0)` is `1` at the corner `(1, 0)`
-- and `0` at the opposite corner `(0, 1)`.
example : gridCutoff 2 1 ![1, 0] ![1, 0] = 1 := by
  rw [gridCutoff_def, Fin.prod_univ_two]
  simp [flatCutoff_of_abs_lt_one]

example : gridCutoff 2 1 ![1, 0] ![0, 1] = 0 := by
  rw [gridCutoff_def, Fin.prod_univ_two]
  simp only [mul_eq_zero]
  exact Or.inl (flatCutoff_of_two_lt_abs (by norm_num))

end Cslib.MachineLearning.GridCutoff.Tests
