/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.TernaryForms
import Mathlib.Tactic.NormNum

/-! # Shears and evaluation -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : quadForm (gram (shear 7)) ![1,2,4] = 4 := by
  rw [gram, J, pencil_shear, pencil_value]
  norm_num

example : pull (pencil (-3)) (shear (-1 / 2)) = pencil (-3) := pencil_shear _ _

example : shear 12 * shear (-12) = 1 := by rw [← shear_add, add_neg_cancel, shear_zero]

end MathlibExt.Dynamics.IndefiniteValues
