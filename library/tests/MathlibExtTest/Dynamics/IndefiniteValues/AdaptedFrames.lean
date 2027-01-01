/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.AdaptedFrames
import Mathlib.Tactic.NormNum

/-! # Evaluating an adapted frame -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : (adaptedFrame (-1) 3 5 1 2 0 7).det = 7 := by
  rw [adapted_det]
  norm_num

example : quadForm (gram (adaptedFrame (-1) 3 5 1 2 0 7)) (realCol ![1,2,0]) = -53 := by
  rw [adapted_value (by norm_num)]
  norm_num [adapted, coord]

end MathlibExt.Dynamics.IndefiniteValues
