/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.ScaledLogs

/-! # Lower bounds at the first integer in Robin's range -/

namespace MetaMathlibExt.Robin

example : 8.5 < Real.log 5041 := by
  have h := lowerLog_le (a := 5041) (b := 1) (by decide) (by decide)
  rw [show lowerLog 5041 1 = 85253584 by decide +kernel] at h
  push_cast at h
  rw [div_one] at h
  linarith

end MetaMathlibExt.Robin
