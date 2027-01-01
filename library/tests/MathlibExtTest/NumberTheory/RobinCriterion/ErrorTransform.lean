/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.ErrorTransform

/-! # Tests for integration by parts at the lower endpoint two -/

namespace MetaMathlibExt.Robin

example : cutPsi 2 = 0 := Set.indicator_of_notMem (lt_irrefl _) _

example : (∫ x in Set.Ioi (1 : ℝ), cutPsi x * logWeight x * x ^ (-(2 : ℝ))) =
    (∫ x in Set.Ioi (1 : ℝ), cutError x * x ^ (-(2 : ℝ))) - primeError 2 / 2 := by
  rw [weightedPsi_real (by norm_num)]
  norm_num
  ring

end MetaMathlibExt.Robin
