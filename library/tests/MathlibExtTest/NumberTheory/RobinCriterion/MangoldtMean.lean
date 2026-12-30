/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.MangoldtMean

/-! # The first prime enters the sum at zero weight -/

namespace MetaMathlibExt.Robin

example : mangoldtMean 2 = 1 + Real.eulerMascheroniConstant - Real.log 2 := by
  rw [mangoldtMean, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num
  ring

end MetaMathlibExt.Robin
