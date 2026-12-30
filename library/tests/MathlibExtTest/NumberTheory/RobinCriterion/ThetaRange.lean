/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.ThetaRange

/-! # Bounds at the left endpoint -/

namespace MetaMathlibExt.Robin

example : 800 < Chebyshev.theta 1000 ∧ Chebyshev.theta 1000 < 1200 := by
  obtain ⟨hl, hu⟩ := theta_range le_rfl
  constructor <;> linarith

end MetaMathlibExt.Robin
