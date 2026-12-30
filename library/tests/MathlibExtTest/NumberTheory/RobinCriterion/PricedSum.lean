/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PricedSum

/-! # A positive extra charge at the first eligible integer -/

namespace MetaMathlibExt.Robin

example :
    100000000000000 * logSigma 5041 + 10000000 * 170000 ≤
      (chargeSum 500000 170000 : ℝ) + 500000 * 10000000 * Real.log 5041 := by
  have h : HighPrice 500000 170000 := by unfold HighPrice; decide +kernel
  simpa only [Nat.cast_ofNat] using priced_logSigma h (show 5040 < 5041 by decide)

end MetaMathlibExt.Robin
