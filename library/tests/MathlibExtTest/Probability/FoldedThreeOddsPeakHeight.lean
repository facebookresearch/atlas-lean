/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FoldedThreeOddsPeakHeight
import Mathlib.Tactic

/-! # An anonymous peak in a three-trial count survey

Vadhan considers repeated random trials. Here the observables are extrema of two count
probabilities along a shared odds scale, derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2.3, pp. 22–23)][vadhan2012pseudorandomness]. -/

namespace FoldedThreeOddsPeakHeightTest
open MathlibExt.Probability.FoldedThreeOddsPeakHeight

example : counts (1/2) 1 (1/2) = (4/9, 2/9) ∧ counts (1/2) 1 2 = (2/9, 4/9) := by
  norm_num [counts]

end FoldedThreeOddsPeakHeightTest
