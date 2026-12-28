/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastTwoRateDecorrelatingGap
import Mathlib.Tactic

/-! # Shortest exact random clock for two negative modes

Vadhan describes the spectral action of a walk. The optimized finite law on observation gaps
cancels two prescribed modes and is derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.4.2–2.4.3, pp. 35–40)][vadhan2012pseudorandomness].
-/

namespace LeastTwoRateDecorrelatingGapTest
open MathlibExt.Probability.LeastTwoRateDecorrelatingGap

example : charge (1/3) (1/2) 2 = 0 ∧ charge (1/3) (1/2) 3 = 2 := by norm_num [charge]

end LeastTwoRateDecorrelatingGapTest
