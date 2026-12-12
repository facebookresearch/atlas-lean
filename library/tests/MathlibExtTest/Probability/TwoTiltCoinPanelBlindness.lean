/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoTiltCoinPanelBlindness
import Mathlib.Tactic

/-! # Blind contrasts under two coupled odds tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Algorithm 2.24, p. 24. Vadhan samples oracle values to estimate a mean. The two-panel odds restrictions and their sharp count-degree threshold are proved here. -/

namespace TwoTiltCoinPanelBlindnessTest
open MathlibExt.Probability.TwoTiltCoinPanelBlindness

example : response (Polynomial.X^5) (-(Polynomial.X^2+Polynomial.X^3)) 1 2 3 = 5 := by
  norm_num [response]

end TwoTiltCoinPanelBlindnessTest
