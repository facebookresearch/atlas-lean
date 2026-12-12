/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThreePrizeStoppingSwitch
import Mathlib.Tactic

/-! # Irrevocable stopping for independent draws from three prize levels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan considers independent trials and numerical observations. This stopping policy, its switch horizon and the comparison with full recall are proved here. -/

open MathlibExt.Probability.ThreePrizeStoppingSwitch
namespace ThreePrizeStoppingSwitchTest
-- With no offers left only the zero payoff is available.
example (p q r c v : ℝ) : v∈attainable p q r c 0 ↔ v=0 := Iff.rfl
end ThreePrizeStoppingSwitchTest
