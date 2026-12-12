/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleOverrideCoinTreePrice
import Mathlib.Tactic

/-! # One paid override in a random-bit decision tree

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan follows conditional values while fixing random bits. The post-observation single-use override, optimal policy and exact break-even fee are proved here. -/

open MathlibExt.Probability.SingleOverrideCoinTreePrice
open MathlibExt.Probability.SingleUsePrefixBiasOption (Tree fair)
namespace SingleOverrideCoinTreePriceTest
-- With zero fee the losing outcome can be changed; the optimal value is the high leaf.
example : opt 0 (.fork (.leaf 1) (.leaf 4)) = 4 := by norm_num [opt,fair]
end SingleOverrideCoinTreePriceTest
