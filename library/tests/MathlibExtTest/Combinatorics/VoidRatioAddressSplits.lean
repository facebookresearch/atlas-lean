/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.VoidRatioAddressSplits
import Mathlib.Tactic

/-! # Two-level void ratios for a shared key

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan considers collisions in a static directory. The paired void experiment and its two-level inverse are proved here. -/

namespace VoidRatioAddressSplitsTest
open MathlibExt.Combinatorics.VoidRatioAddressSplits
example : voidRatio (1/4) (1/2) (1/2) (1/3) (2/3) = 21/20 := by norm_num [voidRatio]
end VoidRatioAddressSplitsTest
