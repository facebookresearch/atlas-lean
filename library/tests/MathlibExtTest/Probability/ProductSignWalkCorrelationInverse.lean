/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductSignWalkCorrelationInverse
import Mathlib.Tactic

/-! # Correlation history of a product-sign walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan uses transitions to evolve finite walks. The product sensor and its hidden-factor calibration are derived here. -/

namespace ProductSignWalkCorrelationInverseTest
open MathlibExt.Probability.ProductSignWalkCorrelationInverse

example : lag (1/2) (1/3) (1/4) (1/2) 1 = 35/144 := by norm_num [lag]

end ProductSignWalkCorrelationInverseTest
