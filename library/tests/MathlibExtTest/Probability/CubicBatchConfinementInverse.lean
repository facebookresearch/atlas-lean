/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CubicBatchConfinementInverse
import Mathlib.Tactic

/-! # Inferring random batch sizes from confinement tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.6, hitting samplers, p. 77. Vadhan studies independent samples and sets missed by a sampler. The cubic confinement inverse and small-alphabet ambiguity are proved here. -/

namespace CubicBatchConfinementInverseTest
open MathlibExt.Probability.CubicBatchConfinementInverse
example : confine (1/2) (1/4) (1/4) (1/2) = 11/32 := by norm_num [confine]
end CubicBatchConfinementInverseTest
