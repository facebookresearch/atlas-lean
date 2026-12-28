/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedUnloggedDoubletFailureRate
import Mathlib.Tactic

/-! # Hidden single or double replication in failure surveys

Vadhan uses independent repetitions. A hidden common multiplicity and two unlabelled failure
horizons form a distinct inverse question.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2.3, independent repetition, pp.
22–23)][vadhan2012pseudorandomness]. -/

namespace SharedUnloggedDoubletFailureRateTest
open MathlibExt.Probability.SharedUnloggedDoubletFailureRate

example : moments 1 (1/2) = ((3/8,1/8) : ℝ × ℝ) := by norm_num [moments]

end SharedUnloggedDoubletFailureRateTest
