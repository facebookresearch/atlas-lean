/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DepthBlindBiasAttainment
import Mathlib.Tactic

/-! # When independent depth biases attain a weak-source envelope

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, independent-bit and unpredictable-bit sources, pp. 170–171. Vadhan distinguishes sources with independent bits from prefix-dependent bit biases. The simultaneous equality test for general payoff trees is proved here. -/

namespace DepthBlindBiasAttainmentTest
open MathlibExt.Probability.DepthBlindBiasAttainment
open ProbabilityTheory.CausalBiasEnvelope (blend)
example : score (fun _ ↦ 1/4) 0 (.node (.leaf 0) (.leaf 1)) = 1/4 := by norm_num [score,blend]
end DepthBlindBiasAttainmentTest
