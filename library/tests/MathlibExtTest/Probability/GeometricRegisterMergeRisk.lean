/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricRegisterMergeRisk
import Mathlib.Tactic

/-! # Optimal merging of geometric count registers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76; §3.5.4, Lemma 3.27, p. 68. Vadhan asks about streaming frequency moments and uses variance for sampling. The finite merge operator and its sharp conditional rounding error are derived here, not presented as a solution to that exercise. -/

open MathlibExt.Probability.GeometricRegisterMergeRisk
namespace GeometricRegisterMergeRiskTest
-- Levels 3 and 2 decode to 7 and 3. Choose level 4 with probability 3/8 and level 3
-- otherwise. The result has mean ten and conditional risk fifteen.
example : (5/8:ℝ)*value 3 + (3/8:ℝ)*value 4 = 10 ∧
    (5/8:ℝ)*(value 3-10)^2 + (3/8:ℝ)*(value 4-10)^2 = 15 := by norm_num [value]
end GeometricRegisterMergeRiskTest
