/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RelativeRoundingGridDesign
import Mathlib.Tactic

/-! # Geometric grid design for relative squared rounding error

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, multiplicative approximation, pp. 27–29; Problem 2.11(1), p. 45. Vadhan discusses multiplicative approximation. The harmonic worst inputs and optimal finite grid for unbiased rounding are proved here. -/

open MathlibExt.Probability.RelativeRoundingGridDesign
namespace RelativeRoundingGridDesignTest
-- For endpoints one and four the worst cell input is eight fifths.
example : cell 1 4 (8/5)=9/16 := by norm_num [cell]
end RelativeRoundingGridDesignTest
