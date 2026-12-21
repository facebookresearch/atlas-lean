/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuarterTurnResidueMixtures
import Mathlib.Tactic

/-! # Orienting paired bias mixtures with a sparse residue survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan treats independent repetitions of a bounded experiment. The mod-four panel-size schedule and the resulting inverse for latent biases are local. -/

namespace QuarterTurnResidueMixturesTest
open MathlibExt.Probability.QuarterTurnResidueMixtures Finset Complex

-- Opposite coin biases already affect the five-trial real contrast differently.
example : reading {(1/4:ℝ)} (fun _ ↦ 1) (fun _ ↦ 0) 1 ≠
    reading {(1/4:ℝ)} (fun _ ↦ 0) (fun _ ↦ 1) 1 := by
  norm_num [reading,pow_succ,Complex.mul_re,Complex.mul_im]

end QuarterTurnResidueMixturesTest
