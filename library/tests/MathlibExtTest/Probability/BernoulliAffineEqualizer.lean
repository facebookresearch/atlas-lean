/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BernoulliAffineEqualizer
import Mathlib.Tactic

/-! # Minimax affine estimation of a coin bias

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp. 68–69. Vadhan estimates uniform oracle means by independent samples and uses pairwise independence for variance bounds. The affine minimax estimator and exact quadratic risk are local. -/

open MathlibExt.Probability.BernoulliAffineEqualizer
namespace BernoulliAffineEqualizerTest
-- Four independent trials of the same Bernoulli law give slope 2/3 and intercept 1/6. At a fair
-- coin this reduces the unshrunk sample-mean risk 1/16 to 1/36, but it introduces risk at
-- deterministic coins.
example : risk 4 1 0 (1/2) = 1/16 ∧ risk 4 (2/3) (1/6) 0 = 1/36 ∧
    risk 4 (2/3) (1/6) (1/2) = 1/36 := by norm_num [risk]
example : ∀ p : ℝ, risk 9 (3/4) (1/8) p = 1/64 := by intro p; unfold risk; ring
end BernoulliAffineEqualizerTest
