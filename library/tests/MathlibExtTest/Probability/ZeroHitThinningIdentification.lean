/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ZeroHitThinningIdentification
import Mathlib.Tactic

/-! # Identifying Bernoulli rates by thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288. Vadhan optimizes tails for independent heterogeneous trials under a constraint. Here the rates are fixed and recovered from exact probabilities; no finite-sample estimator is claimed. -/

open MathlibExt.Probability.ZeroHitThinningIdentification
namespace ZeroHitThinningIdentificationTest
-- Two certain successes thinned at rate one half are both discarded with probability 1/4.
example : miss ({1,1} : Multiset ℝ) (1/2)=1/4 := by norm_num [miss]
end ZeroHitThinningIdentificationTest
