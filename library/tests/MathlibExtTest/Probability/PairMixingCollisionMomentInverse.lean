/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairMixingCollisionMomentInverse
import Mathlib.Tactic

/-! # Pair and triple collision losses under label mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash collisions, pp. 66–67; §6.4, collision probabilities, p. 204. Vadhan uses collision probabilities to compare hash outputs. The paired mixing interventions and recovery from the two collision orders are proved here. -/

namespace PairMixingCollisionMomentInverseTest
open MathlibExt.Probability.PairMixingCollisionMomentInverse
example : loss (3/4) (1/4) (1/2)=(1/8,3/16) := by norm_num [loss]
end PairMixingCollisionMomentInverseTest
