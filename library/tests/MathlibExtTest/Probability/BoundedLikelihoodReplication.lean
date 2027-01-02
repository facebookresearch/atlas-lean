/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedLikelihoodReplication
import Mathlib.Tactic

/-! # Tie increments in repeated binary testing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. Vadhan gives statistical data processing and a hybrid bound for computational distinguishers. The exact gain on tied prefixes for complementary binary laws is derived here, not a dominance statement for channels. -/

open MathlibExt.Probability.BoundedLikelihoodReplication Finset
namespace BoundedLikelihoodReplicationTest
-- For equal prior probabilities on coins of biases 3/4 and 1/4 and iid tosses conditional
-- on the coin, a second toss cannot improve the optimal expected score. A third can, but
-- only on the two tied length-two patterns; the combined correct-mass gain is 3/16.
example : max (mass (3/4) (1/4) 2 0) (mass (3/4) (1/4) 0 2) +
    max (mass (3/4) (1/4) 1 1) (mass (3/4) (1/4) 1 1) = mass (3/4) (1/4) 1 0 := by
  norm_num [mass]
example : 2 * (max (mass (3/4) (1/4) 2 1) (mass (3/4) (1/4) 1 2) +
    max (mass (3/4) (1/4) 1 2) (mass (3/4) (1/4) 2 1) - mass (3/4) (1/4) 1 1) = 3/16 := by
  norm_num [mass]
end BoundedLikelihoodReplicationTest
