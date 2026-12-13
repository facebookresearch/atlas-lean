/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateNoiseOracleGapRuler
import Mathlib.Tactic

/-! # No self-pair baseline for a noisy oracle ruler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. The oracle here has a private independent noise variance at each address and reports only pairwise squared gaps. -/

namespace PrivateNoiseOracleGapRulerTest
open MathlibExt.Probability.PrivateNoiseOracleGapRuler

example : gap 0 4 2 3 = gap 5 1 2 3 ∧ gap 0 4 2 3 ≠ gap 0 4 2 4 := by
  norm_num [gap]

end PrivateNoiseOracleGapRulerTest
