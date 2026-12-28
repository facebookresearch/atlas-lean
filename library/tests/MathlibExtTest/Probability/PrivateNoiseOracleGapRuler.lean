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

Vadhan estimates an oracle average. The oracle here has a private independent noise variance at
each address and reports only pairwise squared gaps.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.1, Computational Problem 2.23, p.
24)][vadhan2012pseudorandomness]. -/

namespace PrivateNoiseOracleGapRulerTest
open MathlibExt.Probability.PrivateNoiseOracleGapRuler

example : gap 0 4 2 3 = gap 5 1 2 3 ∧ gap 0 4 2 3 ≠ gap 0 4 2 4 := by
  norm_num [gap]

end PrivateNoiseOracleGapRulerTest
