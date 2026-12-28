/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlackoutExchangeRunFibers
import Mathlib.Tactic

/-!
# Tests for duration-blind comparisons of one-sided attempt batches

## References

* [S. P. Vadhan, *Pseudorandomness* (§2.2, p. 19)][vadhan2012pseudorandomness]
-/

namespace BlackoutExchangeRunFibersTest
open MathlibExt.Probability.BlackoutExchangeRunFibers

example : exchange (1/2) (1/4) 1 2 1 (fun n ↦ n^2) 0 0=5/4 := by norm_num [exchange]

end BlackoutExchangeRunFibersTest
