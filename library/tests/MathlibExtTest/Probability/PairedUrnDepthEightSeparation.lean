/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedUrnDepthEightSeparation
import Mathlib.Tactic

/-! # Resolving two hidden balanced urn sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, Definition 3.31, p. 72. Vadhan studies joint behavior at distinct addresses. Finite-population parity reports mixed across two hidden rosters are the additional model here. -/

namespace PairedUrnDepthEightSeparationTest
open MathlibExt.Probability.PairedUrnDepthEightSeparation

example : (part 3 1).1 = 1/9 ∧ (part 3 1).2.2.2 = 1/945 := by norm_num [part]

end PairedUrnDepthEightSeparationTest
