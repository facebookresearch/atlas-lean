/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedUnpredictableTreeRigidity
import Mathlib.Tactic

/-! # Which balanced trees tolerate unpredictable bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.1, Proposition 6.6, pp. 170–171. Vadhan gives the impossibility bound for extraction from unpredictable bits. The equality classification for individual trees is established here. -/

namespace BalancedUnpredictableTreeRigidityTest
open MathlibExt.Probability.BalancedUnpredictableTreeRigidity

example : peak 3 (.fork (.out true) (.out false)) = 3/4 := by norm_num [peak]

end BalancedUnpredictableTreeRigidityTest
