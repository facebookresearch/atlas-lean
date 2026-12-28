/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CentralBandRobustOracleMixture
import Mathlib.Tactic

/-! # Central band for robust two-target sampling

Vadhan estimates an oracle mean. Here a fixed effort allocation must serve either of two
normalized stratum targets.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.1, Computational Problem 2.23, p.
24)][vadhan2012pseudorandomness]. -/

namespace CentralBandRobustOracleMixtureTest
open MathlibExt.Probability.CentralBandRobustOracleMixture

example : root 3 1 0 = 1 ∧ root 3 1 1 = 3 := by norm_num [root]

end CentralBandRobustOracleMixtureTest
