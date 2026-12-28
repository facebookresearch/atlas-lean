/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NonreturnHubArrowFibers
import Mathlib.Tactic

/-! # Unoriented nonreturn traces at a hub

Vadhan evolves probabilities by walking between vertices. Here even the direction of each recorded
trace is missing and no out-and-back trace is supplied.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.4.2, p. 36)][vadhan2012pseudorandomness]. -/

namespace NonreturnHubArrowFibersTest
open MathlibExt.Probability.NonreturnHubArrowFibers

example : pass 4 3 2 1 = pass 4 3 1 2 ∧ pass 4 3 2 1 ≠ pass 4 3 2 2 := by norm_num [pass]

end NonreturnHubArrowFibersTest
