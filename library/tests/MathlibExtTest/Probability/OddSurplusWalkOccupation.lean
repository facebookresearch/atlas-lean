/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddSurplusWalkOccupation
import Mathlib.Tactic

/-! # Maximal occupation spread with an odd traversal surplus

Source: the fixed-range tour is defined here, and its integer occupation optimum is derived here.
-/

namespace OddSurplusWalkOccupationTest
open MathlibExt.Probability.OddSurplusWalkOccupation

example : spread 2 1 (fun _ ↦ 0) = 60 ∧ spread 2 1 (fun _ ↦ 1) = 48 := by
  norm_num [spread, Finset.sum_range_succ]

end OddSurplusWalkOccupationTest
