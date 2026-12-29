/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentLookupRationalAliasMenu
import Mathlib.Tactic

/-! # Prescribed equality rates for ordered lookup costs

The stopping rule here independently exposes each successive position and charges the cost at the
first active one. -/

namespace AdjacentLookupRationalAliasMenuTest
open MathlibExt.Complexity.AdjacentLookupRationalAliasMenu

example : scan 1 (fun _ ↦ 1) (fun _ ↦ 3) (1/2) = 5/4 := by
  norm_num [scan, Finset.sum_range_succ]

end AdjacentLookupRationalAliasMenuTest
