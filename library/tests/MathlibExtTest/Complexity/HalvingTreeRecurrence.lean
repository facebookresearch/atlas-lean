/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.HalvingTreeRecurrence
public meta import MathlibExt.Complexity.HalvingTreeRecurrence

import Mathlib.Tactic
open HalvingTree
#guard work 10 == 1
#guard work 11 == 13
#guard work 23 == 49
#guard work 40 == 84
example := exact_cost 23 2 (by decide) (by intro j hj; interval_cases j <;> decide)
