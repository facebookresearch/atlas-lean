/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SplitUnaryBudgetLaw
public meta import MathlibExt.Complexity.SplitUnaryBudgetLaw

import Mathlib.Tactic
open BudgetSplit
example : mass 0 = 1/4 := by norm_num [mass]
example : mass 1 = 1/18 := by norm_num [mass]
example := excess 5
