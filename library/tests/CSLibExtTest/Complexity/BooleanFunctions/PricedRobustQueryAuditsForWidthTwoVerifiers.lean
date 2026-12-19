/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PricedRobustQueryAuditsForWidthTwoVerifiers
public meta import CSLibExt.Complexity.BooleanFunctions.PricedRobustQueryAuditsForWidthTwoVerifiers

import Mathlib.Tactic
open NarrowAudits Finset

private def testG (i : ℕ) : Gate := if i = 0 then (· || ·) else (· && ·)
example : run testG {0,1} 2 = true ∧ run testG {0} 2 = false ∧ run testG {1} 2 = false := by decide
