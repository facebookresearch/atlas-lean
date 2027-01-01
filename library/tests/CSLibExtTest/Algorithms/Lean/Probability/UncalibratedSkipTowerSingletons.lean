/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.UncalibratedSkipTowerSingletons
public meta import CSLibExt.Algorithms.Lean.Probability.UncalibratedSkipTowerSingletons

import Mathlib.Tactic
open SkipTower
example : score 3 (1/2) 2=1 := by norm_num [score]
-- Unlike the ambiguous pair in the library, these two transformed rates rule out the other fit.
example : ¬((1/4:ℚ)*(1-2*(1/4))<1/10 ∧ 2*(1/10+1/4-1/10*(1/4))≠1) := by norm_num
