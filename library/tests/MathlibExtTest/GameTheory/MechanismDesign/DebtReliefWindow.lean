/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DebtReliefWindow
import Mathlib.Tactic

open MathlibExt.GameTheory.DebtReliefWindow

example : payoff 10 4 8 (1 / 2) = 1 / 2 := by norm_num [payoff]
