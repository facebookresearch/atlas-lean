/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AssurancePledgeBonus
import Mathlib.Tactic

open MathlibExt.GameTheory.AssurancePledgeBonus

example : payoff 10 6 5 7 2=10 / 9 := by norm_num [payoff]
