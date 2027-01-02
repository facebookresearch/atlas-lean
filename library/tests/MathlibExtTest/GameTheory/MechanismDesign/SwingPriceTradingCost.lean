/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SwingPriceTradingCost
import Mathlib.Tactic

open MathlibExt.GameTheory.SwingPriceTradingCost

example : change 10 1 (1 / 10) (-2) (95 / 11)=0 := by norm_num [change]
