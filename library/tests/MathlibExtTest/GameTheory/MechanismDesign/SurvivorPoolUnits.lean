/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SurvivorPoolUnits
import Mathlib.Tactic

open MathlibExt.GameTheory.SurvivorPoolUnits

example : firstPay (1 / 2) (1 / 4) (2 / 3) (1 / 4) = 1 / 3 := by norm_num [firstPay]
