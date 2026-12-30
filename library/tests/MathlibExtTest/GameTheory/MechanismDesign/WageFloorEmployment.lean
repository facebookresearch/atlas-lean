/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.WageFloorEmployment
import Mathlib.Tactic

open MathlibExt.GameTheory.WageFloorEmployment

example : profit 8 2 1 1 5 3 = 9 / 2 := by norm_num [profit]
