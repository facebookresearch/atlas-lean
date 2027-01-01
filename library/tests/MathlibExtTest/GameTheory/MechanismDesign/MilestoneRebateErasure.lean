/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MilestoneRebateErasure
import Mathlib.Tactic

open MathlibExt.GameTheory.MilestoneRebateErasure

example : utility 2 3 1 4 1 3=5 / 2 := by norm_num [utility]
