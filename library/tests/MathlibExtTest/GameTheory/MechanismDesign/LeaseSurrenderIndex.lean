/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LeaseSurrenderIndex
import Mathlib.Tactic

open MathlibExt.GameTheory.LeaseSurrenderIndex

example : charge 2 3 (1 / 2)=4 := by norm_num [charge, MathlibExt.GameTheory.SeveranceReviewCalendar.cost]
