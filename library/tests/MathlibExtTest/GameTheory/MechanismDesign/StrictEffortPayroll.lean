/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StrictEffortPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.StrictEffortPayroll

example : pay 0 1 (1 / 4)=(1 / 4) ^ 2 := by norm_num [pay]
