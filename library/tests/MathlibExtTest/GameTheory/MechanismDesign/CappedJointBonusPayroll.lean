/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedJointBonusPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedJointBonusPayroll

example : net 0 (3 / 8) (1 / 2) (1 / 4) (1 / 2)=3 / 32 := by norm_num [net]
