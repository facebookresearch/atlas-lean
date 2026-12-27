/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DedicatedCollateralCommonLine
import Mathlib.Tactic

open MathlibExt.GameTheory.DedicatedCollateralCommonLine

example : call 4 0 1 0=3 ∧ call 0 3 1 0=3 := by norm_num [call]
