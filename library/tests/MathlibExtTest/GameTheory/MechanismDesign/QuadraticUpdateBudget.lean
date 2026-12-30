/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QuadraticUpdateBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.QuadraticUpdateBudget

example : gain (1 / 2) (3 / 4) false = -5 / 16 := by norm_num [gain]
