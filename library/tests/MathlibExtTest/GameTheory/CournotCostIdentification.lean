/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CournotCostIdentification
import Mathlib.Tactic

open MathlibExt.GameTheory.CournotCostIdentification

example : profit 7 1 2 2 2 2 > profit 7 1 2 2 2 4 := by norm_num [profit]
