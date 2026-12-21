/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParallelMixingDeficit
import Mathlib.Tactic

open MathlibExt.GameTheory.ParallelMixingDeficit

example : (3 : ℝ) * 3 / (3 + 3) - (1 * 5 / (1 + 5) + 5 * 1 / (5 + 1)) / 2 = 2 / 3 := by
  norm_num
