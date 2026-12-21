/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.CappedAwardSplitFactor
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedAwardSplitFactor

example : ((2 : ℝ) / 4) / (1 / 3)=3 / 2 := by norm_num
