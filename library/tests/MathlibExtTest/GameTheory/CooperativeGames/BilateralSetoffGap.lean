/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BilateralSetoffGap
import Mathlib.Tactic

open MathlibExt.GameTheory.BilateralSetoffGap

example : clears 1 1 1 1 (3 / 4) 0 1 (3 / 4) 0 := by norm_num [clears]
