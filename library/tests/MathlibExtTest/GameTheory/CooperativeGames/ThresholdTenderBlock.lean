/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ThresholdTenderBlock
import Mathlib.Tactic

open MathlibExt.GameTheory.ThresholdTenderBlock

example : cash 10 4 2 20 1 1=58 / 7 := by norm_num [cash]
