/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.WeakestLinkTransition
import Mathlib.Tactic

open MathlibExt.GameTheory.WeakestLinkTransition

example : ¬ reaches (1 / 3) 2 1 1 := by rw [deadline 1 (by decide) _]; norm_num
