/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.LowestSingletonFallback
import Mathlib.Tactic

open MathlibExt.GameTheory.LowestSingletonFallback

example : returns 1 (1 / 3) (1 / 3) (1 / 3) 2=2 / 9 := by norm_num [returns]
