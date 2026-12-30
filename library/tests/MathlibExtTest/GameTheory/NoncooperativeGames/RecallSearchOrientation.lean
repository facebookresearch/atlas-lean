/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RecallSearchOrientation
import Mathlib.Tactic

open MathlibExt.GameTheory.RecallSearchOrientation

example : value (1 / 4) 1 - value (3 / 4) 1=1 / 6 := by norm_num [value]
