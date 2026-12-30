/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RoundRobinTitleGap
import Mathlib.Tactic

open MathlibExt.GameTheory.RoundRobinTitleGap

example : title (3 / 5) (1 / 5) (1 / 5)=5 / 8 := by norm_num [title]
