/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RolloverUsageTwins
import Mathlib.Tactic

open MathlibExt.GameTheory.RolloverUsageTwins

example : feasible (1 / 2) (1 / 4) (3 / 8) := by norm_num [feasible]
