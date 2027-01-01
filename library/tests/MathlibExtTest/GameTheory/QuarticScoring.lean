/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.QuarticScoring
import Mathlib.Tactic

open MathlibExt.GameTheory.QuarticScoring

example : regret 0 1 (1 / 4) = (1 / 3) * (1 - 1 / 4) ^ 4 := by norm_num [regret, score]
example : regret 0 (1 / 2) (1 / 4) = 3 / 256 := by norm_num [regret, score]
example : regret 2 0 0 = 0 ∧ regret 2 (1 / 2) 0 > 0 := by norm_num [regret, score]
