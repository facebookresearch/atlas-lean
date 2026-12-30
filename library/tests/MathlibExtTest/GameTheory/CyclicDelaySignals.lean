/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CyclicDelaySignals
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicDelaySignals

example : Obedient 1 0 (2 / 3) (1 / 3) := by norm_num [region]
example : ¬ Obedient 1 0 (3 / 4) (1 / 4) := by norm_num [region]
example : Obedient 2 (1 / 3) (1 / 3) (1 / 3) := by norm_num [region]
