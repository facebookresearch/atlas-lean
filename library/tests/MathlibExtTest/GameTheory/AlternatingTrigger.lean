/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AlternatingTrigger
import Mathlib.Tactic

open MathlibExt.GameTheory.AlternatingTrigger

example : changeGain (3 / 4) false true 0 2 > 0 := by norm_num [changeGain, pathValue]
example : changeGain (4 / 5) false true 0 2 < 0 := by norm_num [changeGain, pathValue]
example : pathValue (1 / 2) true true = 20 / 3 := by norm_num [pathValue]
