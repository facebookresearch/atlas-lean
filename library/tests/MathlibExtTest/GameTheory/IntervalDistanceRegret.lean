/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IntervalDistanceRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.IntervalDistanceRegret

example : cost (fun _ : Unit => 1) (fun _ => 3 / 4) (1 / 4) = 1 / 2 := by norm_num [cost]
